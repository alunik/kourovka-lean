import K228.LampEq
import K228.Eval

noncomputable section
namespace K228
universe u
namespace Lamp

variable {G : Type u} [Group G] [LinearOrder G] {C : Sys G}
open Word Eval

variable (d : Cut G)

/-- Account for the linear action of the first tail before multiplying evaluations. -/
theorem eval_prod (w z : Word C) (s : St d) (e : w.g = (s : G)) :
    eval d (w * z) = eval d w * reindex ((C d).lin s) (eval d z) := by
  rw [eval, mul_l, mul_g, listEval_append, e, listEval_map, eAct, ← peg_mul, eval, e,
    eval, reindex_mul, show reindex ((C d).lin s) (peg d z.g : EV C d) = peg d z.g from
      reindex_delta _ _]
  simp only [mul_assoc, peg_cancel_left]

def letter (C : Sys G) (d : Cut G) (b : (C d).X) (f : (C d).X → G)
    (hw : Set.IsWF {z | f z ≠ 1}) : Word C := single ⟨d, 1, b, f, hw⟩

def slide (C : Sys G) (d : Cut G) : Word C :=
  letter C d (C d).v (fun _ => 1) (by simp)

theorem letter_eval (b : (C d).X) (f : (C d).X → G)
    (hw : Set.IsWF {z | f z ≠ 1}) :
    eval d (letter C d b f hw) = ⟨b, fun z => tail (f z)⟩ := by
  unfold letter
  simpa using (eval_single_top (C := C) d 1 b f hw)

theorem slide_eval : eval d (slide C d) = push (C d).v := by
  unfold slide
  rw [letter_eval]
  rfl

theorem push_star (b : (C d).X) : star (push (C := C) b) = push (-b) := by
  apply Eval.ext
  · rfl
  · funext z
    simp [star_f, push]

theorem push_reindex (l : (C d).X ≃+o (C d).X) (b : (C d).X) :
    reindex l (push (C := C) b) = push (l b) := rfl

def double (C : Sys G) (d : Cut G) (x : G) : Word C :=
  tail x * slide C d * tail x * star (slide C d)

@[simp] theorem slide_g : (slide C d).g = 1 := rfl
@[simp] theorem letter_g (b : (C d).X) (f : (C d).X → G)
    (hw : Set.IsWF {z | f z ≠ 1}) : (letter C d b f hw).g = 1 := rfl
@[simp] theorem double_g (x : G) : (double C d x).g = x * x := by simp [double]

theorem eval_double (x : St d) :
    eval d (double C d x) = pair ((C d).lin x) (C d).v (x : G) := by
  unfold double
  rw [eval_prod d _ _ (x*x) (by simp),
    eval_prod d _ _ x (by simp), eval_prod d _ _ x (by simp),
    eval_star d (slide C d) (by simp), slide_eval, eval_tail,
    reindex_delta, map_mul, push_reindex, push_star, push_reindex]
  rfl

def Good (w : Word C) : Prop := w.g ∈ St d ∧ ∀ a ∈ w.l, At d a

variable {d}
theorem Good.mul {u w : Word C} (hu : Good d u) (hw : Good d w) : Good d (u * w) := by
  refine ⟨(St d).mul_mem hu.1 hw.1, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hu.2 _ h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact ⟨(hw.2 b hb).1, (St d).mul_mem hu.1 (hw.2 b hb).2⟩

theorem Good.star' {w : Word C} (hw : Good d w) : Good d (star w) := by
  refine ⟨(St d).inv_mem hw.1, ?_⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have k := hw.2 b (List.mem_reverse.mp hb)
  exact ⟨k.1, (St d).mul_mem ((St d).inv_mem hw.1) k.2⟩

variable (d)
theorem good_letter (b : (C d).X) (f : (C d).X → G)
    (hw : Set.IsWF {z | f z ≠ 1}) : Good d (letter C d b f hw) := by
  simp [Good, letter, At]

theorem good_double (x : G) (hx : x ∈ St d) : Good d (double C d x) := by
  have hu : Good d (tail x : Word C) := ⟨hx, by simp⟩
  have ht : Good d (slide C d) := good_letter d _ _ _
  exact ((hu.mul ht).mul hu).mul ht.star'

theorem square_mem (x y : G) (hx : x ∈ St d) (heq : x⁻¹ * y ∈ d.val) :
    (x * x) * (y * y)⁻¹ ∈ d.val := by
  have hn := Subgroup.mem_normalizer_iff.mp hx
  have hm : x * y⁻¹ ∈ d.val := by
    simpa using d.val.inv_mem ((hn _).mp heq)
  simpa [mul_assoc] using d.val.mul_mem ((hn _).mp hm) hm

theorem meets_of_eq {H : Type*} [Group H] (x y t h : H)
    (he : h * (x * t * x * t⁻¹) = y * t * y * t⁻¹ * h) :
    Meets x y := by
  have eq : (h * x * h⁻¹) * (h * t * x * (h * t)⁻¹) = y * t * y * t⁻¹ := by
    calc
      _ = h * (x * t * x * t⁻¹) * h⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [he, mul_inv_cancel_right]
  refine ⟨y * t * y * t⁻¹, ?_, ?_⟩
  · rw [← eq]
    exact .mul (.conj h) (.conj (h * t))
  · have hy : N y y := by simpa using N.conj (x := y) 1
    simpa only [mul_assoc] using N.mul hy (N.conj (x := y) t)

end Lamp

open Word Lamp
variable {G : Type u} [Group G] [LinearOrder G] {C : Sys G}

/-- Two positive representatives of the same nontrivial coset of a convex
subgroup have intersecting conjugate semigroups in the ordered host. -/
theorem lampMeets {H : Type u} [Group H] (p : Word C →* H)
    (hs : ∀ w, p (star w) = (p w)⁻¹)
    (he : ∀ (d : Cut G) (w z : Word C), (∀ a ∈ w.l, At d a) → (∀ a ∈ z.l, At d a) →
      w.g * z.g⁻¹ ∈ d.val → Word.eval d w = Word.eval d z → p w = p z)
    (d : Cut G) (x y : G) (hx : x ∈ St d) (hy : y ∈ St d)
    (hpos : 1 < x) (hnot : x ∉ d.val) (heq : x⁻¹ * y ∈ d.val) :
    Meets (p (Word.tail x)) (p (Word.tail y)) := by
  let s : St d := ⟨x, hx⟩
  let r : St d := ⟨y, hy⟩
  have el : (C d).lin s = (C d).lin r := by
    have hu := (C d).trivial (s⁻¹ * r) heq
    rwa [map_mul, map_inv, inv_mul_eq_one] at hu
  obtain ⟨h, hw, eh⟩ := transport (C := C) ((C d).lin s) (C d).v
    ((C d).expand s hpos hnot) x y
  let k := letter C d 0 h hw
  have hk : Good d k := good_letter d _ _ _
  have ep : p (k * double C d x) = p (double C d y * k) := by
    apply he d _ _ (hk.mul (good_double d x hx)).2 ((good_double d y hy).mul hk).2
    · simpa [k] using square_mem d x y hx heq
    · rw [eval_mul d k _ (by simp [k]), eval_prod d _ _ (r*r) (by simp [r]),
        show eval d (double C d x) = _ from eval_double (C := C) d s,
        show eval d (double C d y) = _ from eval_double (C := C) d r,
        show eval d k = place h from letter_eval d 0 h hw, map_mul, ← el]
      exact eh
  apply meets_of_eq _ _ (p (slide C d)) (p k)
  simpa only [double, map_mul, hs] using ep

end K228
