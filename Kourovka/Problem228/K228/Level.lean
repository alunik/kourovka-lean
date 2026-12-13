import K228.WordBase
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.Group.Subgroup
import Mathlib.Tactic.Group

noncomputable section
namespace K228
open Classical
universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable {C : Sys G}

omit [MulLeftMono G] [MulRightMono G] in
theorem cut_big {d : Cut G} {x : G} (h : x ∉ d.val) (p : 1 ≤ x)
    {y : G} (hy : y ∈ d.val) : y < x :=
  lt_of_not_ge fun hle => h (d.property.out d.val.one_mem hy ⟨p,hle⟩)

theorem cut_total (d e : Cut G) : d ≤ e ∨ e ≤ d := by
  by_cases a : d ≤ e
  · exact .inl a
  right
  change ¬∀ ⦃x : G⦄, x ∈ d.val → x ∈ e.val at a
  push Not at a
  obtain ⟨x,hx,h⟩ := a
  obtain ⟨z,hz,kz,pz⟩ : ∃ z : G, z ∈ d.val ∧ z ∉ e.val ∧ 1 ≤ z := by
    rcases le_total 1 x with p|p
    · exact ⟨x,hx,h,p⟩
    · exact ⟨x⁻¹,d.val.inv_mem hx,by simpa using h,one_le_inv'.mpr p⟩
  intro y hy
  exact d.property.out (d.val.inv_mem hz) hz
    ⟨by simpa using inv_le_inv_iff.mpr (cut_big kz pz (e.val.inv_mem hy)).le,
      (cut_big kz pz hy).le⟩

instance cutOrder : LinearOrder (Cut G) where
  le_total := cut_total
  toDecidableLE := Classical.decRel _

def turn (k : G) (d : Cut G) : Cut G :=
  ⟨d.val.comap (MulAut.conj k⁻¹).toMonoidHom, by
    constructor
    intro x hx y hy z hz
    have aux : Monotone (fun a : G => k⁻¹ * a * (k⁻¹)⁻¹) :=
      fun _ _ h => mul_le_mul_left (mul_le_mul_right h _) _
    exact d.property.out hx hy ⟨aux hz.1, aux hz.2⟩⟩

theorem mem_turn {k x : G} {d : Cut G} :
    x ∈ (turn k d).val ↔ k⁻¹ * x * k ∈ d.val := by
  change k⁻¹ * x * (k⁻¹)⁻¹ ∈ d.val ↔ _
  rw [inv_inv]

@[simp] theorem turn_one (d : Cut G) : turn 1 d = d := by
  apply Subtype.ext; ext; simp [mem_turn]

@[simp] theorem turn_turn (g k : G) (d : Cut G) : turn g (turn k d) = turn (g*k) d := by
  apply Subtype.ext; ext; simp [mem_turn,mul_assoc]

theorem turn_mono (k : G) : Monotone (turn k) := by
  intro d e h x hx
  exact mem_turn.mpr (h (mem_turn.mp hx))

theorem turn_le (k : G) (d e : Cut G) : turn k d ≤ turn k e ↔ d ≤ e := by
  constructor
  · intro h; simpa using turn_mono k⁻¹ h
  · exact fun h => turn_mono k h

theorem turn_eq (k : G) (d : Cut G) : turn k d = d ↔ k ∈ St d := by
  change _ ↔ k ∈ Subgroup.normalizer (d.val : Set G)
  rw [Subgroup.mem_normalizer_iff'']
  constructor
  · intro h x
    rw [← mem_turn, h]
  · intro h; apply Subtype.ext; ext x
    exact mem_turn.trans (h x).symm

omit [MulLeftMono G] [MulRightMono G] in
theorem st_mem {d : Cut G} {k : G} (hk : k ∈ d.val) : k ∈ St d :=
  Subgroup.le_normalizer hk

abbrev Level (G : Type u) [Group G] [LinearOrder G] := Cut G ×ₗ Cut G
def diag (d : Cut G) : Level G := toLex (d,d)
def lev (a : Atom C) : Level G := toLex (turn a.r a.d, a.d)
def shiftL (g : G) (j : Level G) : Level G := toLex (turn g (ofLex j).1, (ofLex j).2)
@[simp] theorem lev_move (g : G) (a : Atom C) : lev (move g a) = shiftL g (lev a) := by
  simp [lev,shiftL,move]
@[simp] theorem lev_rev (a : Atom C) : lev (revA a) = lev a := rfl

theorem shift_mono (g : G) : Monotone (shiftL g) := by
  intro i j h
  rw [Prod.Lex.le_iff'] at h
  change toLex (_, _) ≤ toLex (_, _)
  rw [Prod.Lex.toLex_le_toLex']
  refine ⟨turn_mono g h.1, fun he => h.2 ?_⟩
  exact le_antisymm h.1 ((turn_le g _ _).mp (le_of_eq he.symm))

theorem shift_diag (d : Cut G) {g : G} (hg : g ∈ St d) : shiftL g (diag d) = diag d := by
  simp [shiftL,diag,(turn_eq g d).mpr hg]

theorem at_iff (d : Cut G) (a : Atom C) : At d a ↔ lev a = diag d := by
  simp only [At, lev, diag, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩; rw [h,(turn_eq _ _).mpr k]; exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩; rw [k] at h; exact ⟨k,(turn_eq _ _).mp h⟩

namespace Word
def Under (d : Cut G) (w : Word C) : Prop := ∀ a ∈ w.l, lev a ≤ diag d
def Has (d : Cut G) (w : Word C) : Prop := ∃ a ∈ w.l, At d a
def Out (w : Word C) : Prop := ∀ a ∈ w.l, w.g ∉ (turn a.r a.d).val

theorem Under.out {d : Cut G} {w : Word C} (h : Under d w) (hg : w.g ∉ d.val) : Out w := by
  intro a ha hk
  exact hg (Prod.Lex.monotone_fst _ _ (h a ha) hk)

theorem Under.norm {d : Cut G} {w : Word C} {k : G} (h : Under d w) (hk : k ∈ St d) :
    Under d (norm k w) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [lev_move]
  exact (shift_mono k (h b hb)).trans_eq (shift_diag d hk)

theorem Under.mul {d : Cut G} {u v : Word C} (hu : Under d u) (hv : Under d v)
    (hg : u.g ∈ St d) : Under d (u*v) := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hu _ h
  · exact hv.norm hg _ h

theorem Under.star' {d : Cut G} {w : Word C} (h : Under d w) (hg : w.g ∈ St d) :
    Under d (star w) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [lev_move, lev_rev]
  exact (shift_mono _ (h b (List.mem_reverse.mp hb))).trans_eq (shift_diag d ((St d).inv_mem hg))

theorem norm_Out (k : G) (w : Word C) : Out (norm k w) ↔ Out w := by
  simp only [Out,norm_l,norm_g,List.forall_mem_map,move,mem_turn]
  simp [mul_assoc]

theorem finite_top (l : List (Atom C)) (hn : l ≠ []) :
    ∃ k : G, ∃ d : Cut G, (∀ a ∈ l, lev (move k a) ≤ diag d) ∧
      ∃ a ∈ l, At d (move k a) := by
  classical
  have aux : ∃ a ∈ l, ∀ b ∈ l, lev b ≤ lev a := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      by_cases hl : l = []
      · subst l; exact ⟨a, by simp, by simp⟩
      obtain ⟨b,hb,hmax⟩ := ih hl
      rcases le_total (lev a) (lev b) with h|h
      · exact ⟨b,List.mem_cons_of_mem _ hb,by simpa using And.intro h hmax⟩
      · refine ⟨a, by simp, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl|hm
        · exact le_rfl
        · exact (hmax c hm).trans h
  obtain ⟨a,ha,hmax⟩ := aux
  have he : At a.d (move a.r⁻¹ a) := ⟨rfl, by simp [move]⟩
  refine ⟨a.r⁻¹, a.d, ?_, a, ha, he⟩
  intro b hb
  rw [← (at_iff _ _).mp he,lev_move,lev_move]
  exact shift_mono _ (hmax b hb)

theorem top_one (w : Word C) (h : w.l ≠ []) :
    ∃ k : G, ∃ d : Cut G, Under d (norm k w) ∧ Has d (norm k w) := by
  obtain ⟨k,d,hk,a,ha,he⟩ := finite_top _ h
  refine ⟨k,d,?_,move k a,List.mem_map_of_mem ha,he⟩
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  exact hk c hc

theorem top_two (w v : Word C) (h : w.l ++ v.l ≠ []) :
    ∃ k : G, ∃ d : Cut G, Under d (norm k w) ∧ Under d (norm k v) ∧
      (Has d (norm k w) ∨ Has d (norm k v)) := by
  obtain ⟨k,d,hk,a,ha,he⟩ := finite_top _ h
  rw [List.mem_append] at ha
  refine ⟨k,d,?_,?_,ha.imp (fun p => ⟨move k a,List.mem_map_of_mem p,he⟩)
    (fun p => ⟨move k a,List.mem_map_of_mem p,he⟩)⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hk c (List.mem_append.mpr (.inl hc))
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hk c (List.mem_append.mpr (.inr hc))
end Word
end K228
