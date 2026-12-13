import K544.Spans

/-! A finite product of averaging maps annihilates each element of a marker span. -/

namespace K544
namespace Sweeping

open WreathModel

variable {H : Type} [Group H]

def shift (u : H) : (H → ZMod 3) →+ (H → ZMod 3) where
  toFun a y := a (u⁻¹ * y)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shift_mul (u v : H) (a : H → ZMod 3) :
    shift u (shift v a) = shift (u * v) a := by
  funext y
  simp [shift, mul_assoc]

theorem shift_one (a : H → ZMod 3) : shift (1 : H) a = a := by
  funext y
  simp [shift]

def plus (u : H) : (H → ZMod 3) →+ (H → ZMod 3) := AddMonoidHom.id _ + shift u

theorem cancel {u : H} (hu : u * u = 1) (a : H → ZMod 3) :
    plus u (a - shift u a) = 0 := by
  change a - shift u a + shift u (a - shift u a) = 0
  rw [map_sub, shift_mul, hu, shift_one]
  abel

theorem preserve {u v : H} (hc : u * v = v * u) (a : H → ZMod 3) :
    plus v (a - shift u a) = plus v a - shift u (plus v a) := by
  change a - shift u a + shift v (a - shift u a) =
    a + shift v a - shift u (a + shift v a)
  rw [map_sub, map_add, shift_mul, shift_mul, hc]
  abel

def action (f : Word →* Element H) : List Word → ((H → ZMod 3) →+ (H → ZMod 3))
  | [] => AddMonoidHom.id _
  | v :: vs => (action f vs).comp (plus (f v).actor)

theorem action_cons (f : Word →* Element H) (v : Word) (vs : List Word)
    (a : H → ZMod 3) : action f (v :: vs) a = action f vs (plus (f v).actor a) := rfl

/-- The difference from one marker survives as a difference until that marker occurs. -/
theorem annihilate {i : ℕ} (hi : 0 < i) (hH : Allowed H) (f : Word →* Element H)
    {w : Word} (hw : Hit i w) (l : List Word) (hl : ∀ v ∈ l, Hit i v) (hm : w ∈ l)
    (a : H → ZMod 3) : action f l (a - shift (f w).actor a) = 0 := by
  have hw' : Hit i (f w).actor := (hw.map f).map (project H)
  induction l generalizing a with
  | nil => simp at hm
  | cons v l ih =>
    rw [action_cons]
    rcases List.mem_cons.mp hm with he | hm
    · subst v
      rw [cancel (hH.sq hi hw'), map_zero]
    · have hv : Hit i (f v).actor := ((hl v (by simp)).map f).map (project H)
      rw [preserve (hH.comm hi hi hw' hv)]
      exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hm _

theorem eval_avg (f : Word →* Element H) (v x : Word) (hx : (f x).actor = 1) :
    (f (avg v x)).actor = 1 ∧ (f (avg v x)).base = plus (f v).actor (f x).base := by
  constructor
  · simp [avg, hx]
  · funext y
    simp [avg, hx, plus, shift]

theorem eval_sweep (f : Word →* Element H) (l : List Word) (x : Word)
    (hx : (f x).actor = 1) :
    (f (sweep l x)).actor = 1 ∧ (f (sweep l x)).base = action f l (f x).base := by
  induction l generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons v l ih =>
    obtain ⟨ha, hb⟩ := eval_avg f v x hx
    rw [action_cons, ← hb]
    exact ih _ ha

theorem eval_cmt (f : Word →* Element H) (a w : Word) (ha : (f a).actor = 1) :
    (f (cmt a w)).actor = 1 ∧
      (f (cmt a w)).base = (f a).base - shift (f w).actor (f a).base := by
  constructor
  · simp [cmt, ha]
  · funext y
    simp [cmt, ha, shift, sub_eq_add_neg]
    abel

theorem power (hH : Allowed H) (f : Word →* Element H) (a : Word) :
    (f (a ^ 16)).actor = 1 := by
  change (project H) (f (a ^ 16)) = 1
  rw [map_pow, map_pow, hH.exp]

/-- A list suffices if *any* list of these markers containing it kills the base coordinate.
This formulation lets multiplication combine the lists without constraining their order. -/
def Killed (i : ℕ) (x : Word) : Prop :=
  ∃ l : List Word, (∀ v ∈ l, Hit i v) ∧
    ∀ m : List Word, (∀ v ∈ m, Hit i v) → (∀ v ∈ l, v ∈ m) →
    ∀ (H : Type) [Group H], Allowed H → ∀ f : Word →* Element H, action f m (f x).base = 0

def InLamp (x : Word) : Prop :=
  ∀ (H : Type) [Group H], Allowed H → ∀ f : Word →* Element H, (f x).actor = 1

theorem span_killed {i : ℕ} (hi : 0 < i) {x : Word} (hx : x ∈ spanAt i) :
    InLamp x ∧ Killed i x := by
  unfold spanAt at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, w, hw, rfl⟩ := hx
    constructor
    · intro H _ hH f
      exact (eval_cmt f _ w (power hH f a)).1
    · refine ⟨[w], by simpa using hw, ?_⟩
      intro m hm hm' H _ hH f
      rw [(eval_cmt f _ w (power hH f a)).2]
      exact annihilate hi hH f hw m hm (hm' w (by simp)) _
  | one =>
    constructor
    · intro H _ hH f
      simp
    · refine ⟨[], by simp, ?_⟩
      intro m hm hm' H _ hH f
      rw [map_one]
      exact map_zero (action f m)
  | mul x y _ _ ihx ihy =>
    obtain ⟨hx, l, hl, hl'⟩ := ihx
    obtain ⟨hy, r, hr, hr'⟩ := ihy
    constructor
    · intro H _ hH f
      simp [hx H hH f, hy H hH f]
    · refine ⟨l ++ r, ?_, ?_⟩
      · intro v hv
        exact (List.mem_append.mp hv).elim (hl v) (hr v)
      · intro m hm hsub H _ hH f
        have h1 := hl' m hm (fun v hv => hsub v (List.mem_append.mpr (.inl hv))) H hH f
        have h2 := hr' m hm (fun v hv => hsub v (List.mem_append.mpr (.inr hv))) H hH f
        have hb : (f (x * y)).base = (f x).base + (f y).base := by
          funext z
          simp [hx H hH f]
        rw [hb, map_add, h1, h2, add_zero]
  | inv x _ ih =>
    obtain ⟨hx, l, hl, hl'⟩ := ih
    constructor
    · intro H _ hH f
      simp [hx H hH f]
    · refine ⟨l, hl, ?_⟩
      intro m hm hsub H _ hH f
      have hb : (f x⁻¹).base = -(f x).base := by
        funext z
        simp [hx H hH f]
      rw [hb, map_neg, hl' m hm hsub H hH f, neg_zero]

end Sweeping

theorem swept {i : ℕ} (hi : 0 < i) {x : Word} (hx : x ∈ spanAt i) :
    InBase x ∧ ∃ l : List Word, (∀ v ∈ l, Hit i v) ∧ sweep l x ∈ parcel := by
  obtain ⟨hb, l, hl, hkill⟩ := Sweeping.span_killed hi hx
  refine ⟨hb, l, hl, ?_⟩
  intro H _ hH
  change ∀ f : Word →* WreathModel.Element H, f (sweep l x) = 1
  intro f
  obtain ⟨ha, he⟩ := Sweeping.eval_sweep f l x (hb H hH f)
  exact WreathModel.Element.ext (he.trans (hkill l hl (fun _ h => h) H hH f)) ha

end K544
