import K2148.Walk


/-! The metric induced on a quotient by the images of the unit steps. -/
namespace K2148.Cay
noncomputable section
variable {G Q : Type} [Group G] [Group Q] (Y : Cay G) (p : G →* Q)

def Push (Z : Cay Q) : Prop :=
  (∀ a b, Z.d (p a) (p b) ≤ Y.d a b) ∧
  (∀ a b, ∃ x, p x = a⁻¹*b ∧ Y.d 1 x = Z.d a b)

theorem push_exists (hp : Function.Surjective p) : ∃ Z, Y.Push p Z := by
  let d := fun a b : Q => sInf {i | ∃ x, p x = a⁻¹*b ∧ Y.d 1 x = i}
  have lift (a b : Q) : ∃ x, p x = a⁻¹*b ∧ Y.d 1 x = d a b := by
    obtain ⟨x,hx⟩ := hp (a⁻¹*b)
    exact Nat.sInf_mem (s := {i | ∃ y, p y = a⁻¹*b ∧ Y.d 1 y = i}) ⟨_,x,hx,rfl⟩
  have le {a b : Q} {x : G} (hx : p x = a⁻¹*b) : d a b ≤ Y.d 1 x :=
    Nat.sInf_le (s := {i | ∃ y, p y = a⁻¹*b ∧ Y.d 1 y = i}) ⟨x,hx,rfl⟩
  have short (x y : G) : d (p x) (p y) ≤ Y.d x y := by
    have h := le (a := p x) (b := p y) (x := x⁻¹*y) (by simp)
    rwa [← Y.left x 1, mul_one, mul_inv_cancel_left] at h
  have left (g a b : Q) : d (g*a) (g*b) = d a b := by
    simp only [d, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have flip (a b : Q) : d a b ≤ d b a := by
    obtain ⟨x,hx,h⟩ := lift b a
    have e := le (a := a) (b := b) (x := x⁻¹) (by simp [hx])
    rwa [← Y.left x 1, mul_one, mul_inv_cancel, Y.symm, h] at e
  have tri (a b c : Q) : d a c ≤ d a b + d b c := by
    obtain ⟨x,hx,h⟩ := lift a b
    obtain ⟨y,hy,h'⟩ := lift b c
    refine (le (a := a) (b := c) (x := x*y) (by simp [hx,hy,mul_assoc])).trans ?_
    rw [← h, ← h', ← Y.left x 1 y, mul_one]
    exact Y.tri _ _ _
  have split (a b : Q) (i : ℕ) (hi : i ≤ d a b) :
      ∃ c, d a c = i ∧ d a c + d c b = d a b := by
    obtain ⟨x,hx,h⟩ := lift a b
    obtain ⟨y,hy,hy'⟩ := Y.split 1 x i (hi.trans_eq h.symm)
    have h₁ := short 1 y
    have h₂ := short y x
    rw [map_one, ← left a 1 (p y), mul_one] at h₁
    rw [hx, ← left a (p y), mul_inv_cancel_left] at h₂
    have := tri a (a*p y) b
    exact ⟨a*p y, by omega, by omega⟩
  have sep (a b : Q) (he : d a b = 0) : a = b := by
    obtain ⟨x,hx,h⟩ := lift a b
    rw [← Y.sep (h.trans he),map_one] at hx
    exact inv_mul_eq_one.mp hx.symm
  have refl (a : Q) : d a a = 0 := Nat.eq_zero_of_le_zero
    ((le (x := 1) (by simp)).trans_eq (Y.self 1))
  exact ⟨⟨d,refl,fun {a b} => sep a b,fun a b => le_antisymm (flip a b) (flip b a),
    tri,left,split⟩,short,lift⟩

variable {Y p} {Z : Cay Q}
theorem Push.lift (hz : Y.Push p Z) {x : G} (b : Q) :
    ∃ y, p y = b ∧ Y.d x y = Z.d (p x) b := by
  obtain ⟨u,hu,hd⟩ := hz.2 (p x) b
  exact ⟨x*u, by rw [map_mul, hu, mul_inv_cancel_left], by simpa using (Y.left x 1 u).trans hd⟩

theorem proper_of_unit (Z : Cay Q) (hp : Set.Finite {x | Z.d 1 x ≤ 1}) : Z.Proper := by
  intro a r
  induction r with
  | zero =>
    apply (Set.finite_singleton a).subset
    intro x hx
    exact (Z.sep (Nat.eq_zero_of_le_zero hx)).symm
  | succ r ih =>
    apply (ih.image2 (· * ·) hp).subset
    intro x hx
    change Z.d a x ≤ r+1 at hx
    obtain ⟨y,hy,hy'⟩ := Z.split a x (min r (Z.d a x)) (min_le_right _ _)
    refine ⟨y, hy.le.trans (min_le_left _ _), y⁻¹*x, ?_, mul_inv_cancel_left _ _⟩
    change Z.d 1 (y⁻¹*x) ≤ 1
    rw [← Z.left y 1, mul_one, mul_inv_cancel_left]
    omega

theorem Push.proper {X : Cay G} {H : Subgroup G} (hz : Y.Push p Z)
    (hx : X.Proper) (hs : X.Shortcuts Y H) (hf : Set.Finite (p '' (H : Set G))) : Z.Proper := by
  apply proper_of_unit
  apply (((hx 1 1).image p).union hf).subset
  intro x h
  obtain ⟨v,hv,he⟩ := hz.2 1 x
  rw [inv_one, one_mul] at hv
  rcases (hs 1 v).mp (he.le.trans h) with hl|hr
  · exact .inl ⟨v,hl,hv⟩
  · exact .inr ⟨v,by simpa using (QuotientGroup.eq.mp hr),hv⟩

end
end K2148.Cay
