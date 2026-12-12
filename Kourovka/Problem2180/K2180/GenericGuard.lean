import K2180.GenericLocal

/-! A protected set and the first-visit containment follow from ordinary
fixed-point barriers for the original, unperturbed word. -/
noncomputable section
namespace K2180.Generic.Fibers

open Set History Correction
variable {I T : Type} {d : ℕ} (L : Fibers I d)

def exposed (w : Word d) (M : Letter d → Set I) : Set I :=
  {i | ∃ a u v, w = u ++ a :: v ∧ L.walk v i ∈ M a}

def protectedSet (w : Word d) (M : Letter d → Set I) : Set I :=
  {i | ∃ n : ℤ, (L.walk w ^ n) i ∈ L.exposed w M}

theorem protected_shields (w : Word d) (M : Letter d → Set I) :
    L.Shields w (L.protectedSet w M) M := by
  intro a u v hw i hi
  refine ⟨0,?_⟩
  rw [zpow_zero]
  exact ⟨a,u,v,hw,hi⟩

theorem protected_iff (w : Word d) (M : Letter d → Set I) (i : I) :
    L.walk w i ∈ L.protectedSet w M ↔ i ∈ L.protectedSet w M := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n+1,?_⟩
    rw [zpow_add,zpow_one]
    exact hn
  · rintro ⟨n,hn⟩
    refine ⟨n-1,?_⟩
    change (L.walk w ^ (n-1) * L.walk w) i ∈ _
    rw [← zpow_add_one, sub_add_cancel]
    exact hn

def Labelled (s : Tuple d) (x : I → ℝ) : Prop :=
  ∀ a i, x (L.act a i) = s a (x i)

variable {L} {s : Tuple d} {x : I → ℝ} {w : Word d}
  {M : Letter d → Set I} {l r : ℝ}

lemma Labelled.turn (h : L.Labelled s x) (a : Letter d) (i : I) :
    x (L.turn a i) = signed s a (x i) := by
  rcases a with ⟨j,_|_⟩
  · change x ((L.act j).symm i) = (s j).symm (x i)
    apply (s j).injective
    rw [← h j, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
  · exact h j i

lemma Labelled.walk (h : L.Labelled s x) (v : Word d) (i : I) :
    x (L.walk v i) = eval s v (x i) := by
  rw [apply_eval]
  induction v with
  | nil => rfl
  | cons a v ih =>
    change x (L.turn a (L.walk v i)) = signed s a (run (signed s) v (x i))
    rw [h.turn,ih]

lemma Labelled.guard (h : L.Labelled s x)
    (hl : eval s w l = l) (hr : eval s w r = r) (i : I) (n : ℤ) :
    x ((L.walk w ^ n) i) ∈ Ioo l r ↔ x i ∈ Ioo l r := by
  have hstep (j : I) : x (L.walk w j) ∈ Ioo l r ↔ x j ∈ Ioo l r := by
    rw [h.walk]
    have ha : l < eval s w (x j) ↔ l < x j :=
      by simpa only [hl] using (eval s w).lt_iff_lt (x := l) (y := x j)
    have hb : eval s w (x j) < r ↔ x j < r :=
      by simpa only [hr] using (eval s w).lt_iff_lt (x := x j) (y := r)
    exact and_congr ha hb
  have en (j : ℤ) : L.walk w ^ (j+1) = L.walk w * L.walk w ^ j := by
    rw [add_comm j, zpow_add, zpow_one]
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ k ih =>
    rw [en, Equiv.Perm.mul_apply, hstep]
    exact ih
  | pred k ih =>
    rw [← hstep ((L.walk w ^ (-(k:ℤ) - 1)) i), ← Equiv.Perm.mul_apply,
      ← en, sub_add_cancel]
    exact ih

/-- An entire protected orbit has the same barriers as any one visit.
The displacement budget is needed only for a single suffix. -/
theorem Labelled.protected_inside (h : L.Labelled s x)
    (hl : eval s w l = l) (hr : eval s w r = r)
    (i : I) (a : Letter d) (u v : Word d) (_hw : w = u ++ a :: v)
    (n : ℤ) (R : ℝ)
    (bound : ∀ z, |eval s v z - z| ≤ R)
    (band : ∀ j ∈ M a, x j ∈ Ioo (l + R) (r - R))
    (hit : L.walk v ((L.walk w ^ n) i) ∈ M a) : x i ∈ Ioo l r := by
  have hj := band _ hit
  rw [h.walk] at hj
  apply (h.guard hl hr i n).mp
  obtain ⟨e₁,e₂⟩ := abs_le.mp (bound (x ((L.walk w ^ n) i)))
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

theorem Labelled.localize (h : L.Labelled s x)
    (hl : eval s w l = l) (hr : eval s w r = r) (R : ℝ)
    (bound : ∀ a u v, w = u ++ a :: v → ∀ z, |eval s v z - z| ≤ R)
    (band : ∀ a j, j ∈ M a → x j ∈ Ioo (l + R) (r - R)) :
    L.protectedSet w M ⊆ x ⁻¹' Ioo l r := by
  rintro i ⟨n,a,u,v,hw,hit⟩
  exact h.protected_inside hl hr i a u v hw n R (bound a u v hw) (band a) hit

end K2180.Generic.Fibers
