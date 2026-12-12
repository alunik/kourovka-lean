import K2148.Filling
import K2148.Center
import K2148.Target

namespace K2148

variable {E : Type} [Group E] {z : E} {A : Subgroup E → Prop} {M : ℝ}

/-- An equation on the two generator images already holds in this quotient. -/
def Broken (N : Subgroup E) (f : FreeGroup Bool →* E) : Prop :=
  ∃ w, w ≠ 1 ∧ f w ∈ N

/-- Supply of fillable elements in each surviving free subgroup. -/
def Supply (A : Subgroup E → Prop) (z : E) : Prop :=
  ∀ N : Subgroup E, N.Normal → A N → Survives N z →
    ∀ f : FreeGroup Bool →* E, ¬ Broken N f → ∃ w, w ≠ 1 ∧ Available A N z (f w)

/-- Stay strictly below one fixed ceiling at every finite stage. -/
structure Stage (A : Subgroup E → Prop) (z : E) (M : ℝ) where
  N : Subgroup E
  [normal : N.Normal]
  geometry : A N
  power : DerivedPower N z
  D : ℝ
  positive : 0 < D
  below : D < M
  bound : Estimate N z D

attribute [instance] Stage.normal

theorem advance (dual : Bavard) (hz : ∀ x, Commute x z) (supply : Supply A z)
    (S : Stage A z M) (f : FreeGroup Bool →* E) :
    ∃ S' : Stage A z M, S.N ≤ S'.N ∧ Broken S'.N f := by
  by_cases h : Broken S.N f
  · exact ⟨S, le_rfl, h⟩
  obtain ⟨w, hw, hav⟩ := supply S.N S.normal S.geometry S.bound.survives f h
  obtain ⟨v, hv⟩ := noncentral hw
  let δ := (M-S.D)/3
  have hd : 0 < δ := by unfold δ; linarith [S.below]
  obtain ⟨q, hq, hqz, hqN⟩ := dual.charge S.power S.bound S.positive
    (show S.D < S.D + δ by linarith)
  choose j hj using fun n : ℕ => hq.round hqz (hz (f w ^ n))
  obtain ⟨n, hn, ha, hb⟩ := hav.choose_depth hq hqz hqN hd j hj
  refine ⟨⟨adjoin S.N ((f w)^n*z^(j n)), ha, S.power.mono (le_adjoin _ _),
    S.D + δ + δ, ?_, ?_, hb⟩, le_adjoin _ _, killed_word hz S.N f hv hn _⟩
  · linarith [S.positive]
  · unfold δ
    linarith [S.below]

theorem limit_estimate (S : ℕ → Stage A z M) (hm : Monotone fun i => (S i).N) :
    Estimate (unionN (fun i => (S i).N) hm) z M := by
  intro r L hr
  obtain ⟨i, hi⟩ := mem_unionN.mp hr
  exact ((S i).bound r L hi).trans
    (mul_le_mul_of_nonneg_left (S i).below.le (by positivity))

theorem iterate_fillings [Countable E] (dual : Bavard) (hz : ∀ x, Commute x z)
    (supply : Supply A z) (start : Stage A z M) : Counterexample := by
  obtain ⟨a, ha⟩ := enumerate E
  choose next hnext hb using advance dual hz supply (M := M)
  let S : ℕ → Stage A z M := Nat.rec start (fun i s => next s (a i))
  let N := fun i => (S i).N
  have hm : Monotone N := monotone_nat_of_le_succ (fun i => hnext (S i) (a i))
  have inst : ∀ i, (N i).Normal := fun i => (S i).normal
  have hnorm : (unionN N hm).Normal := @unionN_normal E _ N hm inst
  have hle : start.N ≤ unionN N hm := fun _ h => mem_unionN.mpr ⟨0, h⟩
  have hp := start.power.mono hle
  have he := limit_estimate S hm
  have hM : 0 < M := start.positive.trans start.below
  apply (dual.charge (N := unionN N hm) hp he hM (show M < M+1 by linarith)).counterexample hp
  intro f
  obtain ⟨i, rfl⟩ := ha f
  obtain ⟨w, hw, hr⟩ := hb (S i) (a i)
  exact ⟨w, hw, mem_unionN.mpr ⟨i+1, hr⟩⟩

end K2148
