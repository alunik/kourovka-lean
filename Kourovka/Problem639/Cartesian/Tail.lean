import Cartesian.Basic

/-!
# Normal subgroups with nontrivial eventual image

For each sufficiently late position, a whole copy of the simple group of
constant tails lies in the image of the normal subgroup. These tails generate
all eventually constant sequences with the prescribed initial segment.
-/

set_option autoImplicit false
universe u
namespace Cartesian
namespace Tail

open Subgroup
variable {S G : Type u} [Group S] [Group G]

/-- The sequence equal to the identity before n and to a from n onward. -/
def step (n : ℕ) : S →* (ℕ → S) where
  toFun a i := if n ≤ i then a else 1
  map_one' := by funext i; simp
  map_mul' := by
    intro a b
    funext i
    simp only [Pi.mul_apply]
    split <;> simp

lemma step_apply (n : ℕ) (a : S) (i : ℕ) :
    step n a i = if n ≤ i then a else 1 := rfl

lemma step_lift {f : G →* (ℕ → S)} {m n : ℕ} (full : Full f m) (hm : m ≤ n)
    (a : S) : ∃ z, f z = step n a := by
  apply full
  · exact ⟨a, n, fun i hi => by rw [step_apply, ite_eq_left hi]⟩
  · intro i hi
    rw [step_apply, ite_eq_right (by omega)]

lemma step_normal {f : G →* (ℕ → S)} {m n : ℕ} (full : Full f m) (hm : m ≤ n)
    {K : Subgroup G} (hn : K.Normal) : ((K.map f).comap (step n)).Normal := by
  constructor
  intro b hb a
  obtain ⟨x, hx, hfx⟩ := mem_map.mp (mem_comap.mp hb)
  obtain ⟨z, hz⟩ := step_lift full hm a
  refine mem_comap.mpr (mem_map.mpr ⟨z * x * z⁻¹, hn.conj_mem _ hx _, ?_⟩)
  simp only [map_mul, map_inv, hz, hfx]

lemma moved [IsSimpleGroup S] (s : Seed S) {c : S} (hc : c ≠ 1) :
    ∃ a : S, w a c ≠ 1 := by
  by_contra! h
  have hm : c ∈ center S := by
    apply mem_center_iff.mpr
    intro a
    have ha := h a
    rw [w, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at ha
    exact ha
  rcases Normal.eq_bot_or_eq_top (center S) with hb | ht
  · rw [hb, mem_bot] at hm
    exact hc hm
  · have hs : s.b ∈ center S := by rw [ht]; exact mem_top _
    have hw := s.fixed
    rw [w, mem_center_iff.mp hs s.t, mul_inv_cancel_right, mul_inv_cancel] at hw
    exact s.ne hw.symm

lemma all_steps [IsSimpleGroup S] (s : Seed S) {f : G →* (ℕ → S)} {m n : ℕ}
    (full : Full f m) (hm : m ≤ n) {K : Subgroup G} (hn : K.Normal)
    {x : G} (hx : x ∈ K) {c : S} (hc : c ≠ 1)
    (he : ∀ i, n ≤ i → f x i = c) : ∀ a : S, step n a ∈ K.map f := by
  obtain ⟨a, ha⟩ := moved s hc
  obtain ⟨z, hz⟩ := step_lift full hm a
  have hw : w a c ∈ (K.map f).comap (step n) := by
    refine mem_comap.mpr (mem_map.mpr
      ⟨w z x, K.mul_mem (hn.conj_mem x hx z) (K.inv_mem hx), ?_⟩)
    funext i
    simp only [w, map_mul, map_inv, hz, Pi.mul_apply, Pi.inv_apply, step_apply]
    by_cases hi : n ≤ i
    · simp only [ite_eq_left hi, he i hi]
    · simp [hi]
  have hn' := step_normal full hm hn
  rcases Normal.eq_bot_or_eq_top ((K.map f).comap (step n)) with hb | ht
  · rw [hb, mem_bot] at hw
    exact (ha hw).elim
  · intro b
    apply mem_comap.mp
    rw [ht]
    exact mem_top _

/-- Peel off the value at n by left division by a constant tail. -/
lemma from_steps (X : Subgroup (ℕ → S)) (m : ℕ)
    (hs : ∀ n, m ≤ n → ∀ a : S, step n a ∈ X) (d : ℕ) :
    ∀ n, m ≤ n → ∀ (y : ℕ → S) (a : S), (∀ i, i < n → y i = 1) →
      (∀ i, n + d ≤ i → y i = a) → y ∈ X := by
  induction d with
  | zero =>
    intro n hm y a hz he
    have hy : y = step n a := by
      funext i
      rw [step_apply]
      split
      · exact he i (by omega)
      · exact hz i (by omega)
    rw [hy]
    exact hs n hm a
  | succ d ih =>
    intro n hm y a hz he
    let u := step n (y n)
    have hu : u ∈ X := hs n hm _
    have hsmall : ∀ i, i < n + 1 → (u⁻¹ * y) i = 1 := by
      intro i hi
      by_cases h : i = n
      · subst i
        simp [u, step_apply]
      · have hlt : i < n := by omega
        simp [u, step_apply, hz i hlt, not_le.mpr hlt]
    have hlarge : ∀ i, n + 1 + d ≤ i → (u⁻¹ * y) i = (y n)⁻¹ * a := by
      intro i hi
      simp only [u, Pi.mul_apply, Pi.inv_apply, step_apply, ite_eq_left (show n ≤ i by omega),
        he i (by omega)]
    have hz' := ih (n + 1) (by omega) _ _ hsmall hlarge
    simpa only [mul_inv_cancel_left] using X.mul_mem hu hz'

end Tail

theorem tail {S G : Type u} [Group S] [Group G] [IsSimpleGroup S] (s : Seed S)
    (f : G →* (ℕ → S)) (p : G →* S) (ev : ∀ x, EC (f x) (p x)) (m : ℕ)
    (full : Full f m) (K : Subgroup G) (hn : K.Normal) (ne : ¬ K ≤ p.ker) :
    ∃ m' : ℕ, m < m' ∧ Full (f.comp K.subtype) m' := by
  obtain ⟨x, hx, hne⟩ := IsConcreteLE.not_le_iff_exists.mp ne
  have hc : p x ≠ 1 := fun h => hne (MonoidHom.mem_ker.mpr h)
  obtain ⟨j, hj⟩ := ev x
  let r := max (m + 1) j
  have hs : ∀ n, r ≤ n → ∀ a : S, Tail.step n a ∈ K.map f := by
    intro n hn'
    exact Tail.all_steps s full (by omega) hn hx hc (fun i hi => hj i (by omega))
  refine ⟨r, by omega, ?_⟩
  intro y hy hz
  obtain ⟨a, d, hd⟩ := hy
  have hm := Tail.from_steps _ r hs d r le_rfl y a hz (fun i hi => hd i (by omega))
  obtain ⟨z, hz', he⟩ := Subgroup.mem_map.mp hm
  exact ⟨⟨z, hz'⟩, he⟩

end Cartesian
