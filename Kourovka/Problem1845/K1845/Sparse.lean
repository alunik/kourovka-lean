import K1845.Binomial

namespace K1845

/-- A run of zeros advances to the indicated antidiagonal. -/
theorem propagate {p a s m c t : ℕ} (C : ℕ → ℕ → ZMod p)
    (hrec : ∀ i j, a ≤ i → a ≤ j → i+j+c+1 ≤ t → C i j = C (i+1) j + C i (j+1))
    (hma : a ≤ m) (ht : m+c+a+s-1 ≤ t)
    (hz : ∀ i, a ≤ i → i < a+s → C i m = 0) :
    ∀ j i, a ≤ i → i+j < a+s → C i (m+j) = 0 := by
  intro j
  induction j with
  | zero => exact hz
  | succ j ih =>
    intro i hi hij
    have e := hrec i (m+j) hi (by omega) (by omega)
    rw [ih _ hi (by omega), ih _ (by omega) (by omega), zero_add] at e
    exact e.symm

theorem sparse_impossible {p a s r m c t : ℕ} [Fact p.Prime]
    (f : ℕ → ℕ) (hs : 1 ≤ s) (ha : 2 ≤ a) (hr : a+s ≤ r) (hm : m = 2*r+1+c)
    (ht : m+c+a+s-1 ≤ t) (hp : t < p)
    (hc : ∀ I : Finset ℕ, (∀ i ∈ I, 2 ≤ i) → (I.image f).card ≤ s)
    (C : ℕ → ℕ → ZMod p)
    (hd : ∀ i, a ≤ i → i+i+c ≤ t → C i i = 0)
    (hrec : ∀ i j, a ≤ i → a ≤ j → i+j+c+1 ≤ t → C i j = C (i+1) j + C i (j+1))
    (hz : ∀ i, a ≤ i → i < a+s → C i m = 0)
    (hnz : C r (r+1) ≠ 0)
    (he : ∀ k, a ≤ k → k < r → C k (k+1) = 0)
    (hval : ∀ k, a ≤ k → 2*k+1+c ≤ t → C k (k+1) ≠ 0 → f k = 2*k+1+c) : False := by
  let H := m+s-1-a
  have hH : H+a+a+c ≤ t := by unfold H; omega
  have hlim : 2*(r-a)+1 ≤ H := by unfold H; omega
  let D (i j : ℕ) := C (a+i) (a+j)
  apply pascal_false (H := H) hs (by omega : H < p) D
  · intro i hi
    exact hd _ (by omega) (by omega)
  · intro i j hij
    exact hrec (a+i) (a+j) (by omega) (by omega) (by omega)
  · intro i hi
    have eq : a+(H-i) = m+(s-1-i) := by unfold H; omega
    unfold D
    rw [eq]
    exact propagate C hrec (by omega : a ≤ m) ht hz _ _ (by omega) (by omega)
  · intro k hk _
    exact he (a+k) (by omega) (by omega)
  · refine ⟨r-a, hlim, ?_⟩
    unfold D
    rwa [← Nat.add_assoc, Nat.add_sub_of_le (by omega : a ≤ r)]
  · let K := (Finset.range (H+1)).filter
      (fun k => 2*k+1 ≤ H ∧ D k (k+1) ≠ 0)
    have hK (k) (hk : k ∈ K) : f (a+k) = 2*(a+k)+1+c := by
      obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
      exact hval _ (by omega) (by omega) hk2
    have inj : Set.InjOn (f ∘ fun x => a+x) (K : Set ℕ) := by
      intro x hx y hy h
      change f (a+x) = f (a+y) at h
      rw [hK x hx, hK y hy] at h
      omega
    have bound := hc (K.image (fun k => a+k)) (by
      intro i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      omega)
    rw [Finset.image_image, Finset.card_image_of_injOn inj] at bound
    exact bound

end K1845
