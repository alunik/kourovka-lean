import K2148.Push
import K2148.SeparatorMetric
import K2148.Permitted
import K2148.Lifts

namespace K2148.Cay
open Correction
open Classical
noncomputable section
variable {G Q : Type} [Group G] [Group Q] {H : Subgroup G} {X Y : Cay G}
  {K L : ℕ} {p : G →* Q} {u : G} {f : G ⧸ H → G}

/-- A step in any lift can be changed by a power of the filling element,
retaining the given projected path. -/
theorem reroute (hs : X.Shortcuts Y H)
    (he : Equivariant (MonoidHom.id G) f) (hu : f (QuotientGroup.mk 1) = u)
    (hm : u ∈ H) (hz : p u = 1) {U : G ⧸ H} {q : ℕ → G} (hq : Y.Walk q L)
    {k : ℕ} (hk : k < L) (h₁ : At U (q k)) (h₂ : At U (q (k+1))) (m : ℤ) :
    ∃ r, Y.Walk r L ∧ r L = f U ^ m * q L ∧
      (∀ i, p (r i) = p (q i)) ∧ (∀ i ≤ k, r i = q i) := by
  have hf : f U = q k * u * (q k)⁻¹ := by
    have e := he (q k) (QuotientGroup.mk 1)
    rw [MonoidHom.id_apply, MulAction.Quotient.smul_mk, smul_eq_mul,
      mul_one, hu, show QuotientGroup.mk (q k) = U from h₁] at e
    exact e
  let r := fun i => if i ≤ k then q i else f U ^ m * q i
  refine ⟨r, ?_, by simp [r,not_le.mpr hk], ?_, fun i hi => by simp [r,hi]⟩
  · intro i hi
    rcases lt_trichotomy i k with h|h|h
    · simpa only [r,ite_eq_left (le_of_lt h),ite_eq_left (Nat.succ_le_of_lt h)] using hq i hi
    · subst i
      simp only [r, le_refl, ite_true, Nat.not_succ_le_self, ite_false]
      apply (hs _ _).mpr
      right
      apply QuotientGroup.eq.mpr
      have hh := QuotientGroup.eq.mp (h₁.trans h₂.symm)
      rw [hf, conj_zpow, mul_assoc, mul_assoc, inv_mul_cancel_left]
      exact H.mul_mem (H.zpow_mem hm m) hh
    · simp only [r, ite_eq_right (not_le.mpr h),
        ite_eq_right (not_le.mpr (Nat.lt_succ_of_lt h)), Y.left]
      exact hq i hi
  · intro i
    unfold r
    split
    · rfl
    · simp [hf,hz]

theorem shift_path (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (he : Equivariant (MonoidHom.id G) f) (hu : f (QuotientGroup.mk 1) = u)
    (hm : u ∈ H) (hz : p u = 1) {q : ℕ → G} (hq : Y.Geo q L) (h0 : q 0 = 1)
    (a : G) (l : List ((G ⧸ H) × ℤ))
    (horder : (l.map Prod.fst).Pairwise fun U V => Y.dist a U < Y.dist a V)
    (hmarks : ∀ U ∈ l.map Prod.fst, X.Separator Y K a (a*q L) U)
    (s : ℕ) (hsL : s ≤ L) (hs' : ∀ U ∈ l.map Prod.fst, s ≤ Y.dist a U) :
    ∃ r, Y.Walk r L ∧ r L = step f a l (q L) ∧
      (∀ i, p (r i) = p (q i)) ∧ (∀ i ≤ s, r i = q i) := by
  induction l generalizing s with
  | nil => exact ⟨q,hq.1,by simp [step],fun _ => rfl,fun _ _ => rfl⟩
  | cons w l ih =>
    obtain ⟨U,m⟩ := w
    rw [List.map_cons,List.pairwise_cons] at horder
    have hsep := hmarks U (by simp)
    obtain ⟨hc,ha⟩ := hf.for_separator hs hsep
    have hb := (hf.for_separator hs hsep.symm).2
    let k := Y.dist a U
    have hd : Y.d a (a*q L) = L := by
      simpa only [h0, mul_one] using (Y.left a (q 0) (q L)).trans hq.2
    have hlen : L = k + 1 + Y.dist (a*q L) U := hd.symm.trans hc
    have hk : k < L := by omega
    have hs₀ : s ≤ k := hs' U (by simp)
    have path (i : ℕ) (hi : i ≤ L) : Y.Between a (a*q L) (a*q i) ∧ Y.d a (a*q i) = i := by
      have h₁ : Y.d a (a*q i) = i := by
        simpa only [h0,mul_one] using (Y.left a (q 0) (q i)).trans (hq.start_dist hi)
      refine ⟨?_,h₁⟩
      rw [Between, h₁, hd, Y.left, hq.dist hi le_rfl, Nat.add_sub_of_le hi]
    obtain ⟨r, hr, hrL, hrp, hrk⟩ := ih horder.2
      (fun V hV => hmarks V (List.mem_cons_of_mem _ hV)) (k+1) hk
      (fun V hV => horder.1 V hV)
    have h₁ : At (a⁻¹ • U) (r k) := by
      rw [hrk _ (by omega)]
      simpa only [inv_mul_cancel_left] using
        (ha _ (path k hk.le).1 (path k hk.le).2).smul a⁻¹
    have h₂ : At (a⁻¹ • U) (r (k+1)) := by
      rw [hrk _ le_rfl]
      obtain ⟨hb₁,hb₂⟩ := path (k+1) hk
      unfold Between at hb₁
      have hb₃ : Y.d (a*q L) (a*q (k+1)) = Y.dist (a*q L) U := by
        rw [Y.symm]; omega
      have hb₄ : Y.Between (a*q L) a (a*q (k+1)) := by
        rw [Between,Y.symm (a*q L) a,Y.symm _ a,hb₃]; omega
      simpa only [inv_mul_cancel_left] using (hb _ hb₄ hb₃).smul a⁻¹
    obtain ⟨r',hr',hr'L,hr'p,hr'k⟩ := reroute hs he hu hm hz hr hk h₁ h₂ m
    refine ⟨r',hr',?_,fun i => (hr'p i).trans (hrp i),
      fun i hi => (hr'k i (by omega)).trans (hrk i (by omega))⟩
    rw [hr'L,hrL,step,step,word_cons,mul_assoc]

end
end K2148.Cay
