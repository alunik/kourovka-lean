import K2148.JumpPattern
import K2148.JumpCompare
import K2148.Orientation

/-! A periodic sequence of three distinguishable crossings cannot be reversed.
Two widely spaced matched crossings suffice, as the gap is exact. -/
namespace K2148.Cay.JumpPattern
variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ} {w : G}
  (J : X.JumpPattern Y H K w) {N d : ℕ} {p : ℕ → G}

def Labels (p : ℕ → G) (N : ℕ) : Prop :=
  ∀ i < N, if i%J.L = 0 then
      X.d (p i) (p (i+1)) = J.T (i/J.L%3) ∧
      (QuotientGroup.mk (p i) : G ⧸ H) = QuotientGroup.mk (p (i+1))
    else X.d (p i) (p (i+1)) ≤ J.threshold

theorem labels_translate (h : J.Labels p N) (g : G) : J.Labels (fun i => g*p i) N := by
  intro i hi
  have hl := h i hi
  split at hl <;> rename_i he
  · rw [ite_eq_left he,X.left]
    exact ⟨hl.1,congrArg (fun U : G ⧸ H => g • U) hl.2⟩
  · rw [ite_eq_right he,X.left]; exact hl

theorem paired (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    {q : ℕ → G} (hp : Y.Geo p N) (hq : Y.Geo q N) (hl : J.Labels p N)
    (hr : J.Labels q N) (ha : Y.d (p 0) (q N) ≤ d) (hb : Y.d (p N) (q 0) ≤ d)
    {i : ℕ} (hi : d < i) (hi' : d+i+1 < N) (hd : i%J.L = 0) :
    ∃ (U : G ⧸ H) (j : ℕ), j < N ∧ At U (p i) ∧ At U (p (i+1)) ∧
      At U (q j) ∧ At U (q (j+1)) ∧ i+j+1 ≤ N+d ∧ N ≤ i+j+1+d ∧
      j%J.L = 0 ∧ j/J.L%3 = i/J.L%3 := by
  have hiN : i < N := by omega
  have he := hl i hiN
  rw [ite_eq_left hd] at he
  have hil := Nat.mod_lt (i/J.L) (by decide : 0 < 3)
  have h₁ := J.long _ hil
  let U : G ⧸ H := QuotientGroup.mk (p i)
  have hu : At U (p (i+1)) := he.2.symm
  obtain ⟨j,hj,hj₁,hj₂,hlo,hup,h₃,h₄⟩ :=
    hf.jump_compare hs hp hq ha hb hi hi' (U := U) rfl hu (by rw [he.1]; omega)
  refine ⟨U,j,hj,rfl,hu,hj₁,hj₂,h₃,h₄,?_⟩
  rw [he.1] at hlo hup
  have hj' := hr j hj
  split at hj' <;> rename_i hjL
  · refine ⟨hjL,?_⟩
    rw [hj'.1] at hlo hup
    by_contra hne
    have := J.gap _ (Nat.mod_lt (j/J.L) (by decide : 0 < 3)) _ hil hne
    omega
  · omega

private theorem impossible_gap {i k j l L : ℕ}
    (hi : i%L = 0) (hk : k%L = 0) (hj : j%L = 0) (hl : l%L = 0)
    (hi' : i/L%3 = 0) (hk' : k/L%3 = 1)
    (hj' : j/L%3 = i/L%3) (hl' : l/L%3 = k/L%3)
    (hik : i < k) (hlj : l < j) (he : k-i = j-l) : False := by
  have h₁ : i+j = k+l := by omega
  have hv (a b : ℕ) (ha : a%L = 0) (hb : b%L = 0) :
      (a+b)/L = a/L + b/L := by
    by_cases hL : L = 0
    · simp [hL]
    have ha' := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)
    have hb' := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hL)
    rw [Nat.div_mul_cancel (dvd_add (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)),
      Nat.add_mul,ha',hb']
  have h₂ := congrArg (fun x => x/L) h₁
  change (i+j)/L = (k+l)/L at h₂
  rw [hv i j hi hj, hv k l hk hl] at h₂
  omega

include J in
theorem orientation (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) :
    Orientation w := by
  intro g n hn he
  let d := Y.d 1 g
  let b := 10*(d+1)
  let N := 3*J.L*(n*b)
  have hre : g*w^(n*b)*g⁻¹ = (w^(n*b))⁻¹ := by
    rw [pow_mul,← conj_pow,he,inv_pow]
  obtain ⟨p,hp,hp0,hpN,hl⟩ := J.path (n*b)
  let t := w^(n*b)*g
  let q := fun i => t*p i
  have hq : Y.Geo q N := by
    refine ⟨fun i hi => ?_,?_⟩
    · dsimp only [q]; rw [Y.left]; exact hp.1 i hi
    · dsimp only [q,N]; rw [Y.left]; exact hp.2
  have hr : J.Labels q N := J.labels_translate hl t
  have hqN : q N = g := by
    dsimp only [q,t,N]
    rw [hpN]
    calc
      _ = w^(n*b)*(g*w^(n*b)*g⁻¹)*g := by group
      _ = g := by rw [hre,mul_inv_cancel,one_mul]
  have ha : Y.d (p 0) (q N) ≤ d := by rw [hp0,hqN]
  have hb : Y.d (p N) (q 0) ≤ d := by
    dsimp only [q,N,t]
    rw [hpN,hp0,mul_one]
    simpa only [mul_one] using (Y.left (w^(n*b)) 1 g).le
  let i := 3*(d+1)*J.L
  let k := (6*(d+1)+1)*J.L
  have hl₁ : d+1 ≤ (d+1)*J.L := Nat.le_mul_of_pos_right _ J.pos
  have hl₂ : 30*((d+1)*J.L) ≤ N := by
    calc
      _ = 3*J.L*b := by unfold b; ring
      _ ≤ N := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
  have h₁ : i = 3*((d+1)*J.L) := by unfold i; ring
  have h₂ : k = 6*((d+1)*J.L)+J.L := by unfold k; ring
  have h₃ : J.L ≤ (d+1)*J.L := Nat.le_mul_of_pos_left _ (by omega)
  have hi : i%J.L = 0 := Nat.mul_mod_left _ _
  have hk : k%J.L = 0 := Nat.mul_mod_left _ _
  obtain ⟨U,j,hj,hpi,hpi',hqj,hqj',h₄,h₅,hjL,hj₃⟩ := J.paired hf hs hp hq hl hr ha hb
    (by omega : d < i) (by omega) hi
  obtain ⟨V,l,hlN,hpk,hpk',hql,hql',h₆,h₇,hlL,hl₃⟩ := J.paired hf hs hp hq hl hr ha hb
    (by omega : d < k) (by omega) hk
  have hgap := hs.jump_gap hp hq (by omega : i < k) (by omega) (by omega : l < j) hj
    hpi hpi' hpk hpk' hqj hqj' hql hql'
  apply impossible_gap hi hk hjL hlL _ _ hj₃ hl₃ (by omega) (by omega) hgap
  · unfold i; rw [Nat.mul_div_cancel _ J.pos]; omega
  · unfold k; rw [Nat.mul_div_cancel _ J.pos]; omega

end K2148.Cay.JumpPattern
