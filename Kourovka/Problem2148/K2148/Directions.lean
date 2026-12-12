import K2148.Reversal
import K2148.Jumps
import K2148.Filled
import K2148.FreeCay
import K2148.CommAxis
import K2148.AxisCosets

namespace K2148
open Classical
noncomputable section
variable {G : Type} [Group G] {a : G} {X : Cay G} {H : Subgroup G} {R D : ℕ}

theorem Orientation.infinite (ho : Orientation a) : ∀ i : ℤ, a^i = 1 → i = 0 := by
  have h (n : ℕ) (hn : 0 < n) : a^n ≠ 1 := by
    intro he
    exact ho 1 n hn (by simp [he])
  intro i hi
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hi
    by_cases hn : n = 0
    · simp [hn]
    exact (h n (Nat.pos_of_ne_zero hn) hi).elim
  | negSucc n =>
    rw [zpow_negSucc,inv_eq_one] at hi
    exact (h (n+1) (Nat.succ_pos _) hi).elim

theorem Orientation.pull {r : G} (ho : Orientation (r*a*r⁻¹)) : Orientation a := by
  intro g n hn h
  apply ho (r*g*r⁻¹) n hn
  rw [conj_pow]
  calc
    _ = r*(g*a^n*g⁻¹)*r⁻¹ := by group
    _ = _ := by rw [h]; group

theorem infinite_inj (hi : ∀ i : ℤ, a^i = 1 → i = 0) :
    Function.Injective (fun i : ℤ => a^i) := by
  intro i j he
  exact sub_eq_zero.mp (hi (i-j) (by rw [zpow_sub, show a^i = a^j from he, mul_inv_cancel]))

theorem Cay.pair_direction (hp : X.Proper) (ht : X.Thin D)
    (f : Ground →* G) (hinj : Function.Injective f)
    (hc : X.Convex (CommAxis (f (FreeGroup.of true))) R)
    (hm : ∀ g : G, g ∉ CommAxis (f (FreeGroup.of true)) →
      Set.Finite {h : G | h ∈ CommAxis (f (FreeGroup.of true)) ∧
        g⁻¹*h*g ∈ CommAxis (f (FreeGroup.of true))}) :
    ∃ w, Orientation (f w) := by
  let a := f (FreeGroup.of true)
  let b := f (FreeGroup.of false)
  have ha : a ∈ CommAxis a := mem_CommAxis_of_commute (Commute.refl a)
  have hb : b ∉ CommAxis a := by
    intro hh
    obtain ⟨i,j,hi,_,h⟩ := mem_CommAxis.mp hh
    exact free_independent (j := j) hi (hinj (by simpa only [map_mul,map_inv,map_zpow] using h))
  have hi : Function.Injective (fun n : ℕ => a^n) := by
    intro n m he
    have h : (FreeGroup.of true)^n = (FreeGroup.of true)^m :=
      hinj (by rw [map_pow,map_pow]; exact he)
    have e : (n:ℤ) = (m:ℤ) := infinite_inj (letter_infinite true)
      (by simpa only [zpow_natCast] using h)
    exact_mod_cast e
  obtain ⟨Y,hs⟩ := X.shortcuts (CommAxis a)
  obtain ⟨K,hk⟩ := Cay.isolation hp ht hc hs hm
  have hf := hk.forced hs
  obtain ⟨r,i,j,k,⟨J⟩⟩ := Cay.jump_word hp hs hf ha hi hb
  let x : Ground := FreeGroup.of true
  let y : Ground := FreeGroup.of false
  refine ⟨x^i*y*x^j*y*x^k*y,?_⟩
  simp only [map_mul,map_zpow]
  exact (J.orientation hf hs).pull

theorem Cay.deep_of_direction {P : Subgroup Ground} [P.Normal] {x : Ground}
    {X : Cay (Ground ⧸ P)} {H : Subgroup (Ground ⧸ P)}
    (hp : X.Proper) (ht : X.Thin D) (hc : X.Convex H R)
    (hm : ∀ g, g ∉ H → Set.Finite {z | z ∈ H ∧ g⁻¹*z*g ∈ H})
    (hi : ∀ j : ℤ, (QuotientGroup.mk' P x)^j = 1 → j = 0)
    (hd : Direction H (QuotientGroup.mk' P x))
    (hf : (Subgroup.zpowers (⟨QuotientGroup.mk' P x, hd.1⟩ : H)).FiniteIndex) :
    Deep Good P x := by
  let h := QuotientGroup.mk' P x
  obtain ⟨Y,hs⟩ := X.shortcuts H
  obtain ⟨D',ht'⟩ := hs.thin ht hc
  obtain ⟨K,hk⟩ := Cay.isolation hp ht hc hs hm
  have hforce := hk.forced hs
  obtain ⟨t,ht₀⟩ := coordinate_exists hd.1 (infinite_inj hi) (fun g hg => (hd.2 g hg).1)
  obtain ⟨B,hB,M,hmarks,hmk⟩ := hforce.build hs hp hd.1 ht₀
  obtain ⟨r,hr⟩ := exists_nat_gt (6*B)
  refine ⟨H,B,hB,M,hd,hmarks,r,?_⟩
  intro n hn
  have hlarge : 6*B < (n:ℝ) := hr.trans_le (by exact_mod_cast hn)
  have hpos : 0 < n := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨p,sur,hk,hker⟩ := project_adjoin P (x^n)
  rw [map_pow] at hk hker
  exact ⟨inferInstance,hforce.filled hs hp ht' M hB hmk hmarks hd hlarge p sur hk hker
    (finite_image p hd.1 hf hpos hk)⟩

end
end K2148
