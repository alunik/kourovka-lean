import K914.AverageLocal
import K914.JointDefs

/-! We take the primary component of the displacement on the whole factor.
The displacement then satisfies a cocycle identity with the original action. -/

set_option autoImplicit false
namespace K914.Average
open scoped commutatorElement

variable {G : Type*} [Group G] {ι : Type} {π : Set ℕ} {F : ι → Subgroup G}
variable {i j k : ι} {a b c x y : G}
variable (h : Reduced π F)

noncomputable def disp (Q : Set ℕ) (k : ι) (a c : G) : G :=
  primary Q (c⁻¹ * h.act k a c)

theorem disp_mem (Q : Set ℕ) (hc : c ∈ F k) (a : G) : disp h Q k a c ∈ F k :=
  primary_mem Q (h.ratio_mem hc a)

theorem disp_one (Q : Set ℕ) (hc : c ∈ F k) : disp h Q k 1 c = 1 := by
  rw [disp, h.act_one hc, inv_mul_cancel]
  exact (piElem_one Q G).primary_eq_self

theorem disp_mul (Q : Set ℕ) (hc : c ∈ F k) (a b : G) :
    disp h Q k (a*b) c = disp h Q k b c * disp h Q k a (h.act k b c) := by
  have h₁ := h.ratio_mem hc b
  have h₂ := h.ratio_mem (h.act_mem k b c) a
  unfold disp
  rw [← primary_mul Q (h.torsion k _ h₁).1 (h.torsion k _ h₂).1 (h.ab k _ h₁ _ h₂),
    h.act_mul, mul_assoc, mul_inv_cancel_left]

theorem disp_ratio_ker (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
    (Q : Set ℕ) (hki : k ≠ i) (hkj : k ≠ j) (hc : c ∈ F k)
    (ha : a ∈ F i) (hb : b ∈ F j) (hx : x ∈ F i) (hy : y ∈ F j) (he : b*a = x*y) :
    disp h Q k a c * (disp h Q k x (h.act k y c))⁻¹ ∈ jointKer Q (F k) (F i) (F j) := by
  have h₀ := congrArg (fun g => disp h Q k g c) he
  change disp h Q k (b*a) c = disp h Q k (x*y) c at h₀
  rw [disp_mul h Q hc, disp_mul h Q hc] at h₀
  apply (h.mem_jointKer laws Q hki hkj).mpr
  refine ⟨(laws k i hki).ker_mul (h.act_disp laws Q hki hc ha)
    ((laws k i hki).ker_inv (h.act_disp laws Q hki (h.act_mem ..) hx)), ?_⟩
  have hr :
      disp h Q k a c * (disp h Q k x (h.act k y c))⁻¹ =
      disp h Q k y c * (disp h Q k b (h.act k a c))⁻¹ := by
    let u := disp h Q k b (h.act k a c)
    let v := disp h Q k x (h.act k y c)
    have hc' : Commute u v :=
      h.ab k _ (disp_mem h Q (h.act_mem ..) _) _ (disp_mem h Q (h.act_mem ..) _)
    change disp h Q k a c * u = disp h Q k y c * v at h₀
    change disp h Q k a c * v⁻¹ = disp h Q k y c * u⁻¹
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, hc'.inv_left.eq, ← mul_assoc, ← h₀]
    simp
  rw [hr]
  exact (laws k j hkj).ker_mul (h.act_disp laws Q hkj hc hy)
    ((laws k j hkj).ker_inv (h.act_disp laws Q hkj (h.act_mem ..) hb))


theorem ker_of_disp_equal (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
    (P : Set ℕ) (hki : k ≠ i) (ha : a ∈ F i) (hx : x ∈ F i)
    (hp : PiElem P (a⁻¹ * x))
    (he : ∀ c ∈ F k, disp h Pᶜ k a c = disp h Pᶜ k x c) :
    PairKer P (F i) (F k) (a⁻¹ * x) := by
  apply h.ker_of_act laws hki ((F i).mul_mem ((F i).inv_mem ha) hx) hp
  intro c hc
  apply (primary_compl_eq_one_iff P (h.torsion k _ (h.ratio_mem hc _)).1).mp
  change disp h Pᶜ k (a⁻¹*x) c = 1
  rw [(h.ab i _ ((F i).inv_mem ha) _ hx).eq, disp_mul h _ hc,
    ← he _ (h.act_mem ..), ← disp_mul h _ hc, mul_inv_cancel, disp_one h _ hc]

include h in
theorem centralizer_split (hij : i ≠ j) (hik : i ≠ k) (ha : a ∈ F i)
    (hb : b ∈ F j) (hc : c ∈ F k) (he : Commute (a*b) c) :
    Commute a c ∧ Commute b c := by
  have hx : Commute a c := by
    apply h.fixed hik ha hc
    have eq : a⁻¹ * c * a = b * c * b⁻¹ := by
      calc
        _ = a⁻¹ * (c * (a*b)) * b⁻¹ := by group
        _ = _ := by rw [← he.eq]; group
    rw [eq]
    have hb' := le_rest (F := F) hij.symm hb
    exact (rest F i).mul_mem ((rest F i).mul_mem hb' (le_rest hik.symm hc))
      ((rest F i).inv_mem hb')
  refine ⟨hx, ?_⟩
  have eq := he.eq
  rw [mul_assoc, ← mul_assoc c, hx.eq.symm, mul_assoc] at eq
  exact mul_left_cancel eq

omit h in
theorem stabilizer_cancel {z : G} (hz : Commute a z) (he : Commute a (c*z)) :
    Commute a c := by
  have h₀ := he.eq
  rw [← mul_assoc, mul_assoc c, ← hz.eq, ← mul_assoc] at h₀
  exact mul_right_cancel h₀

end K914.Average
