import K914.JointConj

/-! # Normality of the triple product and triviality of the full joint kernels -/

set_option autoImplicit false

namespace K914
universe u
variable {G : Type u} [Group G] {ι : Type} {π P : Set ℕ}
variable {F : ι → Subgroup G} {i j k : ι} {x y z a b c d e : G}
variable {A B C U : Subgroup G}

theorem LocalPi.mono_primes (h : LocalPi P A) (hp : P ⊆ π) : LocalPi π A := by
  intro s hs hsub
  obtain ⟨hfin, hel⟩ := h s hs hsub
  exact ⟨hfin, fun y hy => (hel y hy).mono hp⟩

theorem Swap.right_sup (hab : Swap A B) (hac : Swap A C) (hbc : Swap B C) :
    Swap A (B ⊔ C) := by
  intro g hg a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := hbc.fact g hg
  obtain ⟨a', ha', c', hc', he⟩ := hac c hc a ha
  obtain ⟨a'', ha'', b', hb', hf⟩ := hab b hb a' ha'
  refine ⟨a'', ha'', b'*c', (B ⊔ C).mul_mem ((le_sup_left : B ≤ B ⊔ C) hb')
    ((le_sup_right : C ≤ B ⊔ C) hc'), ?_⟩
  rw [mul_assoc, he, ← mul_assoc, hf, mul_assoc]

theorem jointProd_comm (P : Set ℕ) (A B C : Subgroup G) :
    jointProd P A B C = jointProd P B A C := by
  unfold jointProd
  rw [jointKer_comm P C A B, sup_comm (jointKer P A B C)]

private theorem normalizer_from_conj (hc : ∀ b ∈ B,
    U ≤ U.comap (MulAut.conj b).toMonoidHom) : B ≤ Subgroup.normalizer (U : Set G) := by
  intro b hb
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  refine ⟨fun ha => hc b hb ha, ?_⟩
  intro ha
  have hm : b⁻¹ * (b*a*b⁻¹) * (b⁻¹)⁻¹ ∈ U := hc _ (B.inv_mem hb) ha
  simpa [mul_assoc] using hm

/-- Intersect the pair kernels for all other indices. -/
def fullKer (P : Set ℕ) (F : ι → Subgroup G) (i : ι) : Subgroup G :=
  Subgroup.closure {x | x ∈ F i ∧ PiElem P x ∧ ∀ j, i ≠ j → PairKer P (F i) (F j) x}

namespace Reduced
variable (h : Reduced π F) (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
include h laws

theorem joint_swap (P : Set ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Swap (jointKer P (F i) (F j) (F k)) (jointKer P (F j) (F i) (F k)) := by
  intro b hb a ha
  have hb' := ((h.mem_jointKer laws P hij.symm hjk).mp hb).1.1
  obtain ⟨hd, e, he, hprod⟩ := h.joint_conj laws hij hik hjk ha hb'
  refine ⟨_, hd, e*b, (jointKer ..).mul_mem he hb, ?_⟩
  rw [← mul_assoc, ← hprod, inv_mul_cancel_right]

theorem jointProd_factor (P : Set ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : G) (hx : x ∈ jointProd P (F i) (F j) (F k)) :
    ∃ c ∈ jointKer P (F k) (F i) (F j), ∃ a ∈ jointKer P (F i) (F j) (F k),
      ∃ b ∈ jointKer P (F j) (F i) (F k), x = c*(a*b) := by
  have hba := h.joint_swap laws P hij hik hjk
  have hca := h.joint_swap laws P hik.symm hjk.symm hij
  rw [jointKer_comm P (F i) (F k) (F j)] at hca
  have hcb := h.joint_swap laws P hjk.symm hik.symm hij.symm
  rw [jointKer_comm P (F k) (F j) (F i), jointKer_comm P (F j) (F k) (F i)] at hcb
  obtain ⟨c, hc, g, hg, rfl⟩ := (hca.right_sup hcb hba).fact x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hba.fact g hg
  exact ⟨c, hc, a, ha, b, hb, rfl⟩

theorem jointKer_le (P : Set ℕ) (hij : i ≠ j) (hik : i ≠ k) :
    jointKer P (F i) (F j) (F k) ≤ parts (F i) P (h.ab i) := by
  intro x hx
  have ht := ((h.mem_jointKer laws P hij hik).mp hx).1
  exact ⟨ht.1, ht.2.1⟩

theorem jointProd_le (P : Set ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    jointProd P (F i) (F j) (F k) ≤ ⨆ r, parts (F r) P (h.ab r) := by
  let T := fun r => parts (F r) P (h.ab r)
  exact sup_le ((h.jointKer_le laws P hik.symm hjk.symm).trans (le_iSup T k))
    (sup_le ((h.jointKer_le laws P hij hik).trans (le_iSup T i))
      ((h.jointKer_le laws P hij.symm hjk).trans (le_iSup T j)))

private theorem joint_conj_le (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hA : jointKer P (F i) (F j) (F k) ≤ U)
    (hB : jointKer P (F j) (F i) (F k) ≤ U) (hb : b ∈ F j) :
    jointKer P (F i) (F j) (F k) ≤ U.comap (MulAut.conj b).toMonoidHom := by
  intro a ha
  obtain ⟨hd, e, he, hprod⟩ := h.joint_conj laws hij hik hjk ha hb
  change b*a*b⁻¹ ∈ U
  rw [hprod]
  exact U.mul_mem (hA hd) (hB he)

private theorem joint_normalizer_one (P : Set ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F i ≤ Subgroup.normalizer (jointProd P (F i) (F j) (F k) : Set G) := by
  let U := jointProd P (F i) (F j) (F k)
  have hC : jointKer P (F k) (F i) (F j) ≤ U := le_sup_left
  have hA : jointKer P (F i) (F j) (F k) ≤ U := le_sup_left.trans le_sup_right
  have hB : jointKer P (F j) (F i) (F k) ≤ U := le_sup_right.trans le_sup_right
  apply normalizer_from_conj
  intro a ha
  refine sup_le (h.joint_conj_le laws hik.symm hjk.symm hij hC ?_ ha)
    (sup_le ?_ (h.joint_conj_le laws hij.symm hjk hik hB hA ha))
  · rw [jointKer_comm P (F i) (F k) (F j)]
    exact hA
  · intro x hx
    change a*x*a⁻¹ ∈ U
    have hx' := ((h.mem_jointKer laws P hij hik).mp hx).1.1
    rw [(h.ab i a ha x hx').eq, mul_inv_cancel_right]
    exact hA hx

theorem jointProd_normalizer (P : Set ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F i ⊔ F j ≤ Subgroup.normalizer (jointProd P (F i) (F j) (F k) : Set G) := by
  refine sup_le (h.joint_normalizer_one laws P hij hik hjk) ?_
  rw [jointProd_comm]
  exact h.joint_normalizer_one laws P hij.symm hjk hik

theorem mem_fullKer (P : Set ℕ) (i : ι) :
    x ∈ fullKer P F i ↔
      x ∈ F i ∧ PiElem P x ∧ ∀ j, i ≠ j → PairKer P (F i) (F j) x := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨(F i).one_mem, piElem_one P G, fun _ _ => pairKer_one ..⟩
    | mul x y _ _ hx hy =>
      exact ⟨(F i).mul_mem hx.1 hy.1, hx.2.1.mul hy.2.1 (h.ab i _ hx.1 _ hy.1),
        fun j hj => (laws i j hj).ker_mul (hx.2.2 j hj) (hy.2.2 j hj)⟩
    | inv x _ hx =>
      exact ⟨(F i).inv_mem hx.1, hx.2.1.inv, fun j hj => (laws i j hj).ker_inv (hx.2.2 j hj)⟩
  · exact fun hx => Subgroup.subset_closure hx

theorem fullKer_conj (hij : i ≠ j) (ha : a ∈ fullKer P F i) (hb : b ∈ F j) :
    h.act i b a ∈ fullKer P F i ∧
    ∃ d ∈ fullKer P F j, b*a*b⁻¹ = h.act i b a*d := by
  obtain ⟨_, _, hall⟩ := (h.mem_fullKer laws P i).mp ha
  obtain ⟨hd, he, hprod⟩ := h.pair_conj laws hij (hall j hij) hb
  let e := ((b⁻¹)⁻¹ * h.act j a⁻¹ b⁻¹)⁻¹
  have he' : PairKer P (F j) (F i) e := (laws j i hij.symm).ker_inv he
  have hthird : ∀ k, i ≠ k → j ≠ k →
      PairKer P (F i) (F k) (h.act i b a) ∧ PairKer P (F j) (F k) e := by
    intro k hik hjk
    have htr := (h.mem_jointKer laws P hij hik).mpr ⟨hall j hij, hall k hik⟩
    obtain ⟨hu, d, hv, hh⟩ := h.joint_conj laws hij hik hjk htr hb
    have hed : e = d := mul_left_cancel (hprod.symm.trans hh)
    rw [hed]
    exact ⟨((h.mem_jointKer laws P hij hik).mp hu).2,
      ((h.mem_jointKer laws P hij.symm hjk).mp hv).2⟩
  refine ⟨(h.mem_fullKer laws P i).mpr ⟨hd.1, hd.2.1, ?_⟩, e,
    (h.mem_fullKer laws P j).mpr ⟨he'.1, he'.2.1, ?_⟩, hprod⟩
  · intro k hik
    by_cases hkj : k = j
    · subst k
      exact hd
    · exact (hthird k hik (Ne.symm hkj)).1
  · intro k hjk
    by_cases hki : k = i
    · subst k
      exact he'
    · exact (hthird k (Ne.symm hki) hjk).2

theorem fullKer_normal (P : Set ℕ) : (iSup (fullKer P F)).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← h.full]
  refine iSup_le fun j => normalizer_from_conj ?_
  intro b hb
  refine iSup_le fun i => ?_
  intro a ha
  change b*a*b⁻¹ ∈ iSup (fullKer P F)
  by_cases hij : i = j
  · subst j
    have ha' := ((h.mem_fullKer laws P i).mp ha).1
    rw [(h.ab i _ hb _ ha').eq, mul_inv_cancel_right]
    exact le_iSup (fullKer P F) i ha
  · obtain ⟨hd, e, he, hprod⟩ := h.fullKer_conj laws hij ha hb
    rw [hprod]
    exact (iSup (fullKer P F)).mul_mem (le_iSup (fullKer P F) i hd)
      (le_iSup (fullKer P F) j he)

theorem fullKer_eq_one (P : Set ℕ)
    (hlocal : LocalPi π (⨆ i, parts (F i) P (h.ab i)))
    (hx : x ∈ F i) (hp : PiElem P x) (hker : ∀ j, i ≠ j → PairKer P (F i) (F j) x) :
    x = 1 := by
  have hle : iSup (fullKer P F) ≤ ⨆ i, parts (F i) P (h.ab i) := by
    apply iSup_mono
    intro r z hz
    obtain ⟨hz', hzp, _⟩ := (h.mem_fullKer laws P r).mp hz
    exact ⟨hz', hzp⟩
  have hn := h.fullKer_normal laws P
  have he := h.clean (iSup (fullKer P F)) (hlocal.mono hle)
  have hm : x ∈ fullKer P F i := (h.mem_fullKer laws P i).mpr ⟨hx, hp, hker⟩
  have hu : x ∈ iSup (fullKer P F) := le_iSup (fullKer P F) i hm
  exact Subgroup.mem_bot.mp (he ▸ hu)

end Reduced
end K914
