import Basic

set_option autoImplicit false
noncomputable section
open Cardinal
open scoped Cardinal Classical

namespace Conrad

variable {I : Type}

/-- A single positive integer clears the denominators on the finite support. -/
private theorem selClear (x : V I) : ∃ m : ℕ, 0 < m ∧ Integral (m • x) := by
  classical
  refine ⟨∏ i ∈ x.support, (x i).den,
    Finset.prod_pos (fun i _ => (x i).den_pos), ?_⟩
  intro i
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  by_cases hi : x i = 0
  · exact ⟨0, by simp [hi]⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun k => (x k).den)
    (Finsupp.mem_support_iff.mpr hi)
  refine ⟨(r : ℤ) * (x i).num, ?_⟩
  rw [hr, mul_comm (x i).den r]
  push_cast
  rw [mul_assoc, Rat.den_mul_eq_num]

private theorem selSurjection {A B : Type} [Nonempty A] (h : #A ≤ #B) :
    ∃ f : B → A, Function.Surjective f := by
  obtain ⟨e⟩ := (Cardinal.le_def A B).mp h
  exact ⟨_, Function.invFun_surjective e.injective⟩

private abbrev SelCode := Finset J × Finset J × J

private theorem selCodes : ∃ f : J → SelCode, Function.Surjective f := by
  apply selSurjection
  unfold SelCode
  simp only [mk_prod, lift_id, mk_finset_of_infinite J, mul_eq_self (aleph0_le_mk J), le_refl]

private theorem selSeparate (lab : I ↪ Set J) (s : Finset I) (b : I) :
    ∃ E P : Finset J, ∀ i ∈ s, (E.filter (· ∈ lab i) = P ↔ i = b) := by
  classical
  have ht : ∀ i : I, ∃ z : J, i ≠ b → ¬(z ∈ lab i ↔ z ∈ lab b) := by
    intro i
    by_cases h : i = b
    · exact ⟨default, fun ne => (ne h).elim⟩
    have : ¬ ∀ z : J, z ∈ lab i ↔ z ∈ lab b := fun he =>
      h (lab.injective (Set.ext he))
    obtain ⟨z, hz⟩ := not_forall.mp this
    exact ⟨z, fun _ => hz⟩
  choose z hz using ht
  let E := s.image z
  refine ⟨E, E.filter (· ∈ lab b), fun i hi => ⟨fun he => ?_, fun h => by rw [h]⟩⟩
  by_contra hb
  apply hz i hb
  have hmem : z i ∈ E := Finset.mem_image_of_mem z hi
  simpa only [Finset.mem_filter, hmem, true_and] using Finset.ext_iff.mp he (z i)

private theorem selIntegral (f : I → V I) (hf : ∀ i, Integral (f i))
    (x : V I) (hx : Integral x) : Integral (Finsupp.linearCombination ℚ f x) := by
  classical
  intro i
  choose z hz using fun k => hf k i
  choose m hm using hx
  refine ⟨∑ k ∈ x.support, m k * z k, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, hz, hm,
    Int.cast_sum, Int.cast_mul]

variable [LinearOrder I]

private abbrev SelTarget (b : I) := {v : V I // Integral v ∧ ∀ k : I, v k ≠ 0 → k ≤ b}

private theorem selTargets (b : I) (hb : #(Set.Iic b) ≤ #J) :
    ∃ q : J → SelTarget b, Function.Surjective q := by
  have : Nonempty (SelTarget b) := ⟨⟨0, fun _ => ⟨0, by simp⟩, by simp⟩⟩
  apply selSurjection
  let restrict : SelTarget b → V (Set.Iic b) :=
    fun v => Finsupp.subtypeDomain (fun k => k ≤ b) v.val
  have hinj : Function.Injective restrict := by
    intro v w h
    apply Subtype.ext
    ext k
    by_cases hk : k ≤ b
    · exact DFunLike.congr_fun h ⟨k, hk⟩
    · exact (not_ne_iff.mp (mt (v.property.2 k) hk)).trans
        (not_ne_iff.mp (mt (w.property.2 k) hk)).symm
  refine (mk_le_of_injective hinj).trans ?_
  have : Nonempty (Set.Iic b) := ⟨⟨b, le_rfl⟩⟩
  rw [mk_finsupp_of_infinite']
  exact max_le hb (mk_le_aleph0.trans (aleph0_le_mk J))

private def selColumn (lab : I ↪ Set J) (q : ∀ b : I, J → SelTarget b)
    (c : SelCode) (i : I) : V I :=
  if c.1.filter (· ∈ lab i) = c.2.1 then (q i c.2.2).val else 0

private theorem selHit (lab : I ↪ Set J) (q : ∀ b : I, J → SelTarget b)
    (hq : ∀ b, Function.Surjective (q b))
    (code : J → SelCode) (hc : Function.Surjective code)
    (x y : V I) (b : I) (hb : b ∈ x.support)
    (hmax : ∀ k ∈ y.support, k ≤ b) :
    Hits (fun j => Finsupp.linearCombination ℚ (selColumn lab q (code j))) x y := by
  obtain ⟨m, hm, hu⟩ := selClear ((x b)⁻¹ • y)
  let u : V I := m • ((x b)⁻¹ • y)
  have hbound : ∀ k, u k ≠ 0 → k ≤ b := by
    intro k hk
    apply hmax
    apply Finsupp.mem_support_iff.mpr
    intro he
    exact hk (by simp [u, he])
  obtain ⟨a, ha⟩ := hq b ⟨u, hu, hbound⟩
  obtain ⟨E, P, hE⟩ := selSeparate lab x.support b
  obtain ⟨j, hj⟩ := hc (E, P, a)
  refine ⟨j, m, hm, ?_⟩
  change Finsupp.linearCombination ℚ (selColumn lab q (code j)) x = m • y
  rw [hj, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_eq_single_of_mem b hb]
  · simp only [selColumn, ite_eq_left ((hE b hb).mpr rfl), ha]
    unfold u
    rw [smul_comm (x b) m, smul_inv_smul₀ (Finsupp.mem_support_iff.mp hb)]
  · intro k hk hne
    simp only [selColumn, ite_eq_right (mt (hE k hk).mp hne), smul_zero]

private theorem selOperators (lab : I ↪ Set J)
    (hsmall : ∀ b : I, #(Set.Iic b) ≤ #J) :
    ∃ T : J → V I →ₗ[ℚ] V I, (∀ j x, Integral x → Integral (T j x)) ∧
      ∀ x y : V I, x ≠ 0 → y ≠ 0 → Hits T x y ∨ Hits T y x := by
  choose q hq using fun b => selTargets b (hsmall b)
  obtain ⟨code, hc⟩ := selCodes
  refine ⟨fun j => Finsupp.linearCombination ℚ (selColumn lab q (code j)), ?_, ?_⟩
  · intro j x hx
    apply selIntegral _ _ x hx
    intro i
    unfold selColumn
    split
    · exact (q i (code j).2.2).property.1
    · exact fun _ => ⟨0, by simp⟩
  · intro x y hx hy
    have hx' := Finsupp.support_nonempty_iff.mpr hx
    have hy' := Finsupp.support_nonempty_iff.mpr hy
    rcases le_total (y.support.max' hy') (x.support.max' hx') with h | h
    · exact Or.inl (selHit lab q hq code hc x y _ (x.support.max'_mem hx')
        (fun k hk => (Finset.le_max' _ k hk).trans h))
    · exact Or.inr (selHit lab q hq code hc y x _ (y.support.max'_mem hy')
        (fun k hk => (Finset.le_max' _ k hk).trans h))

/-- On a basis of successor cardinality, continuum many integral linear maps
send one member of any pair of nonzero vectors to a positive multiple of the other. -/
theorem selectors : ∃ (I : Type) (T : J → V I →ₗ[ℚ] V I),
    (¬ ∃ f : I → Set (ℤ × ℕ), Function.Injective f) ∧
    (∀ j x, Integral x → Integral (T j x)) ∧
    ∀ x y : V I, x ≠ 0 → y ≠ 0 → Hits T x y ∨ Hits T y x := by
  let A := (Order.succ (#J)).ord.ToType
  have hA : #A = Order.succ (#J) := mk_ord_toType _
  have hJ : #J = 𝔠 := by simp [J]
  have hinf : ℵ₀ ≤ #J := hJ.symm ▸ aleph0_le_continuum
  have hlarge : #J < #A := hA.symm ▸ Order.lt_succ _
  have hlabel : #A ≤ #(Set J) := by
    rw [hA, mk_set]
    exact Order.succ_le_of_lt (cantor _)
  obtain ⟨lab⟩ := (Cardinal.le_def A (Set J)).mp hlabel
  have hsmall : ∀ b : A, #(Set.Iic b) ≤ #J := by
    intro b
    have h0 : (#A).ord = Ordinal.type (fun a b : A => a < b) := by
      rw [hA]
      exact (Ordinal.type_toType _).symm
    have h1 := mk_Iic_lt b h0 (hinf.trans hlarge.le)
    rw [hA] at h1
    exact Order.le_of_lt_succ h1
  obtain ⟨T, hT⟩ := selOperators lab hsmall
  refine ⟨A, T, ?_, hT⟩
  rintro ⟨f, hf⟩
  have hs : #(Set (ℤ × ℕ)) = #J := by
    rw [hJ]
    simp
  exact hlarge.not_ge ((mk_le_of_injective hf).trans_eq hs)

end Conrad
