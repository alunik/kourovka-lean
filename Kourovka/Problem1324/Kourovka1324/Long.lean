import Kourovka1324.Base

/-!
Long prefixes and the growth function.  If some length is frequently bounded,
minimise this bound over all cutoffs. The resulting constant-length prefixes
can be removed one at a time, producing infinitely many convergent ultrafilters.
-/

open Filter Topology Set
noncomputable section
namespace K1324
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
  [LinearOrder I] [OrderBot I] {B : Subgroup G}

private theorem long_countable (R : Ranks G I B)
    (s : ℕ → I) (hs : ∀ i : I, ∃ n, i ≤ s n) : Growth R := by
  classical
  let F (x : G) := Nat.find (hs (R.r x))
  refine ⟨F, fun a i => ?_⟩
  let t := max a ((Finset.range (i + 1)).sup s)
  have hat : a ≤ t := le_max_left _ _
  filter_upwards [R.small t] with v hv
  intro hB
  have htv : t < R.r v := lt_of_not_ge fun h => hB (hv h)
  refine ⟨hat.trans_lt htv, fun h hh => ?_⟩
  by_contra! hle
  have hr : R.r (v * h) ≤ s (F (v * h)) := Nat.find_spec (hs (R.r (v * h)))
  have hb : s (F (v * h)) ≤ (Finset.range (i + 1)).sup s :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  apply hB ∘ hv
  calc
    R.r v = R.r (v * h * h⁻¹) := by rw [mul_inv_cancel_right]
    _ ≤ max (R.r (v * h)) (R.r h⁻¹) := R.mul _ _
    _ ≤ t := max_le (hr.trans (hb.trans (le_max_right _ _))) (by rw [R.inv]; exact hh.trans hat)

omit [TopologicalSpace G] [OrderBot I] in
private theorem long_fiber (hB : (B : Set G).Countable)
    (hn : ¬ ∃ s : ℕ → I, ∀ i : I, ∃ n, i ≤ s n)
    (P : I → G → Prop) (h : ∀ i, ∃ b ∈ B, P i b) :
    ∃ b ∈ B, ∀ a : I, ∃ i, a ≤ i ∧ P i b := by
  classical
  obtain ⟨u, hu⟩ := Set.Countable.exists_surjective
    (show (B : Set G).Nonempty from ⟨1, B.one_mem⟩) hB
  by_contra! hn'
  choose s hs using fun n : ℕ => hn' (u n) (u n).property
  apply hn
  refine ⟨s, fun i => ?_⟩
  obtain ⟨b, hb, hP⟩ := h i
  obtain ⟨n, hnb⟩ := hu ⟨b, hb⟩
  refine ⟨n, ?_⟩
  by_contra! hlt
  apply hs n i hlt.le
  rw [hnb]
  exact hP

private theorem long_plateau (R : Ranks G I B) (W : Words R)
    (h : ∃ i : ℕ, ∃ a : I, ∃ᶠ x in 𝓝 (1 : G), x ∉ B ∧ W.n a x ≤ i) :
    ∃ d : ℕ, ∃ a : I, 0 < d ∧ ∀ β, a ≤ β →
      ∃ᶠ x in 𝓝 (1 : G), W.n a x = d ∧ W.n β x = d := by
  classical
  let d := Nat.find h
  obtain ⟨a, ha⟩ := Nat.find_spec h
  have hda : ∃ᶠ x in 𝓝 (1 : G), x ∉ B ∧ W.n a x ≤ d := ha
  have hd : 0 < d := by
    obtain ⟨x, ⟨hx, hl⟩, hs⟩ := (hda.and_eventually (R.small a)).exists
    by_contra! h0
    exact hx (hs ((W.zero a x).mp (Nat.eq_zero_of_le_zero (hl.trans h0))))
  refine ⟨d, a, hd, fun β hβ => ?_⟩
  have hmin : ¬ ∃ᶠ x in 𝓝 (1 : G), x ∉ B ∧ W.n β x ≤ d - 1 :=
    fun hh => Nat.find_min h (show d - 1 < d by omega) ⟨β, hh⟩
  apply frequently_iff.mpr
  intro V hV
  obtain ⟨x, ⟨hx, hl⟩, hminx, hxV⟩ :=
    (hda.and_eventually ((not_frequently.mp hmin).and (eventually_mem_set.mpr hV))).exists
  have hg : ¬ W.n β x ≤ d - 1 := fun hle => hminx ⟨hx, hle⟩
  have hm := W.mono hβ x
  exact ⟨x, hxV, by omega, by omega⟩

private theorem long_impossible (hf : Few G) (L : G → ℕ)
    (h : ∀ n, ∃ᶠ x in 𝓝 (1 : G), L x = n) : False := by
  classical
  have hp (n : ℕ) : ∃ p : Ultrafilter G, (p : Filter G) ≤ 𝓝 (1 : G) ∧
      {x | L x = n} ∈ p := by
    have := frequently_iff_neBot.mp (h n)
    obtain ⟨p, hle⟩ := Ultrafilter.exists_le (𝓝 (1 : G) ⊓ 𝓟 {x | L x = n})
    exact ⟨p, hle.trans inf_le_left, Ultrafilter.mem_coe.mp
      ((hle.trans inf_le_right) (mem_principal.mpr Subset.rfl))⟩
  choose p hle hmem using hp
  have hinj : Function.Injective p := by
    intro m n heq
    have hm : {x | L x = m} ∈ p n := heq ▸ hmem m
    obtain ⟨x, hx, hy⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem (Ultrafilter.mem_coe.mpr hm) (Ultrafilter.mem_coe.mpr (hmem n)))
    exact (show L x = m from hx).symm.trans hy
  exact (Set.infinite_range_of_injective hinj)
    (hf.subset (Set.range_subset_iff.mpr hle))

variable [IsTopologicalGroup G]

private theorem long_repr (R : Ranks G I B) (W : Words R)
    (a : I) (d : ℕ) : ∃ c : G → G, ∀ᶠ y in 𝓝 (1 : G),
      W.n a y = d → (c (W.cut d y))⁻¹ * y ∈ B := by
  classical
  obtain ⟨U, hU, hUU⟩ := exists_nhds_one_split
    (show {v | R.r v ≤ a → v ∈ B} ∈ 𝓝 (1 : G) from R.small a)
  let V := U ∩ {v | v⁻¹ ∈ U}
  have hV : V ∈ 𝓝 (1 : G) := inter_mem hU
    (continuousAt_inv.preimage_mem_nhds (by simpa using hU))
  let P (w z : G) := z ∈ V ∧ W.n a z = d ∧ W.cut d z = w
  have hchoose (w : G) : ∃ z, (∃ y, P w y) → P w z := by
    by_cases h : ∃ y, P w y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    exact ⟨1, fun hh => (h hh).elim⟩
  choose c hc using hchoose
  refine ⟨c, ?_⟩
  filter_upwards [hV] with y hy
  intro hya
  obtain ⟨hz, hza, heq⟩ := hc (W.cut d y) ⟨y, hy, hya, rfl⟩
  apply hUU _ hz.2 _ hy.1
  have ht := W.tail_mem a y
  have ht' := W.tail_mem a (c (W.cut d y))
  rw [hya] at ht
  rw [hza, heq] at ht'
  let z := c (W.cut d y)
  let w := W.cut d y
  calc
    R.r (z⁻¹ * y) = R.r ((w⁻¹ * z)⁻¹ * (w⁻¹ * y)) := by group
    _ ≤ max (R.r ((w⁻¹ * z)⁻¹)) (R.r (w⁻¹ * y)) := R.mul _ _
    _ ≤ a := max_le (by rw [R.inv]; exact ht') ht

variable [WellFoundedLT I]

private def longSteps (R : Ranks G I B) (D : G → G) : G → ℕ :=
  (InvImage.wf R.r (wellFounded_lt (α := I))).fix (C := fun _ => ℕ)
    (fun x rec => if h : R.r (D x) < R.r x then rec (D x) h + 1 else 0)

omit [IsTopologicalGroup G] in
private theorem longSteps_eq (R : Ranks G I B) (D : G → G) (x : G) :
    longSteps R D x = if R.r (D x) < R.r x then longSteps R D (D x) + 1 else 0 := by
  unfold longSteps
  rw [WellFounded.fix_eq]
  split <;> simp_all

omit [IsTopologicalGroup G] in
private theorem long_step_base (R : Ranks G I B) (D : G → G)
    {x : G} (hx : x ∈ B) : longSteps R D x = 0 := by
  rw [longSteps_eq, ite_eq_right]
  rw [(R.base x).mpr hx]
  exact not_lt_of_ge bot_le

/- Removing the first block leaves a right-hand error in the base subgroup.
The lower word was chosen to commute with this specific error. -/
omit [IsTopologicalGroup G] in
private theorem long_add (R : Ranks G I B) (W : Words R)
    {d : ℕ} (hd : 0 < d) (c : G → G)
    (D : G → G) (hD : ∀ z, D z = (c (W.cut d z))⁻¹ * z)
    {x y e b : G} {β : I} (hy : W.n β y = d) (hx : R.r x ≤ β)
    (he : e ∈ B) (hye : D y = e) (hex : e * x = x * e) (hb : b ∈ B) :
    longSteps R D (y * x * b) = longSteps R D (x * (e * b)) + 1 := by
  have hlow {z : G} (hz : z ∈ B) : R.r (x * z) ≤ β :=
    (R.mul _ _).trans (max_le hx (by rw [(R.base z).mpr hz]; exact bot_le))
  obtain ⟨hn, hcut⟩ := W.keep β y (x * b) (hlow hb)
  rw [hy] at hn hcut
  have hhigh : β < R.r (y * (x * b)) := by
    apply lt_of_not_ge
    intro h
    exact hd.ne' (hn.symm.trans ((W.zero β _).mpr h))
  have hrem : D (y * (x * b)) = x * (e * b) := by
    rw [hD, hcut, ← mul_assoc, ← hD y, hye, ← mul_assoc, hex, mul_assoc]
  have hlt : R.r (D (y * (x * b))) < R.r (y * (x * b)) := by
    rw [hrem]
    exact (hlow (B.mul_mem he hb)).trans_lt hhigh
  rw [mul_assoc, longSteps_eq, ite_eq_left hlt, hrem]

private theorem long_unbounded (R : Ranks G I B) (W : Words R)
    (hB : (B : Set G).Countable) (hc : Central G) (hf : Few G)
    (hn : ¬ ∃ s : ℕ → I, ∀ i : I, ∃ n, i ≤ s n)
    (a : I) (i : ℕ) : ∀ᶠ v in 𝓝 (1 : G), v ∉ B → i < W.n a v := by
  classical
  by_contra hfail
  have hbnd : ∃ᶠ v in 𝓝 (1 : G), v ∉ B ∧ W.n a v ≤ i := by
    simpa only [not_imp, not_lt] using not_eventually.mp hfail
  obtain ⟨d, a, hd, hda⟩ := long_plateau R W ⟨i, a, hbnd⟩
  obtain ⟨c, hc'⟩ := long_repr R W a d
  let D (x : G) := (c (W.cut d x))⁻¹ * x
  have hL (j : ℕ) (V : Set G) (hV : V ∈ 𝓝 (1 : G)) :
      ∃ x ∈ V, ∀ b ∈ B, longSteps R D (x * b) = j := by
    induction j generalizing V with
    | zero =>
        refine ⟨1, mem_of_mem_nhds hV, fun b hb => ?_⟩
        rw [one_mul]
        exact long_step_base R D hb
    | succ j ih =>
        obtain ⟨T, hT, hTT⟩ := exists_nhds_one_split hV
        let P (β : I) (e : G) := ∃ y ∈ T, W.n (max a β) y = d ∧ D y = e
        have hP (β : I) : ∃ e ∈ B, P β e := by
          obtain ⟨y, ⟨hya, hyβ⟩, hyc, hyT⟩ :=
            ((hda (max a β) (le_max_left _ _)).and_eventually
              (hc'.and (eventually_mem_set.mpr hT))).exists
          exact ⟨D y, hyc hya, y, hyT, hyβ, rfl⟩
        obtain ⟨e, he, heP⟩ := long_fiber hB hn P hP
        obtain ⟨x, ⟨hx, hex⟩, hxb⟩ := ih (T ∩ {z | e * z = z * e}) (inter_mem hT (hc e))
        obtain ⟨β, hβ, y, hy, hyn, hye⟩ := heP (R.r x)
        refine ⟨y * x, hTT y hy x hx, fun b hb => ?_⟩
        rw [long_add R W hd c D (fun _ => rfl) hyn
          (hβ.trans (le_max_right _ _)) he hye hex hb, hxb _ (B.mul_mem he hb)]
  apply long_impossible hf (longSteps R D)
  intro j
  apply frequently_iff.mpr
  intro V hV
  obtain ⟨x, hx, hh⟩ := hL j V hV
  exact ⟨x, hx, by simpa using hh 1 B.one_mem⟩

/-- A growth function controls all bounded-rank right factors at once. -/
theorem growth [T2Space G] (R : Ranks G I B) (W : Words R)
    (hB : (B : Set G).Countable) (hc : Central G) (hf : Few G) : Growth R := by
  classical
  by_cases h : ∃ s : ℕ → I, ∀ i : I, ∃ n, i ≤ s n
  · obtain ⟨s, hs⟩ := h
    exact long_countable R s hs
  refine ⟨W.n ⊥, fun a i => ?_⟩
  filter_upwards [R.small a, long_unbounded R W hB hc hf h a i] with v hs hv
  intro hb
  refine ⟨lt_of_not_ge (fun hle => hb (hs hle)), fun y hy => ?_⟩
  have heq := (W.keep a v y hy).1
  exact (hv hb).trans_le (heq.symm.le.trans (W.mono bot_le _))

end K1324
