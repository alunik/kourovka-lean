import Kourovka1751.PrefixImages

/-! A countably complete image on the last escaping prefix would supply
a countably complete ultrafilter converging to 1 off the base group.
The difference of two representatives is needed because a representative
may differ from its original point by a varying member of the base group.
-/

noncomputable section
open Filter Topology Set
namespace K1751.Pfx
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
  [LinearOrder I] [OrderBot I] {B : Subgroup G}
  {R : Ranks G I B}

/-- Countable completeness in its partition formulation. -/
def DecidesNat {α : Type u} (p : Ultrafilter α) : Prop :=
  ∀ f : α → ℕ, ∃ n, ∀ᶠ x in (p : Filter α), f x = n

omit [Group G] [TopologicalSpace G] in
theorem DecidesNat.map {p : Ultrafilter G} (h : DecidesNat p) (f : G → G) :
    DecidesNat (p.map f) := by
  intro g
  exact h (g ∘ f)

omit [Group G] [TopologicalSpace G] in
theorem DecidesNat.countable {p : Ultrafilter G} (h : DecidesNat p)
    {s : Set G} (hs : s.Countable) (P : G → G → Prop)
    (hh : ∀ᶠ x in (p : Filter G), ∃ b ∈ s, P x b) :
    ∃ b ∈ s, ∀ᶠ x in (p : Filter G), P x b := by
  classical
  obtain ⟨_, b, hb, _⟩ := hh.exists
  obtain ⟨u, hu⟩ := Set.Countable.exists_surjective
    (show s.Nonempty from ⟨b, hb⟩) hs
  have pick (x : G) : ∃ n, (∃ y ∈ s, P x y) → P x (u n) := by
    by_cases e : ∃ y ∈ s, P x y
    · obtain ⟨y, hy, hp⟩ := e
      obtain ⟨n, hn⟩ := hu ⟨y, hy⟩
      exact ⟨n, fun _ => by rw [hn]; exact hp⟩
    exact ⟨0, fun he => (e he).elim⟩
  choose f hf using pick
  obtain ⟨n, hn⟩ := h f
  refine ⟨u n, (u n).property, ?_⟩
  filter_upwards [hh, hn] with x hx hnx
  rw [← hnx]
  exact hf x hx

/-- If the escaping lengths are bounded, take the first failed length. -/
theorem terminal (W : Words R) (p : Ultrafilter G)
    (hp : (p : Filter G) ≤ 𝓝 (1 : G))
    (hoff : ∀ᶠ x in (p : Filter G), x ∉ B)
    (h : ¬ ∀ d, Esc W d p) :
    ∃ d : ℕ, 0 < d ∧ Esc W d p ∧ ∃ a : I, ∀ᶠ x in (p : Filter G), W.n a x = d := by
  classical
  have h₁ : Esc W 1 p := by
    refine ⟨hp, fun a => ?_⟩
    filter_upwards [hoff, (R.small a).filter_mono hp] with x hx hsmall
    have hne : W.n a x ≠ 0 := fun h0 => hx (hsmall ((W.zero _ _).mp h0))
    omega
  have hex : ∃ d : ℕ, ¬ Esc W (d+1) p := by
    by_contra! h'
    apply h
    rintro (_ | d)
    · exact ⟨hp, fun _ => Filter.Eventually.of_forall fun _ => Nat.zero_le _⟩
    exact h' d
  let d := Nat.find hex
  have hfail : ¬ Esc W (d+1) p := Nat.find_spec hex
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => hfail (by rw [h0]; exact h₁)
  have he : Esc W d p := by
    by_contra hn
    apply Nat.find_min hex (show d-1 < d by omega)
    rwa [Nat.sub_add_cancel hd]
  have hb : ∃ a, ¬ ∀ᶠ y in (p : Filter G), d + 1 ≤ W.n a y :=
    not_forall.mp fun hlarge => hfail ⟨hp, hlarge⟩
  obtain ⟨a, ha⟩ := hb
  have hu : ∀ᶠ y in (p : Filter G), ¬ d + 1 ≤ W.n a y :=
    Ultrafilter.eventually_not.mpr ha
  refine ⟨d, hd, he, a, ?_⟩
  filter_upwards [hu, he.2 a] with x hx hy
  omega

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

omit [Group G] [IsTopologicalGroup G] in
private theorem incompatible {k : ℕ} (hb : Bound G k) (L : G → ℕ)
    (h : ∀ U : Set G, IsOpen U → ∀ x ∈ U, ∃ z ∈ U, L z = L x + 1) : False := by
  let c (x : G) : Fin (k+1) := ⟨L x % (k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  obtain ⟨U, ho, ⟨x, hx⟩, hU⟩ := hb c
  have get (n : ℕ) : ∃ y ∈ U, L y = L x + n := by
    induction n with
    | zero => exact ⟨x, hx, rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      obtain ⟨z, hz, hstep⟩ := h U ho y hy
      exact ⟨z, hz, by rw [hstep, he, Nat.add_assoc]⟩
  have hit (i : Fin (k+1)) : ∃ y ∈ U, c y = i := by
    obtain ⟨y, hy, he⟩ := get (k * L x + i.val)
    refine ⟨y, hy, Fin.ext ?_⟩
    change L y % (k+1) = i.val
    have hv : L y = (k+1) * L x + i.val := by rw [he, Nat.succ_mul]; omega
    rw [hv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  choose y hy he using hit
  apply hU y hy
  intro i j heq
  exact (he i).symm.trans (heq.trans (he j))

theorem no_complete {k : ℕ} (hb : Bound G k) (hc : (B : Set G).Countable)
    (W : Words R) {p : Ultrafilter G} (hp : (p : Filter G) ≤ 𝓝 (1 : G))
    (hoff : ∀ᶠ x in (p : Filter G), x ∉ B) (hcc : DecidesNat p) : False := by
  obtain ⟨n, hn⟩ := hcc (W.n ⊥)
  have hfin : ¬ ∀ d, Esc W d p := by
    intro he
    obtain ⟨x, hx, hx'⟩ := (hn.and ((he (n+1)).2 ⊥)).exists
    omega
  obtain ⟨d, hd, he, a, ha⟩ := terminal W p hp hoff hfin
  obtain ⟨c, hc'⟩ := long_repr R W a d
  have hrepr : ∀ᶠ y in (p : Filter G), ∃ b ∈ (B : Set G), c (W.cut d y) * b = y := by
    filter_upwards [ha, hc'.filter_mono hp] with y hy hy'
    exact ⟨_, hy' hy, mul_inv_cancel_left _ _⟩
  obtain ⟨b, _, hb'⟩ := hcc.countable hc (fun y b => c (W.cut d y) * b = y) hrepr
  let D (x : G) := (c (W.cut d x) * b)⁻¹ * x
  apply incompatible hb (longSteps R D)
  intro U ho x hx
  have hu : {y : G | y * x ∈ U} ∈ 𝓝 (1 : G) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using ho.mem_nhds hx)
  let β := max a (R.r x)
  obtain ⟨y, hya, hyb, hys, hyU⟩ :=
    (ha.and ((he.2 β).and (hb'.and (eventually_mem_set.mpr (hp hu))))).exists
  have hlen : W.n β y = d := le_antisymm
    ((W.mono (le_max_left a (R.r x)) y).trans hya.le) hyb
  obtain ⟨hn', hcut⟩ := W.keep β y x (le_max_right _ _)
  rw [hlen] at hn' hcut
  have hhigh : β < R.r (y * x) := by
    exact lt_of_not_ge fun hle => hd.ne' (hn'.symm.trans ((W.zero β _).mpr hle))
  have hD : D (y*x) = x := by
    dsimp [D]
    rw [hcut, hys, inv_mul_cancel_left]
  have hlt : R.r (D (y*x)) < R.r (y*x) := by
    rw [hD]
    exact (le_max_right _ _).trans_lt hhigh
  exact ⟨y*x, hyU, by rw [longSteps_eq, ite_eq_left hlt, hD]⟩

/-- A countably complete image of a last escaping prefix yields a complete
difference ultrafilter to which the preceding obstruction applies. -/
theorem terminal_incomplete {k : ℕ} (hb : Bound G k) (hc : (B : Set G).Countable)
    (W : Words R) {p : Ultrafilter G} {d : ℕ} (hd : 0 < d) (he : Esc W d p)
    (a : I) (ha : ∀ᶠ x in (p : Filter G), W.n a x = d) :
    ¬ DecidesNat (p.map (W.cut d)) := by
  intro hcc
  obtain ⟨c, hrepr⟩ := long_repr R W a d
  let r := (p.map (W.cut d)).map c
  have hr : DecidesNat r := hcc.map c
  have hnear : ∀ᶠ y in (p : Filter G), (c (W.cut d y))⁻¹ * y ∈ B := by
    filter_upwards [ha, hrepr.filter_mono he.1] with y hy h
    exact h hy
  have hhigh (β : I) : ∀ᶠ x in (r : Filter G), β < R.r x := by
    change ∀ᶠ y in (p : Filter G), β < R.r (c (W.cut d y))
    filter_upwards [hnear, he.2 β] with y hy hlen
    have h₀ : β < R.r y := by
      apply lt_of_not_ge
      intro hle
      rw [(W.zero _ _).mpr hle] at hlen
      omega
    have ht := R.mul (c (W.cut d y)) ((c (W.cut d y))⁻¹ * y)
    rw [mul_inv_cancel_left, (R.base _).mpr hy, max_bot_right] at ht
    exact h₀.trans_le ht
  let s := r.bind (fun u => r.map (fun v => u * v⁻¹))
  have hs : DecidesNat s := by
    intro f
    choose n hn using fun u : G => hr (fun v => f (u * v⁻¹))
    obtain ⟨m, hm⟩ := hr n
    refine ⟨m, ?_⟩
    change ∀ᶠ u in (r : Filter G), ∀ᶠ v in (r : Filter G), f (u * v⁻¹) = m
    filter_upwards [hm] with u hu
    rw [← hu]
    exact hn u
  have hs1 : (s : Filter G) ≤ 𝓝 (1 : G) := by
    intro U hu
    obtain ⟨V, hv, hvv⟩ := exists_nhds_one_split hu
    let N := V ∩ {v : G | v⁻¹ ∈ V}
    have hN : N ∈ 𝓝 (1 : G) := inter_mem hv
      (continuousAt_inv.preimage_mem_nhds (by simpa using hv))
    have hB : ∀ᶠ z in (r : Filter G), ∃ b ∈ (B : Set G), z * b ∈ N := by
      change ∀ᶠ y in (p : Filter G), ∃ b ∈ (B : Set G), c (W.cut d y) * b ∈ N
      filter_upwards [hnear, he.1 hN] with y hy hyN
      exact ⟨_, hy, by rw [mul_inv_cancel_left]; exact hyN⟩
    obtain ⟨b, _, hn⟩ := hr.countable hc (fun z b => z * b ∈ N) hB
    change ∀ᶠ u in (r : Filter G), ∀ᶠ v in (r : Filter G), u * v⁻¹ ∈ U
    filter_upwards [hn] with u hu'
    filter_upwards [hn] with v hv'
    have hh : u * b * (v * b)⁻¹ ∈ U := hvv _ hu'.1 _ hv'.2
    simpa [mul_assoc] using hh
  have hoff : ∀ᶠ z in (s : Filter G), z ∉ B := by
    change ∀ᶠ u in (r : Filter G), ∀ᶠ v in (r : Filter G), u * v⁻¹ ∉ B
    apply Filter.Eventually.of_forall
    intro u
    filter_upwards [hhigh (R.r u)] with v hv
    intro h
    have ht := R.mul u⁻¹ (u * v⁻¹)
    rw [inv_mul_cancel_left, R.inv, R.inv, (R.base _).mpr h, max_bot_right] at ht
    exact hv.not_ge ht
  exact no_complete hb hc W hs1 hoff hs

end K1751.Pfx
