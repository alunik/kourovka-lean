import K1537.SolubleAction

/-! Finite sets of iterated commutators and their common fixed points. -/

namespace K1537.SolAux

open Subgroup Function
variable {G : Type*} [Group G] {S : Set G}

/-- Right-nested commutators, with generators at level zero. -/
def words (S : Set G) : ℕ → Set G
  | 0 => S
  | n + 1 => Set.image2 br S (words S n)

theorem words_finite (hf : S.Finite) (n : ℕ) : (words S n).Finite := by
  induction n with
  | zero => exact hf
  | succ n ih => exact Set.Finite.image2 _ hf ih

/-- Commutation modulo a normal subgroup can be tested on any generators. -/
theorem gen_test (K : Subgroup G) [K.Normal] (gen : closure S = ⊤) {x : G}
    (hc : ∀ s ∈ S, br s x ∈ K) (g : G) : br g x ∈ K := by
  have hg : g ∈ closure S := by rw [gen]; exact mem_top _
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact hc a ha
  | one => simp [br]
  | mul a b _ _ ia ib =>
    rw [show br (a * b) x = act b (br a x) * br b x by unfold br act; group]
    exact K.mul_mem (act_mem b ia) ib
  | inv a _ ia =>
    rw [show br a⁻¹ x = (act a⁻¹ (br a x))⁻¹ by unfold br act; group]
    exact K.inv_mem (act_mem a⁻¹ ia)

theorem last_nonzero (f : G → G) (P : G → Prop) (hstep : ∀ x, P x → P (f x))
    {x : G} (hx : P x) (he : x ≠ 1) (n : ℕ) (hn : f^[n] x = 1) :
    ∃ y, P y ∧ y ≠ 1 ∧ f y = 1 := by
  induction n generalizing x with
  | zero => exact (he hn).elim
  | succ n ih =>
    by_cases h : f x = 1
    · exact ⟨x, hx, he, h⟩
    · exact ih (hstep _ hx) h hn

/-- Process the operators one by one. Taking a last nonzero difference preserves
all previous fixed-point conditions because the differences commute. -/
theorem pick_fixed {A : Subgroup G} [A.Normal] (hA : Ab A) (hne : ∃ x ∈ A, x ≠ 1)
    {Z : Set G} (hf : Z.Finite)
    (hz : ∀ z ∈ Z, ∀ g : G, br g z ∈ centralizer (A : Set G))
    (hnil : ∀ z ∈ Z, ∀ x ∈ A, ∃ n : ℕ, (diff z)^[n] x = 1) :
    ∃ x ∈ A, x ≠ 1 ∧ ∀ z ∈ Z, diff z x = 1 := by
  induction Z, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx, he⟩ := hne
    exact ⟨x, hx, he, by simp⟩
  | @insert z T _ _ ih =>
    obtain ⟨x, hx, he, ht⟩ := ih (fun t h => hz t (Set.mem_insert_of_mem z h))
      (fun t h => hnil t (Set.mem_insert_of_mem z h))
    obtain ⟨n, hn⟩ := hnil z (Set.mem_insert z T) x hx
    let P := fun y => y ∈ A ∧ ∀ t ∈ T, diff t y = 1
    have step : ∀ y, P y → P (diff z y) := by
      rintro y ⟨hy, hfix⟩
      refine ⟨diff_mem z hy, ?_⟩
      intro t h
      rw [diff_comm hA (hz t (Set.mem_insert_of_mem z h) z) hy, hfix t h, diff_one]
    obtain ⟨y, ⟨hy, hfix⟩, hey, hzy⟩ := last_nonzero (diff z) P step ⟨hx, ht⟩ he n hn
    refine ⟨y, hy, hey, ?_⟩
    intro t h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact hzy
    · exact hfix t h

/-- If all commutators at level m act trivially on a nontrivial abelian
normal subgroup, there is a nontrivial element fixed by every generator. -/
theorem common (hf : S.Finite) (hg : Good S) (gen : closure S = ⊤) (m : ℕ)
    (A : Subgroup G) [A.Normal] (hA : Ab A) (hne : ∃ x ∈ A, x ≠ 1)
    (hc : ∀ z ∈ words S m, z ∈ centralizer (A : Set G)) :
    ∃ x ∈ A, x ≠ 1 ∧ ∀ s ∈ S, diff s x = 1 := by
  induction m generalizing A with
  | zero =>
    obtain ⟨x, hx, he⟩ := hne
    exact ⟨x, hx, he, fun s hs => diff_fix.mpr (mem_centralizer_iff.mp (hc s hs) x hx)⟩
  | succ m ih =>
    have hz : ∀ z ∈ words S m, ∀ g : G, br g z ∈ centralizer (A : Set G) := by
      intro z h
      exact gen_test _ gen (fun s hs => hc _ ⟨s, hs, z, h, rfl⟩)
    have hnil : ∀ z ∈ words S m, ∀ x ∈ A, ∃ n : ℕ, (diff z)^[n] x = 1 := by
      intro z h x hx
      have ht := hz z h
      cases m with
      | zero => exact local_gen hA hg h hx
      | succ m =>
        obtain ⟨s, hs, u, _, rfl⟩ := h
        exact local_step hA hg hs hx (ht s)
    let J := A ⊓ centralizer (words S m)
    have memJ (x : G) : x ∈ J ↔ x ∈ A ∧ ∀ z ∈ words S m, diff z x = 1 := by
      constructor
      · intro h
        exact ⟨h.1, fun z hz => diff_fix.mpr (mem_centralizer_iff.mp h.2 z hz).symm⟩
      · intro h
        exact ⟨h.1, mem_centralizer_iff.mpr fun z hz => (diff_fix.mp (h.2 z hz)).symm⟩
    have : J.Normal := by
      constructor
      intro x hx g
      obtain ⟨hxa, hxf⟩ := (memJ _).mp hx
      suffices h : act g⁻¹ x ∈ J by simpa [act] using h
      refine (memJ _).mpr ⟨act_mem _ hxa, ?_⟩
      intro z h
      rw [diff_conj (hz z h g⁻¹) hxa, hxf z h]
      simp [act]
    obtain ⟨x, hx, he, ht⟩ := pick_fixed hA hne (words_finite hf m) hz hnil
    have hJ : Ab J := fun a ha b hb => hA a ha.1 b hb.1
    have hJc : ∀ z ∈ words S m, z ∈ centralizer (J : Set G) := by
      intro z h
      exact mem_centralizer_iff.mpr fun y hy => diff_fix.mp (((memJ y).mp hy).2 z h)
    obtain ⟨y, hy, hey, hs⟩ := ih J hJ ⟨x, (memJ _).mpr ⟨hx, ht⟩, he⟩ hJc
    exact ⟨y, hy.1, hey, hs⟩

end K1537.SolAux

/-! Testing centrality on generators, at finite levels and at their union. -/

namespace K1537.SolAux

open Subgroup
variable {G : Type*} [Group G] {S : Set G}

theorem upper_iff (gen : closure S = ⊤) (k : ℕ) (x : G) :
    x ∈ upperCentralSeries G (k + 1) ↔ ∀ s ∈ S, br s x ∈ upperCentralSeries G k := by
  rw [← Subgroup.inv_mem_iff, mem_upperCentralSeries_succ_iff]
  constructor
  · intro h s _
    simpa only [commutatorElement_def, br, mul_inv_rev, inv_inv, mul_assoc] using
      (upperCentralSeries G k).inv_mem (h s⁻¹)
  · intro h y
    simpa only [commutatorElement_def, br, mul_inv_rev, inv_inv, mul_assoc] using
      (upperCentralSeries G k).inv_mem (gen_test _ gen h y⁻¹)

/-- Trading one level of commutators for one level of the upper central series. -/
theorem words_upper (gen : closure S = ⊤) (m k : ℕ) :
    words S m ⊆ upperCentralSeries G k ↔ upperCentralSeries G (k + m) = ⊤ := by
  induction m generalizing k with
  | zero =>
    change S ⊆ upperCentralSeries G k ↔ upperCentralSeries G k = ⊤
    rw [← Subgroup.closure_le, gen, top_le_iff]
  | succ m ih =>
    rw [show k + (m + 1) = (k + 1) + m by rw [Nat.add_assoc, Nat.add_comm m 1], ← ih (k + 1)]
    constructor
    · intro h x hx
      exact (upper_iff gen k x).mpr fun s hs => h ⟨s, hs, x, hx, rfl⟩
    · rintro h _ ⟨s, hs, x, hx, rfl⟩
      exact (upper_iff gen k x).mp (h hx) s hs

/-- The union of the finite terms of the upper central series. -/
abbrev limit (G : Type*) [Group G] : Subgroup G := ⨆ k : ℕ, upperCentralSeries G k

theorem finite_bound {T : Set G} (hf : T.Finite) (h : T ⊆ limit G) :
    ∃ k : ℕ, T ⊆ upperCentralSeries G k := by
  induction T, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨k, hk⟩ := ih (fun _ ht => h (Set.mem_insert_of_mem x ht))
    obtain ⟨j, hj⟩ := (mem_iSup_of_directed (upperCentralSeries_mono G).directed_le).mp
      (h (Set.mem_insert x T))
    refine ⟨max j k, ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | ht
    · exact upperCentralSeries_mono G (le_max_left j k) hj
    · exact upperCentralSeries_mono G (le_max_right j k) (hk ht)

/-- The generator test holds at the limit because the set of generators is finite. -/
theorem limit_test (hf : S.Finite) (gen : closure S = ⊤) {x : G}
    (h : ∀ s ∈ S, br s x ∈ limit G) : x ∈ limit G := by
  have ht : (fun s => br s x) '' S ⊆ limit G := by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  obtain ⟨k, hk⟩ := finite_bound (hf.image _) ht
  apply (le_iSup (upperCentralSeries G) (k + 1) : upperCentralSeries G (k + 1) ≤ limit G)
  exact (upper_iff gen k x).mpr fun s hs => hk ⟨s, hs, rfl⟩

end K1537.SolAux

/-! A soluble group generated by finitely many elements is nilpotent if each
generator is Engel on all of its conjugates. -/

namespace K1537
open Subgroup Function
variable {G : Type*} [Group G]

namespace SolAux

variable {S : Set G} {Q : Type*} [Group Q]

theorem map_diff (f : G →* Q) (s : G) : Semiconj f (diff s) (diff (f s)) := by
  intro x
  simp only [diff, br, map_mul, map_inv]

theorem good_map (f : G →* Q) (hf : Surjective f) (hg : Good S) : Good (f '' S) := by
  rintro _ ⟨s, hs, rfl⟩ a
  obtain ⟨g, rfl⟩ := hf a
  obtain ⟨n, hn⟩ := hg s hs g
  refine ⟨n, ?_⟩
  have h := ((map_diff f s).iterate_right n) (act g s)
  rw [hn] at h
  simpa only [act, map_mul, map_inv, map_one] using h.symm

theorem gen_map (f : G →* Q) (hf : Surjective f) (gen : closure S = ⊤) :
    closure (f '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, gen, map_top_of_surjective f hf]

theorem words_map (f : G →* Q) (S : Set G) (n : ℕ) :
    words (f '' S) n = f '' words S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Set.image2 br (f '' S) (words (f '' S) n) = f '' Set.image2 br S (words S n)
    rw [ih]
    ext y
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨br s x, ⟨s, hs, x, hx, rfl⟩, by simp only [br, map_mul, map_inv]⟩
    · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
      exact ⟨f s, ⟨s, hs, rfl⟩, f x, ⟨x, hx, rfl⟩, by simp only [br, map_mul, map_inv]⟩

theorem ab_map {A : Subgroup G} (hA : Ab A) (f : G →* Q) : Ab (A.map f) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← map_mul, hA a ha b hb, map_mul]

/-- In the quotient by the union of the finite central terms, a nontrivial
image of A would contain a nontrivial element fixed by the generators. -/
theorem in_limit (hf : S.Finite) (hg : Good S) (gen : closure S = ⊤)
    {A : Subgroup G} [ha : A.Normal] (hA : Ab A) (m : ℕ) (hm : words S m ⊆ A) :
    A ≤ limit G := by
  let f := QuotientGroup.mk' (limit G)
  have sur : Surjective f := QuotientGroup.mk'_surjective _
  have ker (x : G) : f x = 1 ↔ x ∈ limit G := QuotientGroup.eq_one_iff _
  have : (A.map f).Normal := ha.map f sur
  have hc : ∀ z ∈ words (f '' S) m, z ∈ centralizer (A.map f : Set (G ⧸ limit G)) := by
    rw [words_map]
    rintro _ ⟨z, hz, rfl⟩
    exact mem_centralizer_iff.mpr fun a h => ab_map hA f a h _ ⟨z, hm hz, rfl⟩
  intro x hx
  by_contra hn
  have hne : ∃ y ∈ A.map f, y ≠ 1 :=
    ⟨f x, ⟨x, hx, rfl⟩, fun h => hn ((ker x).mp h)⟩
  obtain ⟨y, _, he, ht⟩ := common (hf.image f) (good_map f sur hg) (gen_map f sur gen)
    m (A.map f) (ab_map hA f) hne hc
  obtain ⟨u, rfl⟩ := sur y
  apply he
  apply (ker u).mpr
  apply limit_test hf gen
  intro s hs
  apply (ker _).mp
  have heq : f (br s u) = diff (f u) (f s) := map_diff f u s
  rw [heq, diff_fix]
  exact (diff_fix.mp (ht _ ⟨s, hs, rfl⟩)).symm

theorem quotient_words (gen : closure S = ⊤) (A : Subgroup G) [A.Normal]
    (hn : Group.IsNilpotent (G ⧸ A)) : ∃ m, words S m ⊆ A := by
  let f := QuotientGroup.mk' A
  have sur : Surjective f := QuotientGroup.mk'_surjective _
  obtain ⟨m, hm⟩ := hn.nilpotent'
  have h : words (f '' S) m ⊆ upperCentralSeries (G ⧸ A) 0 :=
    (words_upper (gen_map f sur gen) m 0).mpr (by rw [Nat.zero_add]; exact hm)
  rw [words_map, upperCentralSeries_zero] at h
  exact ⟨m, fun x hx => (QuotientGroup.eq_one_iff x).mp (mem_bot.mp (h ⟨x, hx, rfl⟩))⟩

/-- Induction on the derived length. -/
theorem soluble_step (d : ℕ) (hf : S.Finite) (hg : Good S) (gen : closure S = ⊤)
    (hd : Subgroup.derivedSeries G d = ⊥) : Group.IsNilpotent G := by
  induction d generalizing G with
  | zero =>
    rw [Subgroup.derivedSeries_zero] at hd
    exact ⟨0, hd.symm⟩
  | succ d ih =>
    let A := Subgroup.derivedSeries G d
    have hA : Ab A := by
      rw [Subgroup.derivedSeries_succ] at hd
      have h : A ≤ centralizer (A : Set G) := commutator_eq_bot_iff_le_centralizer.mp hd
      exact fun a ha b hb => mem_centralizer_iff.mp (h hb) a ha
    let f := QuotientGroup.mk' A
    have sur : Surjective f := QuotientGroup.mk'_surjective _
    have hd' : Subgroup.derivedSeries (G ⧸ A) d = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq sur d, Subgroup.map_eq_bot_iff]
      exact le_of_eq (QuotientGroup.ker_mk' A).symm
    have hn := ih (hf.image f) (good_map f sur hg) (gen_map f sur gen) hd'
    obtain ⟨m, hm⟩ := quotient_words gen A hn
    have hlim := in_limit hf hg gen hA m hm
    obtain ⟨k, hk⟩ := finite_bound (words_finite hf m) (fun _ hx => hlim (hm hx))
    exact ⟨k + m, (words_upper gen m k).mp hk⟩

end SolAux

open SolAux in
theorem soluble_nil {X : Set G} (hx : Invar X) (he : Engel X) : NilFin X := by
  intro s hf hs hsv
  let H := closure s
  let T := H.subtype ⁻¹' s
  have ht : T.Finite := hf.preimage (Subgroup.subtype_injective H).injOn
  have hg : Good T := by
    intro x h g
    have hX : H.subtype x ∈ X := hs h
    obtain ⟨n, hn⟩ := he _ (hx _ hX (H.subtype g)) _ hX
    refine ⟨n, ?_⟩
    apply Subgroup.subtype_injective H
    rw [(map_diff H.subtype x).iterate_right n, map_one]
    exact hn
  obtain ⟨d, hd⟩ := @Group.IsSolvable.solvable _ _ hsv
  exact soluble_step d ht hg (Subgroup.closure_preimage_eq_top s) hd

end K1537
