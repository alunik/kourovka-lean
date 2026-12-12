import Kourovka1751.Base

/-! Illanes's finite-to-countable resolvability theorem.  All tests for local
density are made against open subsets of the ambient space. -/

open Set
noncomputable section
namespace K1751.Illanes
universe u

variable {X : Type u} [TopologicalSpace X] {I : Type}
variable {U V W A B R S : Set X}

def Part (V U : Set X) : Prop := IsOpen V ∧ V.Nonempty ∧ V ⊆ U

theorem Part.trans (h : Part W V) (g : Part V U) : Part W U :=
  ⟨h.1, h.2.1, h.2.2.trans g.2.2⟩

theorem Part.self (h : Part V U) : Part V V :=
  ⟨h.1, h.2.1, Subset.rfl⟩

theorem Part.all (h : Part V U) : Part V univ :=
  ⟨h.1, h.2.1, subset_univ _⟩

/-- The set A meets every nonempty open part of U. -/
def Hits (A U : Set X) : Prop := ∀ V, Part V U → ∃ x ∈ V, x ∈ A

theorem Hits.mono (h : Hits A U) (hs : A ⊆ B) : Hits B U := by
  intro V hV
  obtain ⟨x, hx, ha⟩ := h V hV
  exact ⟨x, hx, hs ha⟩

theorem Hits.sub (h : Hits A U) (hs : V ⊆ U) : Hits A V :=
  fun W hW => h W ⟨hW.1, hW.2.1, hW.2.2.trans hs⟩

theorem Hits.cut (h : Hits A U) (hs : V ⊆ U) : Hits (A ∩ V) V := by
  intro W hW
  obtain ⟨x, hx, ha⟩ := h.sub hs W hW
  exact ⟨x, hx, ha, hW.2.2 hx⟩

/-- A disjoint family of subsets of R, each dense on U. -/
def Many (I : Type) (R U : Set X) : Prop :=
  ∃ D : I → Set X, (∀ i, D i ⊆ R ∧ Hits (D i) U) ∧
    ∀ i j x, x ∈ D i → x ∈ D j → i = j

theorem Many.hits (h : Many I R U) (i : I) : Hits R U := by
  obtain ⟨D, hd, _⟩ := h
  exact (hd i).2.mono (hd i).1

theorem Many.sub (h : Many I R U) (hv : V ⊆ U) (hs : R ∩ V ⊆ S) :
    Many I S V := by
  obtain ⟨D, hd, he⟩ := h
  refine ⟨fun i => D i ∩ V, ?_, fun i j x hx hy => he i j x hx.1 hy.1⟩
  exact fun i => ⟨fun _ hx => hs ⟨(hd i).1 hx.1, hx.2⟩, (hd i).2.cut hv⟩

/-- Choose the open patches before choosing witnesses on them. -/
private theorem patches (U : Set X) (p : Set X → Prop)
    (hp : ∀ V, Part V U → ∃ W, Part W V ∧ p W) :
    ∃ d : Set (Set X), (∀ V ∈ d, Part V U ∧ p V) ∧
      (∀ V ∈ d, ∀ W ∈ d, ∀ x, x ∈ V → x ∈ W → V = W) ∧
      ∀ V, Part V U → ∃ W ∈ d, ∃ x ∈ V, x ∈ W := by
  classical
  let F : Set (Set (Set X)) := {d | (∀ V ∈ d, Part V U ∧ p V) ∧
      ∀ V ∈ d, ∀ W ∈ d, ∀ x, x ∈ V → x ∈ W → V = W}
  have chain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ d ∈ F, ∀ t ∈ c, t ⊆ d := by
    intro c hc h
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ ht => subset_sUnion_of_mem ht⟩
    · intro V hV
      obtain ⟨t, ht, hv⟩ := mem_sUnion.mp hV
      exact (hc ht).1 V hv
    · intro V hV W hW x xv xw
      obtain ⟨s, hs, hv⟩ := mem_sUnion.mp hV
      obtain ⟨t, ht, hw⟩ := mem_sUnion.mp hW
      rcases h.total hs ht with hst | hts
      · exact (hc ht).2 V (hst hv) W hw x xv xw
      · exact (hc hs).2 V hv W (hts hw) x xv xw
  obtain ⟨d, hd⟩ := zorn_subset F chain
  refine ⟨d, hd.1.1, hd.1.2, ?_⟩
  intro V hV
  obtain ⟨W, hW, hw⟩ := hp V hV
  by_contra hm
  have hin : insert W d ∈ F := by
    constructor
    · intro T hT
      rcases mem_insert_iff.mp hT with rfl | ht
      · exact ⟨hW.trans hV, hw⟩
      · exact hd.1.1 T ht
    · intro Y hy Z hz x hxy hxz
      rcases mem_insert_iff.mp hy with rfl | hy'
      · rcases mem_insert_iff.mp hz with rfl | hz'
        · rfl
        · exact (hm ⟨Z, hz', x, hW.2.2 hxy, hxz⟩).elim
      · rcases mem_insert_iff.mp hz with rfl | hz'
        · exact (hm ⟨Y, hy', x, hW.2.2 hxz, hxy⟩).elim
        · exact hd.1.2 Y hy' Z hz' x hxy hxz
  have hw' : W ∈ d := hd.le_of_ge hin (subset_insert W d) (mem_insert _ _)
  obtain ⟨x, hx⟩ := hW.2.1
  exact hm ⟨W, hw', x, hW.2.2 hx, hx⟩

theorem many_glue (h : ∀ V, Part V U → ∃ W, Part W V ∧ Many I R W) :
    Many I R U := by
  classical
  obtain ⟨d, hp, he, hd⟩ := patches U (Many I R) h
  have hx (V : Set X) (hv : V ∈ d) : ∃ D : I → Set X,
      (∀ i, D i ⊆ R ∧ Hits (D i) V) ∧ ∀ i j x, x ∈ D i → x ∈ D j → i = j :=
    (hp V hv).2
  choose! D hD hE using hx
  refine ⟨fun i => {x | ∃ V ∈ d, x ∈ V ∧ x ∈ D V i}, ?_, ?_⟩
  · intro i
    constructor
    · rintro x ⟨V, hv, _, hx⟩
      exact (hD V hv i).1 hx
    · intro W hW
      obtain ⟨V, hv, x, xw, xv⟩ := hd W hW
      have hpart : Part (W ∩ V) V :=
        ⟨hW.1.inter (hp V hv).1.1, ⟨x, xw, xv⟩, inter_subset_right⟩
      obtain ⟨y, hy, hy'⟩ := (hD V hv i).2 _ hpart
      exact ⟨y, hy.1, V, hv, hy.2, hy'⟩
  · rintro i j x ⟨V, hv, xv, xi⟩ ⟨W, hw, xw, xj⟩
    obtain rfl := he V hv W hw x xv xw
    exact hE _ hv i j x xi xj

/-- No two disjoint subsets are dense together on any nonempty open set. -/
def Thin (A : Set X) : Prop := ¬ ∃ V, Part V univ ∧ Many Bool A V

private theorem thin_glue
    (h : ∀ V, Part V U → ∃ W, Part W V ∧ ∃ A, A ⊆ R ∧ Hits A W ∧ Thin A) :
    ∃ A, A ⊆ R ∧ Hits A U ∧ Thin A := by
  classical
  obtain ⟨d, hp, he, hd⟩ := patches U (fun W => ∃ A, A ⊆ R ∧ Hits A W ∧ Thin A) h
  have hx (V : Set X) (hv : V ∈ d) : ∃ A, A ⊆ R ∧ Hits A V ∧ Thin A :=
    (hp V hv).2
  choose! D hD hH hT using hx
  let B : Set X := {x | ∃ V ∈ d, x ∈ V ∧ x ∈ D V}
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro x ⟨V, hv, _, hx⟩
    exact hD V hv hx
  · intro W hW
    obtain ⟨V, hv, x, xw, xv⟩ := hd W hW
    have hpart : Part (W ∩ V) V :=
      ⟨hW.1.inter (hp V hv).1.1, ⟨x, xw, xv⟩, inter_subset_right⟩
    obtain ⟨y, hy, hy'⟩ := hH V hv _ hpart
    exact ⟨y, hy.1, V, hv, hy.2, hy'⟩
  · rintro ⟨W, hW, hm⟩
    obtain ⟨x, xw, V, hv, xv, _⟩ := hm.hits false W hW.self
    apply hT V hv
    refine ⟨W ∩ V, ⟨hW.1.inter (hp V hv).1.1, ⟨x, xw, xv⟩, subset_univ _⟩,
      hm.sub inter_subset_left ?_⟩
    rintro y ⟨⟨Z, hz, yz, yd⟩, _, yv⟩
    obtain rfl := he Z hz V hv y yz yv
    exact yd

/-- Keep a smaller remainder at each step and save its dense difference. -/
private theorem iterate (p : Set X → Prop) (hr : p R)
    (step : ∀ S, p S → ∃ T, T ⊆ S ∧ p T ∧ Hits (S \ T) U) :
    Many ℕ R U := by
  classical
  have advance (s : {s // p s}) :
      ∃ t : {t // p t}, t.val ⊆ s.val ∧ Hits (s.val \ t.val) U := by
    obtain ⟨t, ht, pt, hd⟩ := step s.val s.property
    exact ⟨⟨t, pt⟩, ht, hd⟩
  choose f hf hd using advance
  let a : ℕ → {s // p s} := Nat.rec ⟨R, hr⟩ (fun _ s => f s)
  have mono : Antitone (fun n => (a n).val) :=
    antitone_nat_of_succ_le fun n => hf (a n)
  refine ⟨fun n => (a n).val \ (a (n+1)).val, ?_, ?_⟩
  · exact fun n => ⟨fun _ hx => mono (Nat.zero_le n) hx.1, hd (a n)⟩
  · intro i j x hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hi.2 (mono (Nat.succ_le_of_lt hlt) hj.1)).elim
    · exact heq
    · exact (hj.2 (mono (Nat.succ_le_of_lt hgt) hi.1)).elim

/-- Extract one thin dense subset on a patch whose open parts all fail
countable resolvability. -/
private theorem extract_thin
    (hu : ∀ V, Part V U → ¬ Many ℕ univ V) (hr : Hits R U) :
    ∃ A, A ⊆ R ∧ Hits A U ∧ Thin A := by
  classical
  apply thin_glue
  intro V hV
  by_contra hn
  apply hu V hV
  suffices h : Many ℕ R V from h.sub Subset.rfl (subset_univ _)
  apply iterate (fun S => S ⊆ R ∧ Hits S V) ⟨Subset.rfl, hr.sub hV.2.2⟩
  rintro S ⟨hs, hd⟩
  have split : Many Bool S V := by
    apply many_glue
    intro O hO
    have nt : ¬ Thin (S ∩ O) :=
      fun ht => hn ⟨O, hO, S ∩ O, inter_subset_left.trans hs, hd.cut hO.2.2, ht⟩
    unfold Thin at nt
    obtain ⟨W, hW, hm⟩ := not_not.mp nt
    obtain ⟨x, xw, _, xo⟩ := hm.hits false W hW.self
    exact ⟨W ∩ O, ⟨hW.1.inter hO.1, ⟨x, xw, xo⟩, inter_subset_right⟩,
      hm.sub inter_subset_left (fun _ hx => hx.1.1)⟩
  obtain ⟨D, hD, he⟩ := split
  refine ⟨D false, (hD false).1, ⟨(hD false).1.trans hs, (hD false).2⟩,
    (hD true).2.mono ?_⟩
  intro x hx
  refine ⟨(hD true).1 hx, fun hy => ?_⟩
  have := he true false x hx hy
  contradiction

private theorem thin_unique (ht : Thin A) (hV : Part V U) (hd : Hits (A ∩ R) V)
    (he : Hits (A ∩ S) V) : ∃ x ∈ R, x ∈ S := by
  by_contra hn
  apply ht
  refine ⟨V, hV.all, fun b => if b then A ∩ S else A ∩ R, ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨inter_subset_left, hd⟩
    · exact ⟨inter_subset_left, he⟩
  · intro i j x hx hy
    cases i <;> cases j
    · rfl
    · exact (hn ⟨x, hx.2, hy.2⟩).elim
    · exact (hn ⟨x, hy.2, hx.2⟩).elim
    · rfl

/-- Deleting a thin set costs at most one color locally. -/
private theorem delete_thin (ht : Thin A) {n : ℕ} (hm : Many (Fin (n+1)) R U) :
    Many (Fin n) (R \ A) U := by
  classical
  obtain ⟨D, hD, he⟩ := hm
  apply many_glue
  intro V hV
  have exc : ∃ W, Part W V ∧ ∃ i : Fin (n+1), ∀ j, j ≠ i →
      ∀ O, Part O W → ¬ Hits (A ∩ D j) O := by
    by_cases hc : ∃ W, Part W V ∧ ∃ i, Hits (A ∩ D i) W
    · obtain ⟨W, hW, i, hi⟩ := hc
      refine ⟨W, hW, i, ?_⟩
      intro j hji O hO hj
      obtain ⟨x, hx, hx'⟩ := thin_unique ht hO hj (hi.sub hO.2.2)
      exact hji (he j i x hx hx')
    · exact ⟨V, hV.self, 0, fun j _ O hO hj => hc ⟨O, hO, j, hj⟩⟩
  obtain ⟨W, hW, i, hi⟩ := exc
  refine ⟨W, hW, fun j => D (i.succAbove j) \ A, ?_, ?_⟩
  · intro j
    refine ⟨fun _ hx => ⟨(hD _).1 hx.1, hx.2⟩, ?_⟩
    intro O hO
    by_contra hn
    apply hi (i.succAbove j) (Fin.succAbove_ne _ _) O hO
    intro L hL
    obtain ⟨x, hx, hx'⟩ := (hD (i.succAbove j)).2 L (((hL.trans hO).trans hW).trans hV)
    refine ⟨x, hx, ?_, hx'⟩
    by_contra hxa
    exact hn ⟨x, hL.2.2 hx, hx', hxa⟩
  · intro j k x hx hy
    exact Fin.succAbove_right_injective (he (i.succAbove j) (i.succAbove k) x hx.1 hy.1)

private theorem omega_of_many (hm : Many ℕ (univ : Set X) univ) : OmegaRes X := by
  classical
  obtain ⟨D, hD, he⟩ := hm
  let c (x : X) := if h : ∃ i, x ∈ D i then h.choose else 0
  refine ⟨c, ?_⟩
  intro i
  apply dense_iff_inter_open.mpr
  intro V ho hv
  obtain ⟨x, hx, hxi⟩ := (hD i).2 V ⟨ho, hv, subset_univ _⟩
  have h : ∃ j, x ∈ D j := ⟨i, hxi⟩
  refine ⟨x, hx, show c x = i from ?_⟩
  dsimp only [c]
  rw [dite_eq_left h]
  exact he h.choose i x h.choose_spec hxi

/-- Illanes's theorem, for an arbitrary topological space. -/
theorem omega_of_finite (h : ∀ n : ℕ, Many (Fin n) (univ : Set X) univ) : OmegaRes X := by
  classical
  by_contra hn
  have localize : ∃ U : Set X, Part U univ ∧ ∀ V, Part V U → ¬ Many ℕ univ V := by
    by_contra hb
    apply hn
    apply omega_of_many
    apply many_glue
    intro U hU
    by_contra hbad
    exact hb ⟨U, hU, fun V hV hm => hbad ⟨V, hV, hm⟩⟩
  obtain ⟨U, hU, hu⟩ := localize
  apply hu U hU.self
  apply iterate (fun R => ∀ n : ℕ, Many (Fin n) R U)
    (fun n => (h n).sub (subset_univ U) (subset_univ _))
  intro R hr
  obtain ⟨A, ha, hd, ht⟩ := extract_thin hu ((hr 1).hits 0)
  refine ⟨R \ A, fun _ hx => hx.1, fun n => delete_thin ht (hr (n+1)), hd.mono ?_⟩
  exact fun _ hx => ⟨ha hx, fun hy => hy.2 hx⟩

end K1751.Illanes
