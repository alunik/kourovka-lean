import K914.PureResult
import K914.PairDefs

/-! Induction first on the number of factors and then on the number of
primes. The finite prime set comes from a finite witness in a reduced family.
-/
set_option autoImplicit false
namespace K914
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {ι : Type} {F : ι → Subgroup G}
  {π σ : Set ℕ}

theorem LocalPi.enlarge {H : Subgroup G} (h : LocalPi π H) (ht : π ⊆ σ) : LocalPi σ H := by
  intro s hs hsub
  obtain ⟨hfin,hord⟩ := h s hs hsub
  exact ⟨hfin,fun x hx => (hord x hx).mono ht⟩

theorem Reduced.part_family (h : Reduced π F)
    (hl : ∀ i j, i ≠ j → PairLaws (F i) (F j)) (P : Set ℕ) :
    Family P (fun i => parts (F i) P (h.ab i)) where
  ab i a ha b hb := h.ab i a ha.1 b hb.1
  torsion _ _ hx := hx.2
  swap := by
    intro i j b hb a ha
    by_cases e : i = j
    · subst j
      exact ⟨a,ha,b,hb,(h.ab i _ hb.1 _ ha.1).eq⟩
    obtain ⟨a',ha',b',hb',he⟩ := h.swap i j _ hb.1 _ ha.1
    have law := hl i j e
    have hp := law.comm_pi ha.1 hb.1 ha.2 hb.2
    have hpa := (law.swap_iff ha.1 hb.1 ha' hb' he).mp hp
    have hpb := (law.swap_right_iff ha.1 hb.1 ha' hb' he).mp hp
    refine ⟨a',⟨ha',?_⟩,b',⟨hb',?_⟩,he⟩
    · simpa using ha.2.mul hpa (h.ab i _ ha.1 _ ((F i).mul_mem ((F i).inv_mem ha.1) ha'))
    · simpa using hpb.inv.mul hb.2 (h.ab j _ ((F j).inv_mem
        ((F j).mul_mem hb.1 ((F j).inv_mem hb'))) _ hb.1)

theorem Reduced.of_vanishing (h : Reduced π F)
    (hz : ∀ p : ℕ, ∀ [Fact p.Prime], p ∈ π → ∀ i j, i ≠ j →
      ∀ x ∈ ⁅F i ⊔ F j,F i ⊔ F j⁆, PiElem {p} x → x = 1) :
    LocalPi π (⊤ : Subgroup G) := by
  have hc (i j : ι) (x : G) (hx : x ∈ F i) (y : G) (hy : y ∈ F j) : Commute x y := by
    by_cases e : i = j
    · subst j
      exact h.ab i _ hx _ hy
    apply commutatorElement_eq_one_iff_commute.mp
    have hm : ⁅x,y⁆ ∈ ⁅F i ⊔ F j,F i ⊔ F j⁆ :=
      Subgroup.commutator_mem_commutator ((le_sup_left : F i ≤ F i ⊔ F j) hx)
        ((le_sup_right : F j ≤ F i ⊔ F j) hy)
    have ht := (h.derived e).elem hm
    apply orderOf_eq_one_iff.mp
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    have : Fact p.Prime := ⟨hp⟩
    have hor := orderOf_pow_orderOf_div ht.1.orderOf_pos.ne' hpd
    have heq := hz p (ht.2 p hp hpd) i j e _ (Subgroup.pow_mem _ hm (orderOf ⁅x,y⁆ / p))
      ((piElem_singleton_iff p _).mpr ⟨1, by rw [hor,pow_one]⟩)
    exact hp.ne_one (hor.symm.trans (orderOf_eq_one_iff.mpr heq))
  have hg (x : G) : x ∈ iSup F := h.full.symm ▸ Subgroup.mem_top x
  have hcomm (x y : G) : Commute x y := by
    refine Subgroup.iSup_induction F (C := fun z => Commute z y) (hg x) ?_
      (Commute.one_left _) (fun _ _ => Commute.mul_left)
    intro i a ha
    exact Subgroup.iSup_induction F (C := Commute a) (hg y) (fun j => hc i j a ha)
      (Commute.one_right _) (fun _ _ => Commute.mul_right)
  have : IsMulCommutative (⊤ : Subgroup G) :=
    IsMulCommutative.of_setLike_mul_comm fun x _ y _ => (hcomm x y).eq
  exact localPi_of_isMulCommutative _ fun x _ =>
    Subgroup.iSup_induction F (C := PiElem π) (hg x) h.torsion (piElem_one π G)
      (fun a b ha hb => ha.mul hb (hcomm a b))

/-- The two remaining inputs of the induction are the identities in one
pair and vanishing of derived p-elements by coprime action on triples. -/
structure MixedProof : Prop where
  laws {D : Type u} [Group D] {κ : Type} {E : κ → Subgroup D} {P : Set ℕ}
    (h : Reduced P E) : ∀ i j, i ≠ j → PairLaws (E i) (E j)
  vanish {D : Type u} [Group D] {κ : Type} {E : κ → Subgroup D} {P : Set ℕ}
    (h : Reduced P E) (hl : ∀ i j, i ≠ j → PairLaws (E i) (E j))
    (p : ℕ) [Fact p.Prime] (hpP : p ∈ P)
    (hp : LocalPi {p} (⨆ i, parts (E i) {p} (h.ab i)))
    (hq : LocalPi {p}ᶜ (⨆ i, parts (E i) {p}ᶜ (h.ab i)))
    {i j : κ} (hij : i ≠ j) (x : D) (hx : x ∈ ⁅E i ⊔ E j, E i ⊔ E j⁆)
    (he : PiElem {p} x) : x = 1

namespace MixedProof
variable (m : MixedProof.{u})
include m

theorem finite_support [Fintype ι]
    (ih : ∀ P, Shorter.{u} P (Fintype.card ι))
    (hf : Family π F) (hπ : π.Finite) : LocalPi π (iSup F) := by
  suffices ht : ∀ n : ℕ, ∀ (P : Set ℕ), P.Finite → P.ncard < n →
      ∀ (D : Type u) [Group D] (E : ι → Subgroup D),
        Family P E → LocalPi P (iSup E) from
    ht _ π hπ (Nat.lt_succ_self _) G F hf
  intro n
  induction n with
  | zero =>
    intro P _ hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ind =>
    intro P hfin hn D _ E he
    apply he.reduce (ih P)
    intro D' _ E' hr _ _
    have laws := m.laws hr
    apply hr.of_vanishing
    intro p _ hpp i j hij x hx hx'
    have hsingle := localPi_prime (hr.part_family laws {p})
    have hpart := hr.part_family laws {p}ᶜ
    have hsm : Family (P \ {p}) (fun l => parts (E' l) {p}ᶜ (hr.ab l)) :=
      { hpart with
        torsion := fun l a ha => ⟨ha.2.1, fun q hq hd =>
          ⟨(hr.torsion l _ ha.1).2 _ hq hd, ha.2.2 q hq hd⟩⟩ }
    have hlt := Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hpp) hfin
    have hq := ind _ hfin.sdiff (hlt.trans_le (Nat.le_of_lt_succ hn)) D' _ hsm
    exact m.vanish hr laws p hpp hsingle (hq.enlarge (fun _ ht => ht.2)) hij _ hx hx'

theorem arbitrary_support [Fintype ι] (ih : ∀ P, Shorter.{u} P (Fintype.card ι))
    (hf : Family π F) : LocalPi π (iSup F) := by
  apply hf.reduce (ih π)
  intro D _ E hr _ _
  by_contra hbad
  obtain ⟨s,hs,hsub,hfail⟩ := Family.finiteWitness hr.full hbad
  let P : Set ℕ := ⋃ x ∈ s, ↑(orderOf x).primeFactors
  have hfin : P.Finite := hs.biUnion fun _ _ => Finset.finite_toSet _
  have hle : P ⊆ π := by
    intro q hq
    obtain ⟨x,hx,hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hsub hx)
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact (hr.torsion i _ hi).2 _ hp hd
  have hparts := m.finite_support ih (hr.part_family (m.laws hr) P) hfin
  apply hfail
  refine (hparts.enlarge hle).mono ((Subgroup.closure_le _).mpr ?_)
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hsub hx)
  have ht := (hr.torsion i _ hi).1
  refine le_iSup (fun i => parts (E i) P (hr.ab i)) i ⟨hi,ht,?_⟩
  intro q hp hd
  exact Set.mem_iUnion₂.mpr ⟨x,hx,Nat.mem_primeFactors.mpr ⟨hp,hd,ht.orderOf_pos.ne'⟩⟩

theorem all [Fintype ι] (hf : Family π F) : LocalPi π (iSup F) := by
  suffices h : ∀ n, ∀ P, Shorter.{u} P n from
    h _ π G ι F (Nat.lt_succ_self _) hf
  intro n
  induction n with
  | zero =>
    intro _ D _ κ _ E hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro P D _ κ _ E hn hE
    exact m.arbitrary_support (fun Q X _ η _ L hlt =>
      ih Q X η L (hlt.trans_le (Nat.le_of_lt_succ hn))) hE

end MixedProof
end K914
