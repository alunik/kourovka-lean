import K1829.Maximal

set_option autoImplicit false
namespace K1829
open Subgroup
variable {F : GClass} {G : Type} [Group G] [Finite G]

private theorem cyclic_step (h : Rules F) (hall : ∀ {p}, Spec F p → AllP F p)
    (hc : Clean F G) {p q : ℕ} (hp : Spec F p) (hq : Spec F q)
    (Q S : Subgroup G) [Q.Normal] (hQ : IsPGroup q Q) (hS : IsPGroup p S)
    [IsCyclic S] (eq : Q ⊔ S = ⊤) : F G := by
  by_cases he : p = q
  · subst p
    have ht := hQ.to_sup_of_normal_left hS
    rw [eq] at ht
    exact hall hq G (ht.of_equiv topEquiv)
  by_cases hr : Related F p q
  · have : Fact p.Prime := ⟨hp.1⟩
    have : Fact q.Prime := ⟨hq.1⟩
    have hd := disjoint_of_coprime_natCard
      (IsPGroup.coprime_card_of_ne q p (Ne.symm he) Q S hQ hS)
    have hcomp := isComplement'_of_disjoint_and_mul_eq_univ hd (Set.eq_univ_of_forall
      fun x => mem_sup_of_normal_left.mp (show x ∈ Q ⊔ S by rw [eq]; exact mem_top _))
    exact h.iso (SemidirectProduct.mulEquivSubgroup hcomp)
      ((hr.resolve_left he).1 Q S hQ hS inferInstance _)
  have nS : S.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    rw [← eq]
    refine sup_le (le_normalizer_iff.mpr ?_) le_normalizer
    intro x hx y hy
    have heq := hc.2.2 p q hp.1 hq.1 hr y x (hS.to_le (zpowers_le.mpr hy))
      (hQ.to_le (zpowers_le.mpr hx))
    rw [← heq.eq, mul_inv_cancel_right]
    exact hy
  exact h.join Q S inferInstance nS (hall hq Q hQ) (hall hp S hS) eq

private theorem clean_step [Nontrivial G] (h : Rules F)
    (hall : ∀ {p}, Spec F p → AllP F p) (hc : Clean F G)
    (pr : ∀ A : Subgroup G, A ≠ ⊤ → F A) : F G := by
  have : Group.IsSolvable G := hc.1
  obtain ⟨M,nM,hp⟩ := Split.prime_index (G := G)
  have m := isCoatom_of_index_prime hp
  by_contra bad
  have nm : ∀ K : Subgroup G, K ≠ ⊤ → K.Normal → K ≤ M := by
    intro K hk nk
    by_contra hn
    exact bad (h.join M K nM nk (pr M m.1) (pr K hk)
      (m.2 _ (lt_of_le_not_ge le_sup_left fun he => hn (le_sup_right.trans he))))
  obtain ⟨q,Q,hq,nQ,hQ,nPhi⟩ := frattini_factor (G := G)
  have : Fact q.Prime := ⟨hq⟩
  have dq : q ∣ Nat.card Q := hQ.card_eq_or_dvd.resolve_left fun e =>
    nPhi ((card_eq_one.mp e).le.trans bot_le)
  have sq := hc.2.1 q hq (dq.trans Q.card_subgroup_dvd_card)
  have lq : Q ≤ M := by
    refine nm Q (fun e => bad (hall sq G ?_)) nQ
    rw [e] at hQ
    exact hQ.of_equiv topEquiv
  obtain ⟨A,ma,hqa⟩ := coatom_missing nPhi
  have eq : A ⊔ Q = ⊤ :=
    ma.2 _ (lt_of_le_not_ge le_sup_left fun he => hqa (le_sup_right.trans he))
  have na : ¬A.Normal := fun n => m.1 (top_le_iff.mp
    (eq.ge.trans (sup_le (nm A ma.1 n) lq)))
  have hover : ∀ K : Subgroup G, K ≠ ⊤ → Q ≤ K → K ≤ M := by
    intro K hk hqk
    obtain ⟨J,mj,lk⟩ := (IsCoatomic.eq_top_or_exists_le_coatom K).resolve_left hk
    refine lk.trans (nm J mj.1 ?_)
    by_contra nj
    apply bad
    refine h.abnormal A J hc.1 (coatom_abnormal ma na) (coatom_abnormal mj nj)
      (pr A ma.1) (pr J mj.1) ?_
    intro x
    obtain ⟨a,ha,b,hb,e⟩ := mem_sup_of_normal_right.mp
      (show x ∈ A ⊔ Q by rw [eq]; exact mem_top _)
    exact ⟨a,ha,b,lk (hqk hb),e⟩
  have : Fact M.index.Prime := ⟨hp⟩
  let P : Sylow M.index G := Classical.arbitrary _
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ P, x ∉ M := by
    by_contra! all
    exact P.not_dvd_index (index_dvd_of_le
      (show P.toSubgroup ≤ M from fun y hy => all y hy))
  apply bad
  refine cyclic_step h hall hc (hc.2.1 M.index hp M.index_dvd_card) sq Q (zpowers x)
    hQ (P.isPGroup.to_le (zpowers_le.mpr hx)) ?_
  by_contra hn
  exact nx (hover _ hn le_sup_left ((show zpowers x ≤ Q ⊔ zpowers x from le_sup_right) (mem_zpowers x)))

theorem clean_mem (h : Rules F) (hall : ∀ {p}, Spec F p → AllP F p)
    (hc : Clean F G) : F G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rcases subsingleton_or_nontrivial G with ht | ht
    · exact h.trivial _
    refine clean_step h hall hc fun A ha => ?_
    have lt := card_lt_of_lt (lt_top_iff_ne_top.mpr ha)
    rw [card_top, hn] at lt
    exact ih (Nat.card A) lt (G := A) (hc.subgroup A) rfl

end K1829
