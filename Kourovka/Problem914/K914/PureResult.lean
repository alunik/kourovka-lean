import K914.Reduction
import K914.Pure
import K914.Two

/-! Local finiteness of a product of pairwise permutable abelian p-groups. -/
set_option autoImplicit false
namespace K914
universe u
variable {G : Type u} [Group G] {ι : Type} {F : ι → Subgroup G}
  {p : ℕ} [Fact p.Prime]

theorem Reduced.nontrivial {π : Set ℕ} (h : Reduced π F) (i : ι)
    (hb : ¬ LocalPi π (⊤ : Subgroup G)) : F i ≠ ⊥ := by
  intro hi
  have he := sup_rest F i
  rw [hi,bot_sup_eq,h.full] at he
  exact hb (he ▸ h.small i)

theorem Reduced.pure (h : Reduced {p} F) {s : Set G} (hs : Seeded F s) :
    LocalPi {p} (⊤ : Subgroup G) := by
  by_contra hb
  have hex : ∃ i j k : ι, i ≠ j ∧ k ≠ i ∧ k ≠ j := by
    by_contra! hn
    apply hb
    apply h.of_le_two
    intro i j k hij
    exact or_iff_not_imp_left.mpr (hn i j k hij)
  obtain ⟨i,j,k,hij,hki,hkj⟩ := hex
  let t : Set G := s ∩ (rest F i : Set G)
  have htle : t ⊆ rest F i := Set.inter_subset_right
  have ht : t.Finite := hs.finite.inter_of_left _
  obtain ⟨hfin,hp⟩ := (localPi_singleton_iff p _).mp (h.small i) t ht htle
  have hab := (h.small k).mono (sup_le (le_rest (F := F) hki.symm) (le_rest hkj.symm))
  obtain ⟨a,ha,hne,hfix⟩ :=
    pure_orbit (F i) (F j) (rest F i) (rest F j) (Subgroup.closure t)
      ((Subgroup.closure_le _).mpr htle) hfin hp (h.nontrivial i hb) (h.disjoint i)
      (le_rest hij) (le_rest hij.symm)
      ((localPi_singleton_iff p _).mp hab) ((localPi_singleton_iff p _).mp (h.small j))
      (h.first i) (h.last j) (fun _ hu _ hv => h.fixed hij hu hv)
  apply hne
  apply h.central hs hij ha
  intro y hy
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (hs.pure hy)
  by_cases e : i = l
  · subst l
    exact h.ab i _ ha _ hl
  · exact h.fixed e ha hl (hfix _ (Subgroup.subset_closure ⟨hy,le_rest (Ne.symm e) hl⟩))

theorem localPi_prime [Fintype ι] (hf : Family {p} F) : LocalPi {p} (iSup F) := by
  suffices h : ∀ n : ℕ, Shorter.{u} {p} n from
    h _ G ι F (Nat.lt_succ_self _) hf
  intro n
  induction n with
  | zero =>
    intro D _ κ _ E hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro D _ κ _ E hn hE
    have hshort : Shorter.{u} {p} (Fintype.card κ) := by
      intro X _ η _ L hlt
      exact ih X η L (hlt.trans_le (Nat.le_of_lt_succ hn))
    exact hE.reduce hshort fun _ _ _ h _ hs => h.pure hs

end K914
