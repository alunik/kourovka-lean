import K1828.Words
import K1828.Leading
import K1828.Tuples

set_option autoImplicit false
namespace K1828

private theorem self_mem (X : FG) : X ∈ form X := fun _ _ h => h

private theorem generated (A : FG) : IsFormation (form A) where
  quot := by
    intro X Y hX p hp C hC hA
    exact hC.quot (hX C hC hA) p hp
  subdirect := by
    intro X Y Z hX hY p q hp hq hin C hC hA
    exact hC.subdirect (hX C hC hA) (hY C hC hA) p q hp hq hin

private theorem extend {C : Set FG} (hc : IsFormation C) (X : C)
    (h : ¬ ∃ H, C = form H) : ∃ Y : C, form X.val < form Y.val := by
  have hn : ¬ C ⊆ form X.val :=
    fun he => h ⟨X.val, Set.Subset.antisymm he (fun _ hz => hz C hc X.property)⟩
  obtain ⟨Z, hZ, hz⟩ := Set.not_subset.mp hn
  let Y := FG.mk (X.val × Z)
  let p : Y →* X.val := MonoidHom.fst _ _
  let q : Y →* Z := MonoidHom.snd _ _
  have hp : Function.Surjective p := fun x => ⟨(x, 1), rfl⟩
  have hq : Function.Surjective q := fun z => ⟨(1, z), rfl⟩
  have hY : Y ∈ C := hc.subdirect X.property hZ p q hp hq (fun _ _ hxy => hxy)
  refine ⟨⟨Y, hY⟩, lt_of_le_not_ge ?_ ?_⟩
  · exact fun _ ha => ha (form Y) (generated Y) ((generated Y).quot (self_mem Y) p hp)
  · exact fun he => hz (he ((generated Y).quot (self_mem Y) q hq))

/-- No infinite strictly increasing chain of ordinary subformations among finite models of the identities of G.
Each step loses a leading value. The same value cannot be lost twice at comparable tuples. -/
theorem noChain (G : FG) (D : ℕ → Set FG)
    (hF : ∀ i, IsFormation (D i)) (hne : ∀ i, (D i).Nonempty)
    (hle : ∀ i, D i ⊆ models G) (hs : StrictMono D) : False := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let : LinearOrder G := LinearOrder.lift' e e.injective
  have dropAt (i : ℕ) : ∃ n, K G (D (i+1)) n < K G (D i) n := by
    have lt := hs (Nat.lt_succ_self i)
    by_contra h
    apply lt.not_ge
    apply detect G (hF i) (hne i) (hle (i+1))
    intro n
    by_contra hnot
    exact h ⟨n, lt_of_le_not_ge (K_anti G lt.le n) hnot⟩
  choose n hn using dropAt
  choose a f hf hpre hlost using fun i => leadingLex (hn i)
  obtain ⟨i,j,hij,ht,σ,hσ,ha,hlex⟩ := goodPair n a (fun i => f i (a i))
  have hsub : D (i+1) ⊆ D j := hs.monotone (Nat.succ_le_of_lt hij)
  have hmem := K_anti G hsub (n i) (K_subst G (D j) σ hσ (hf j))
  apply hlost i _ hmem (fun c hc => hpre j _ (hlex c hc))
  rw [ha]
  exact ht.symm

/-- A nonempty ordinary formation of finite models of the identities of G has one generator. -/
theorem single_of_identities (G : FG) (C : Set FG) (hC : IsFormation C) (hsub : C ⊆ models G) :
    (∃ H : FG, C = form H) ↔ C.Nonempty := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H, self_mem H⟩
  · intro hne
    by_contra h
    choose step hstep using fun X : C => extend hC X h
    obtain ⟨X, hX⟩ := hne
    let A : ℕ → C := Nat.rec ⟨X, hX⟩ (fun _ Y => step Y)
    let D := fun i => form (A i).val
    have hs : StrictMono D := strictMono_nat_of_lt_succ (fun i => hstep (A i))
    exact noChain G D (fun _ => generated _) (fun i => ⟨_, self_mem (A i).val⟩)
      (fun i _ hx => hsub (hx C hC (A i).property)) hs

/-- Burichenko's question, with the empty formation allowed. -/
theorem kourovka_18_28 (G : FG) (C : Set FG) (hC : IsFormation C) (hsub : C ⊆ form G) :
    (∃ H : FG, C = form H) ↔ C.Nonempty :=
  single_of_identities G C hC (hsub.trans (form_models G))

end K1828
