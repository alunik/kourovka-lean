import K814.Align
import K814.JoinFlags
import K814.Merge
import K814.TriNil
import K814.Affine

/-!
# Amalgamation by a common triangular action

The actions agree on the integral lattice, hence agree as permutations
over the rationals. Their images generate a finitely generated group
whose series respects both given series.
-/
namespace K814

private theorem tri_join {n : ℕ} (P Q : Subgroup (Equiv.Perm Vec))
    (hp : ∀ x ∈ P, Tri x n) (hq : ∀ x ∈ Q, Tri x n) : ∀ x ∈ P ⊔ Q, Tri x n := by
  let T : Subgroup (Equiv.Perm Vec) := {
    carrier := {x | Tri x n ∧ Tri (⇑x⁻¹) n}
    one_mem' := ⟨hp _ P.one_mem, hp _ (P.inv_mem P.one_mem)⟩
    mul_mem' := by
      intro x y hx hy
      change Tri (⇑(x*y)) n ∧ Tri (⇑(x*y)⁻¹) n
      rw [mul_inv_rev]
      exact ⟨hx.1.comp hy.1, hy.2.comp hx.2⟩
    inv_mem' := by
      intro x hx
      change Tri (⇑x⁻¹) n ∧ Tri (⇑(x⁻¹)⁻¹) n
      rw [inv_inv]
      exact ⟨hx.2, hx.1⟩ }
  have le : P ⊔ Q ≤ T :=
    sup_le (fun x hx => ⟨hp x hx, hp _ (P.inv_mem hx)⟩)
      (fun x hx => ⟨hq x hx, hq _ (Q.inv_mem hx)⟩)
  exact fun _ hx => (le hx).1

theorem join_actions (act : CommonAction)
    (models : ∀ {G : Type} [Group G] [Group.FG G], LN G →
      ∀ {r : G → G → Prop}, ISeries r → ∀ {n : ℕ} {w : G → ℕ},
      Indexing r n w → Nonempty (Chart w)) : FiniteAmalgam := by
  intro A U V _ _ _ _ _ _ hU hV s t hs ht i j hi hj agree
  obtain ⟨n,u,v,hu,hv,shared⟩ := align hU hV hs ht i j hi hj agree
  let w (x : A) := u (i x)
  have ha := hs.pull i hi
  have hw : Indexing (fun x y => s (i x) (i y)) n w := by
    refine ⟨fun x y => hu.level _ _, fun x => hu.bounded _, ?_⟩
    intro x
    refine (hu.zero _).trans ⟨fun hx => hi (hx.trans (map_one i).symm), ?_⟩
    rintro rfl
    exact map_one i
  obtain ⟨B⟩ := models (hU.of_injective i hi) ha hw
  obtain ⟨C⟩ := models hU hs hu
  obtain ⟨D⟩ := models hV ht hv
  obtain ⟨ρ,hρ,eρ⟩ := act ha hs hw hu B C i (fun _ => rfl)
  obtain ⟨τ,hτ,eτ⟩ := act ha ht hw hv B D j (fun a => (shared a).symm)
  have same (a : A) : ρ (i a) = τ (j a) := by
    have eq := Tri.ext (hρ.1 (i a)) (hτ.1 (j a))
      (fun z => (eρ a z).trans (eτ a z).symm)
    exact Equiv.Perm.ext (congrFun eq)
  let W := ρ.range ⊔ τ.range
  have pfg : ρ.range.FG := Group.fg_of_surjective ρ.rangeRestrict_surjective
  have qfg : τ.range.FG := Group.fg_of_surjective τ.rangeRestrict_surjective
  have wfg : Group.FG W := pfg.sup qfg
  have all : ∀ x ∈ W, Tri x n := by
    apply tri_join
    · rintro _ ⟨x, rfl⟩
      exact hρ.1 x
    · rintro _ ⟨x, rfl⟩
      exact hτ.1 x
  have tri (x : W) : Tri x.val n := all x.val x.property
  have hW := tri_ln W tri
  obtain ⟨r,hr,layers⟩ := layer hW W.subtype W.subtype_injective n tri
  let f := ρ.codRestrict W (fun x => Subgroup.mem_sup_left ⟨x,rfl⟩)
  let g := τ.codRestrict W (fun x => Subgroup.mem_sup_right ⟨x,rfl⟩)
  obtain ⟨hf,fs⟩ := ranked_induced hs hu f W.subtype hρ hr layers
  obtain ⟨hg,gt⟩ := ranked_induced ht hv g W.subtype hτ hr layers
  exact ⟨W, inferInstance, wfg, r, f, g, hW, hr, hf, hg, fun x => Subtype.ext (same x), fs, gt⟩

end K814
