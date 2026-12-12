import K1252.Path

/-!
The finite edge bound applies to a spanning tree in an infinite orbit.
Only connectedness of the selected edges is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set
namespace K1252.Path

variable {ι : Type} {d : ι → ℝ → ℝ} {t : ℝ}

theorem Generic.card_bound {V E : Type} [Fintype V] [Fintype E]
    {src dst : E → V} {lab : E → ι}
    (h : Generic d) {x : V → ℝ} (hx : Function.Injective x)
    (ht : t ≠ 0) (fold : Function.Injective (fun e => (lab e, src e)))
    (hedges : ∀ e, x (src e) + t * d (lab e) (x (src e)) = x (dst e)) :
    Fintype.card E ≤ Fintype.card V + 1 := by
  let v := Fintype.equivFin V
  let e := (Fintype.equivFin E).symm
  apply h.edge_bound (x := x ∘ v.symm) (src := v ∘ src ∘ e)
    (dst := v ∘ dst ∘ e) (lab := lab ∘ e) (hx.comp v.symm.injective) ht
  · intro i j hij
    apply e.injective
    apply fold
    have hs := congrArg Prod.fst hij
    have ht' := congrArg Prod.snd hij
    exact Prod.ext hs (v.injective ht')
  · intro i
    simpa [Function.comp_def] using hedges (e i)

variable {D : Type} {p : D} {dst : D × ι → D} {P : D × ι → Prop}

private def Cover (p : D) (dst : D × ι → D) (P : D × ι → Prop)
    (V : Finset D) (E : Finset (D × ι)) : Prop :=
  p ∈ V ∧ V.card ≤ E.card + 1 ∧ (∀ e ∈ E, P e ∧ e.1 ∈ V ∧ dst e ∈ V)

private def ExtendsTo (p : D) (dst : D × ι → D) (P : D × ι → Prop) (v : D) : Prop :=
  ∀ V E, Cover p dst P V E →
    ∃ V' E', Cover p dst P V' E' ∧ V ⊆ V' ∧ v ∈ V'

private theorem extend_edge {e : D × ι} (he : P e) {v w : D}
    (heq : (e.1 = v ∧ dst e = w) ∨ (e.1 = w ∧ dst e = v))
    (h : ExtendsTo p dst P v) : ExtendsTo p dst P w := by
  classical
  intro V E hVE
  obtain ⟨U,F,hUF,hVU,hv⟩ := h V E hVE
  by_cases hw : w ∈ U
  · exact ⟨U,F,hUF,hVU,hw⟩
  have hn : e ∉ F := by
    intro heF
    obtain ⟨_,hs,hd⟩ := hUF.2.2 e heF
    rcases heq with h'|h'
    · exact hw (h'.2 ▸ hd)
    · exact hw (h'.1 ▸ hs)
  refine ⟨insert w U, insert e F, ?_, hVU.trans (Finset.subset_insert _ _),
    Finset.mem_insert_self _ _⟩
  refine ⟨Finset.mem_insert_of_mem hUF.1, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hw, Finset.card_insert_of_notMem hn]
    exact Nat.succ_le_succ hUF.2.1
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · rcases heq with h'|h' <;> simp [he,h'.1,h'.2,hv]
    · obtain ⟨hP,hs,hd⟩ := hUF.2.2 f hf
      exact ⟨hP,Finset.mem_insert_of_mem hs,Finset.mem_insert_of_mem hd⟩

private theorem finite_cover
    (hc : ∀ Q : D → Prop, Q p → (∀ e : D × ι, P e → (Q e.1 ↔ Q (dst e))) → ∀ v, Q v)
    (s : Finset D) : ∃ V E, Cover p dst P V E ∧ s ⊆ V := by
  classical
  have ha : ∀ v, ExtendsTo p dst P v := by
    refine hc _ ?_ ?_
    · intro V E h
      exact ⟨V,E,h,Finset.Subset.refl _,h.1⟩
    · intro e he
      exact ⟨extend_edge he (Or.inl ⟨rfl,rfl⟩), extend_edge he (Or.inr ⟨rfl,rfl⟩)⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨{p},∅,by simp [Cover],Finset.empty_subset _⟩
  | @insert v s _ ih =>
    obtain ⟨V,E,hVE,hs⟩ := ih
    obtain ⟨U,F,hUF,hVU,hv⟩ := ha v V E hVE
    exact ⟨U,F,hUF,Finset.insert_subset hv (hs.trans hVU)⟩

theorem Generic.cotree_finset
    (h : Generic d) {x : D → ℝ} (hx : Function.Injective x) (ht : t ≠ 0)
    (he : ∀ e : D × ι, x e.1 + t * d e.2 (x e.1) = x (dst e))
    (hc : ∀ Q : D → Prop, Q p → (∀ e : D × ι, P e → (Q e.1 ↔ Q (dst e))) → ∀ v, Q v)
    (S : Finset (D × ι)) (hS : ∀ e ∈ S, ¬P e) : S.card ≤ 2 := by
  classical
  obtain ⟨V,E,hVE,hsub⟩ := finite_cover hc (S.image Prod.fst ∪ S.image dst)
  have hall : ∀ e ∈ E ∪ S, e.1 ∈ V ∧ dst e ∈ V := by
    intro e he'
    rcases Finset.mem_union.mp he' with hm|hm
    · exact (hVE.2.2 _ hm).2
    · exact ⟨hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)),
        hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))⟩
  let src' : ↥(E ∪ S) → ↥V := fun e => ⟨e.val.1, (hall _ e.property).1⟩
  let dst' : ↥(E ∪ S) → ↥V := fun e => ⟨dst e.val, (hall _ e.property).2⟩
  let lab' : ↥(E ∪ S) → ι := fun e => e.val.2
  have hfold : Function.Injective (fun e => (lab' e, src' e)) := by
    intro a b hab
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.2.val) hab) (congrArg Prod.fst hab)
  have hcard := h.card_bound (src := src') (dst := dst') (lab := lab')
    (x := fun v : ↥V => x v.val) (hx.comp Subtype.val_injective) ht hfold
    (fun e => he e.val)
  have hdis : Disjoint E S := Finset.disjoint_left.mpr fun e he' hs =>
    hS e hs (hVE.2.2 e he').1
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_union_of_disjoint hdis] at hcard
  have := hVE.2.1
  omega

theorem Generic.cotree_bound
    (h : Generic d) {x : D → ℝ} (hx : Function.Injective x) (ht : t ≠ 0)
    (he : ∀ e : D × ι, x e.1 + t * d e.2 (x e.1) = x (dst e))
    (hc : ∀ Q : D → Prop, Q p → (∀ e : D × ι, P e → (Q e.1 ↔ Q (dst e))) → ∀ v, Q v) :
    {e | ¬P e}.Finite ∧ {e | ¬P e}.ncard ≤ 2 := by
  classical
  have hall : ∀ S : Set (D × ι), S ⊆ {e | ¬P e} → S.Finite → S.ncard ≤ 2 := by
    intro S hs hf
    rw [Set.ncard_eq_toFinset_card S hf]
    exact h.cotree_finset hx ht he hc hf.toFinset
      (fun e he' => hs (hf.mem_toFinset.mp he'))
  have hf : {e | ¬P e}.Finite := by
    by_contra hn
    obtain ⟨S,hs,hf,h3⟩ := Set.Infinite.exists_subset_ncard_eq hn 3
    have := hall S hs hf
    omega
  exact ⟨hf,hall _ (Set.Subset.refl _) hf⟩

end K1252.Path

