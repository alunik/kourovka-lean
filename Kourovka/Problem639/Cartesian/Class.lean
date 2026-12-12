import Cartesian.Basic
import Mathlib.SetTheory.Ordinal.Family

set_option autoImplicit false
universe u
namespace Cartesian

variable {G H : Type u} [Group G] [Group H]

/- A set of pairs of ready pieces admits one common strict ordinal bound.
The indexing type uses the coordinates of the chosen pieces, rather than
the type of all possible derivations. -/
private theorem built_of_covers
    (h : ∀ x : G, ∃ p : Piece G × Piece G,
      Ready p.1.source ∧ Ready p.2.source ∧ Cover x p.1 p.2) : Built G := by
  let L (x : G) := (Classical.choose (h x)).1
  let R (x : G) := (Classical.choose (h x)).2
  have hp (x : G) : Ready (L x).source ∧ Ready (R x).source ∧ Cover x (L x) (R x) :=
    Classical.choose_spec (h x)
  let I := (Σ x : G, (L x).source.ι) ⊕ (Σ x : G, (R x).source.ι)
  let r : I → Ordinal.{u} := Sum.elim
    (fun t => (L t.1).source.rank t.2) (fun t => (R t.1).source.rank t.2)
  refine ⟨⨆ i : I, r i + 1, Ranked.build L R (fun x => (hp x).2.2) ?_ ?_
    (fun x => (hp x).1) (fun x => (hp x).2.1)⟩
  · exact fun x i => Ordinal.lt_iSup_add_one r (.inl ⟨x, i⟩)
  · exact fun x i => Ordinal.lt_iSup_add_one r (.inr ⟨x, i⟩)

/-- An abelian group needs no lower groups in its construction. -/
theorem abelian_built (h : Abelian G) : Built G := by
  let A : Family.{u} :=
    ⟨PEmpty.{u+1}, fun _ => G, fun _ => inferInstance, fun _ => 0⟩
  let P : Piece G := ⟨A, ⊤, inferInstance, 1, by rw [MonoidHom.range_one]; infer_instance⟩
  have hp : Ready P.source := fun i => PEmpty.elim i
  refine built_of_covers fun x => ⟨(P, P), hp, hp, x, Subgroup.mem_center_iff.mpr
    (fun y => h y x), 1, P.q.range.one_mem, 1, P.q.range.one_mem, ?_⟩
  simp

private theorem built_of_piece {A : Family.{u}} (ha : Ready A)
    {C : Subgroup A.total} (hc : C.Normal) (q : C →* G) (hq : Function.Surjective q) :
    Built G := by
  have hr := MonoidHom.range_eq_top.mpr hq
  let P : Piece G := ⟨A, C, hc, q, by rw [hr]; infer_instance⟩
  refine built_of_covers fun x => ⟨(P, P), ha, ha, 1, (Subgroup.center G).one_mem,
    x, ?_, 1, P.q.range.one_mem, ?_⟩
  · exact MonoidHom.mem_range.mpr (hq x)
  · simp

/-- A one-factor product, with its coordinate projection. -/
private theorem single_source (h : Built G) :
    ∃ A : Family.{u}, Ready A ∧ ∃ p : A.total →* G, Function.Surjective p := by
  obtain ⟨r, hr⟩ := h
  let A : Family.{u} :=
    ⟨PUnit.{u+1}, fun _ => G, fun _ => inferInstance, fun _ => r⟩
  let p : A.total →* G := Pi.evalMonoidHom A.G PUnit.unit
  exact ⟨A, fun _ => hr, p, fun g => ⟨fun _ => g, rfl⟩⟩

private theorem built_image (f : G →* H) (hf : Function.Surjective f) (h : Built G) :
    Built H := by
  obtain ⟨A, ha, p, hp⟩ := single_source h
  apply built_of_piece ha (C := ⊤) inferInstance ((f.comp p).comp (⊤ : Subgroup A.total).subtype)
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨z, rfl⟩ := hp x
  exact ⟨⟨z, Subgroup.mem_top _⟩, rfl⟩

private theorem built_normal (N : Subgroup G) (hn : N.Normal) (h : Built G) :
    Built N := by
  obtain ⟨A, ha, p, hp⟩ := single_source h
  let C := N.comap p
  let f : C →* N := (p.comp C.subtype).codRestrict N (fun x => x.property)
  apply built_of_piece ha (C := C) (Subgroup.normal_comap p) f
  intro y
  obtain ⟨x, hx⟩ := hp y
  exact ⟨⟨x, show p x ∈ N from hx.symm ▸ y.property⟩, Subtype.ext hx⟩

theorem products_built : Products (Built.{u}) := by
  intro I D _ h
  let A : Family.{u} :=
    ⟨I, D, fun i => inferInstance, fun i => Classical.choose (h i)⟩
  have ha : Ready A := fun i => Classical.choose_spec (h i)
  apply built_of_piece ha (C := ⊤) inferInstance (⊤ : Subgroup A.total).subtype
  exact fun x => ⟨⟨x, Subgroup.mem_top _⟩, rfl⟩

/-- Realize a map with normal image by a ready piece of that same image. -/
private theorem image_piece (h : Built G) (f : G →* H) (hn : f.range.Normal) :
    ∃ P : Piece H, Ready P.source ∧ P.q.range = f.range := by
  obtain ⟨A, ha, p, hp⟩ := single_source h
  let q := (f.comp p).comp (⊤ : Subgroup A.total).subtype
  have he : q.range = f.range := by
    simp only [q, MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hp]
  exact ⟨⟨A, ⊤, inferInstance, q, he.symm ▸ hn⟩, ha, he⟩

private theorem built_sup (N M : Subgroup G) (hn : N.Normal) (hm : M.Normal)
    (hN : Built N) (hM : Built M) : Built (N ⊔ M : Subgroup G) := by
  let K := N ⊔ M
  have h1 : N ≤ K := le_sup_left
  have h2 : M ≤ K := le_sup_right
  obtain ⟨L, hl, el⟩ := image_piece hN (Subgroup.inclusion h1)
    (by rw [Subgroup.inclusion_range]; exact hn.subgroupOf K)
  obtain ⟨R, hr, er⟩ := image_piece hM (Subgroup.inclusion h2)
    (by rw [Subgroup.inclusion_range]; exact hm.subgroupOf K)
  rw [Subgroup.inclusion_range] at el er
  apply built_of_covers
  intro x
  obtain ⟨a, ha, b, hb, e⟩ := Subgroup.mem_sup_of_normal_right.mp x.property
  refine ⟨(L, R), hl, hr, 1, (Subgroup.center K).one_mem,
    ⟨a, h1 ha⟩, ?_, ⟨b, h2 hb⟩, ?_, ?_⟩
  · rw [el]
    exact ha
  · rw [er]
    exact hb
  · rw [one_mul]
    exact Subtype.ext e.symm

/-- Every element of the join already belongs to one normal built subgroup.
Closure under pairwise joins handles multiplication in this union. -/
private theorem built_join (h : Generates Built G) : Built G := by
  let U : Subgroup G :=
    { carrier := {x | ∃ N : Subgroup G, N.Normal ∧ Built N ∧ x ∈ N}
      one_mem' := ⟨⊥, inferInstance, abelian_built (fun _ _ => Subsingleton.elim _ _),
        Subgroup.one_mem _⟩
      mul_mem' := by
        rintro a b ⟨N, hn, hN, ha⟩ ⟨M, hm, hM, hb⟩
        exact ⟨N ⊔ M, inferInstance, built_sup N M hn hm hN hM, Subgroup.mul_mem_sup ha hb⟩
      inv_mem' := by
        rintro a ⟨N, hn, hN, ha⟩
        exact ⟨N, hn, hN, N.inv_mem ha⟩ }
  have hU : U = ⊤ := h U fun N hn hN _ hx => ⟨N, hn, hN, hx⟩
  apply built_of_covers
  intro x
  have hx : x ∈ U := hU.symm ▸ Subgroup.mem_top x
  obtain ⟨N, hn, hN, hxN⟩ := hx
  obtain ⟨P, hp, he⟩ := image_piece hN N.subtype (by rw [N.range_subtype]; exact hn)
  rw [N.range_subtype] at he
  refine ⟨(P, P), hp, hp, 1, (Subgroup.center G).one_mem, x, ?_, 1, P.q.range.one_mem, ?_⟩
  · rw [he]
    exact hxN
  · simp

theorem radical_built : Radical (Built.{u}) where
  image := built_image
  normal := built_normal
  join := built_join

end Cartesian
