import K228.AlignProd

namespace K228
universe u
namespace Alignment

/-- Exchange two list products. Lists retain repeated conjugators. -/
private lemma rectangle {I Q : Type u} [CommMonoid Q] (l r : List I) (f : I → I → Q) :
    (l.map (fun i => (r.map (fun j => f i j)).prod)).prod =
    (r.map (fun j => (l.map (fun i => f i j)).prod)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.prod_map_mul, ih]

variable {G Q : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    [Group Q] [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q] {a : G}

attribute [local instance] upperLeft upperRight

lemma residue_pos {ha : 1 < a} {π : upper a →* Q}
    (mono : Monotone π) (ker : ∀ x, π x = 1 ↔ x.val ∈ lower ha)
    {l : List (Good a)} (hl : ident a ∈ l) {x : upper a} (hx : 1 < π x) :
    1 < π (prod l x) := by
  rw [prod, map_list_prod, List.map_map]
  have hm (g : Good a) (_ : g ∈ l) : 1 ≤ π (act g x) := by
    simpa using (act_mono mono ker g 1 x (by simpa using hx.le))
  have hp := List.prod_lt_prod (l := l) (fun _ => 1) (fun g => π (act g x)) hm
    ⟨ident a, hl, by simpa [act_id] using hx⟩
  rw [List.prod_map_one] at hp
  exact hp

lemma residue_swap {ha : 1 < a} {π : upper a →* Q} (mono : Monotone π)
    (ker : ∀ x, π x = 1 ↔ x.val ∈ lower ha) (hbase : 1 < π (base ha))
    (H : Arch Q) (l r : List (Good a)) :
    π (prod l (prod r (base ha))) = π (prod r (prod l (base ha))) := by
  let _ : CommGroup Q := { ‹Group Q› with mul_comm := H.comm }
  have swap (i j : Good a) : π (act i (act j (base ha))) = π (act j (act i (base ha))) :=
    le_antisymm (H.swap_le π _ _ (act_mono mono ker i) (act_mono mono ker j) hbase)
      (H.swap_le π _ _ (act_mono mono ker j) (act_mono mono ker i) hbase)
  simp only [prod, map_list_prod, List.map_map, Function.comp_def]
  rw [rectangle l r (fun i j => π (act i (act j (base ha))))]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  exact swap i j

end Alignment
open Alignment

/-- Align two nonempty products of conjugates at one strictly positive value
in a common convex jump. Only its lower subgroup is needed by the extension. -/
theorem align {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    {a u v : G} (ha : 1 < a) (hu : N a u) (hv : N a v) :
    ∃ (D : Subgroup G) (x y : G), Conv D ∧ N u x ∧ N v y ∧
      x ∈ Subgroup.normalizer (D : Set G) ∧ y ∈ Subgroup.normalizer (D : Set G) ∧
      1 < x ∧ x ∉ D ∧ x⁻¹ * y ∈ D := by
  obtain ⟨Q, iq, io, il, ir, π, mono, ker, hbase, H⟩ := jump ha
  obtain ⟨l, k, hl, hle⟩ := Alignment.normalize ha hu
  obtain ⟨r, j, hr, hre⟩ := Alignment.normalize ha hv
  let x := Alignment.prod r (Alignment.prod l (base ha))
  let y := Alignment.prod l (Alignment.prod r (base ha))
  have hx : 1 < π x := residue_pos mono ker hr (residue_pos mono ker hl hbase)
  have hxy : π x = π y := residue_swap mono ker hbase H r l
  refine ⟨lower ha, x.val, y.val, lower_conv ha, prod_N r hr _ k hle, prod_N l hl _ j hre,
    upper_normalizes ha x.property, upper_normalizes ha y.property, ?_, ?_, ?_⟩
  · by_contra! h
    exact hx.not_ge (by simpa using mono (show x ≤ 1 from h))
  · exact fun h => hx.ne' ((ker _).mpr h)
  · change (x⁻¹ * y).val ∈ lower ha
    rw [← ker, map_mul, map_inv, inv_mul_eq_one, hxy]

end K228
