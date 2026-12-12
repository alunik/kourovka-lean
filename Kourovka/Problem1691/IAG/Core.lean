import IAG.Basic
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup
universe u
variable {X : Type u} {a b : Aut X} {S T : Set X} {w : FreeGroup X} {x : X}

theorem IA.mul (ha : IA a) (hb : IA b) : IA (a * b) :=
  fun w => (ha (b w)).trans (hb w)
theorem IA.inv (ha : IA a) : IA a⁻¹ := by
  intro w
  simpa using (ha (a⁻¹ w)).symm
theorem IA.conj (ha : IA a) (b : Aut X) : IA (b * a * b⁻¹) := by
  intro w
  have H := congrArg (Abelianization.map b.toMonoidHom) (ha (b⁻¹ w))
  change Abelianization.of (b (a (b⁻¹ w))) = Abelianization.of w
  simpa only [Abelianization.map_of, MulEquiv.coe_toMonoidHom, MulAut.apply_inv_self] using H
theorem ia_one : IA (1 : Aut X) := fun _ => rfl
theorem ia_of (ha : ∀ x, Abelianization.of (a (of x)) = Abelianization.of (of x)) : IA a := by
  have H : Abelianization.of.comp a.toMonoidHom = Abelianization.of :=
    FreeGroup.ext_hom _ _ ha
  exact DFunLike.congr_fun H

theorem gen (hx : x ∈ S) : of x ∈ span S := Subgroup.subset_closure ⟨x,hx,rfl⟩
theorem mono (h : S ⊆ T) : span S ≤ span T := Subgroup.closure_mono (Set.image_mono h)
theorem finite_span (w : FreeGroup X) : ∃ T : Set X, T.Finite ∧ w ∈ span T := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, one_mem _⟩
  | of x => exact ⟨{x}, Set.finite_singleton _, gen (Set.mem_singleton x)⟩
  | inv_of x _ => exact ⟨{x}, Set.finite_singleton _, inv_mem (gen (Set.mem_singleton x))⟩
  | mul u v hu hv =>
    obtain ⟨A, hA, h⟩ := hu
    obtain ⟨B, hB, k⟩ := hv
    exact ⟨A ∪ B, hA.union hB, mul_mem (mono Set.subset_union_left h)
      (mono Set.subset_union_right k)⟩
theorem finite_values (a : Aut X) (hf : S.Finite) : ∃ T : Set X, T.Finite ∧ ∀ x ∈ S, a (of x) ∈ span T := by
  choose T ht hu using fun x : X => finite_span (a (of x))
  exact ⟨⋃ x ∈ S, T x, hf.biUnion (fun i _ => ht i), fun i hi =>
    mono (Set.subset_biUnion_of_mem hi) (hu i)⟩

theorem on_span (f g : FreeGroup X →* FreeGroup X) (h : ∀ x ∈ S, f (of x) = g (of x)) (hw : w ∈ span S) : f w = g w := by
  have k : span S ≤ f.eqLocus g := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi)
  exact k hw
theorem Ag.word (h : Ag a b S) (hw : w ∈ span S) : a w = b w :=
  on_span a.toMonoidHom b.toMonoidHom h hw
theorem map_span (f : FreeGroup X →* FreeGroup X) (h : ∀ x ∈ S, f (of x) ∈ span T) (hw : w ∈ span S) : f w ∈ span T := by
  have k : span S ≤ (span T).comap f := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi)
  exact k hw
theorem Cl.word (ha : Cl a S) (hw : w ∈ span S) : a w ∈ span S :=
  map_span a.toMonoidHom (fun i hi => (ha i hi).1) hw
theorem Cl.inv (ha : Cl a S) : Cl a⁻¹ S := by
  intro i hi
  rw [inv_inv]
  exact (ha i hi).symm
theorem Cl.mul (ha : Cl a S) (hb : Cl b S) : Cl (a * b) S := by
  intro i hi
  rw [mul_inv_rev]
  exact ⟨ha.word (hb i hi).1, hb.inv.word (ha i hi).2⟩
theorem Cl.union (ha : Cl a S) (ht : Cl a T) : Cl a (S ∪ T) := by
  rintro i (h|h)
  · exact ⟨mono Set.subset_union_left (ha i h).1, mono Set.subset_union_left (ha i h).2⟩
  · exact ⟨mono Set.subset_union_right (ht i h).1, mono Set.subset_union_right (ht i h).2⟩
theorem Cl.ag (ha : Cl a S) (h : Ag b a S) : Cl b S := by
  intro i hi
  rw [h i hi]
  have q := h.word (ha i hi).2
  have he : b⁻¹ (of i) = a⁻¹ (of i) := b.injective (by rw [q]; simp)
  rw [he]
  exact ha i hi

@[simp] theorem ren_of (p : Equiv.Perm X) (x : X) : ren p (of x) = of (p x) := by
  change FreeGroup.map p (of x) = _
  simp
@[simp] theorem ren_inv_of (p : Equiv.Perm X) (x : X) : (ren p)⁻¹ (of x) = of (p.symm x) :=
  ren_of p.symm x
theorem ren_span (p : Equiv.Perm X) (hw : w ∈ span S) : ren p w ∈ span (p '' S) := by
  refine map_span (ren p).toMonoidHom ?_ hw
  intro i hi
  change ren p (of i) ∈ _
  rw [ren_of]
  exact gen ⟨i,hi,rfl⟩

theorem Cl.renamed (ha : Cl a S) (p : Equiv.Perm X) : Cl (ren p * a * (ren p)⁻¹) (p '' S) := by
  rintro _ ⟨i,h,rfl⟩
  simp only [mul_inv_rev, inv_inv, MulAut.mul_apply, ren_inv_of, Equiv.symm_apply_apply]
  exact ⟨ren_span p (ha i h).1, ren_span p (ha i h).2⟩
theorem Supp.renamed (ha : Supp a S) (p : Equiv.Perm X) : Supp (ren p * a * (ren p)⁻¹) (p '' S) := by
  refine ⟨ha.1.renamed p, ?_⟩
  intro i hi
  have hn : p.symm i ∉ S := fun h => hi ⟨_, h, p.apply_symm_apply _⟩
  simp only [MulAut.mul_apply, ren_inv_of, ha.2 _ hn, ren_of, Equiv.apply_symm_apply]
theorem Supp.inv (ha : Supp a S) : Supp a⁻¹ S :=
  ⟨ha.1.inv, fun i h => a.injective (by rw [MulAut.apply_inv_self, ha.2 i h])⟩
theorem Supp.mul (ha : Supp a S) (hb : Supp b S) : Supp (a * b) S :=
  ⟨ha.1.mul hb.1, fun i h => by rw [MulAut.mul_apply, hb.2 _ h, ha.2 _ h]⟩
theorem Supp.mono (ha : Supp a S) (h : S ⊆ T) : Supp a T := by
  refine ⟨?_, fun i hi => ha.2 i (mt (@h i) hi)⟩
  intro i hi
  by_cases hm : i ∈ S
  · exact ⟨IAG.mono h (ha.1 i hm).1, IAG.mono h (ha.1 i hm).2⟩
  · rw [ha.2 i hm, ha.inv.2 i hm]
    exact ⟨gen hi, gen hi⟩

theorem span_inter (hs : w ∈ span S) (ht : w ∈ span T) : w ∈ span (S ∩ T) := by
  classical
  let f := FreeGroup.lift (fun x => if x ∈ S then of x else (1 : FreeGroup X))
  have e : f w = w := on_span f (MonoidHom.id _) (fun x hx => by simp [f, hx]) hs
  rw [← e]
  refine map_span f ?_ ht
  intro x hx
  simp only [f, lift_apply_of]
  split
  · next h => exact gen ⟨h,hx⟩
  · exact one_mem _

theorem Cl.inter (ha : Cl a S) (ht : Cl a T) : Cl a (S ∩ T) :=
  fun i h => ⟨span_inter (ha i h.1).1 (ht i h.2).1, span_inter (ha i h.1).2 (ht i h.2).2⟩

open scoped Classical in
def cut (a : Aut X) (S : Set X) := FreeGroup.lift (fun x => if x ∈ S then a (of x) else of x)
theorem cut_in (a : Aut X) (hx : x ∈ S) : cut a S (of x) = a (of x) := by simp [cut,hx]
theorem cut_out (a : Aut X) (hx : x ∉ S) : cut a S (of x) = of x := by simp [cut,hx]
theorem cut_left (ha : Cl a S) : Function.LeftInverse (cut a⁻¹ S) (cut a S) := by
  have eq : (cut a⁻¹ S).comp (cut a S) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    change cut a⁻¹ S (cut a S (of i)) = of i
    by_cases h : i ∈ S
    · rw [cut_in a h, on_span _ (a⁻¹).toMonoidHom (fun _ hi => cut_in _ hi) (ha i h).1]
      exact MulAut.inv_apply_self _ a _
    · rw [cut_out a h, cut_out _ h]
  exact DFunLike.congr_fun eq

theorem restrictAut (ha : Cl a S) : ∃ b : Aut X, Supp b S ∧ Ag b a S ∧ (IA a → IA b) := by
  let b : Aut X := MulEquiv.ofBijective (cut a S) ⟨(cut_left ha).injective,
    Function.RightInverse.surjective (g := cut a⁻¹ S) (by
      have h := cut_left ha.inv
      rwa [inv_inv] at h)⟩
  have h : Ag b a S := fun i hi => cut_in a hi
  refine ⟨b, ⟨ha.ag h, fun _ hi => cut_out a hi⟩, h, fun ia => ia_of ?_⟩
  intro i
  by_cases hi : i ∈ S
  · rw [h i hi, ia]
  · change Abelianization.of (cut a S (of i)) = _
    rw [cut_out _ hi]
end IAG
