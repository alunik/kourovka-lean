import K1352.Operation
import K1352.SCTest

namespace K1352.Forest
variable {I X : Type} {T : I → Theory} {F : Forest T X} {j : I}
variable [AddCommGroup X]

/-- Identify the first d+1 summands. Their contribution vanishes by the
    exponent identity, leaving the final generator. -/
private theorem diagonal_sum (F : Forest T X)
    (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)
    (d : ℕ) (hkill : ∀ x : X, (d+1) • x = 0) :
    F.sub (fun n => if n < d+1 then F.v 0 else F.v n)
      (F.sv (Finset.range (d+2))) = F.v (d+1) := by
  let l := F.sub (fun n => if n < d+1 then F.v 0 else F.v n)
  have h : ∑ n ∈ Finset.range (d+1), l (F.v n) = ∑ _n ∈ Finset.range (d+1), F.v 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [l, Finset.mem_range.mp hn]
  change l (F.sv (Finset.range (d+2))) = _
  have hl : Endo F.m l := F.endo_sub _
  rw [F.sum_map_sv hadd hl, Finset.sum_range_succ, h, Finset.sum_const,
    Finset.card_range, hkill, zero_add]
  simp [l]

/-- The natural operation extracted from the selected color satisfies the
    whole law. The comparison on the diagonal needs only singleton data
    and the rules at the full sum. -/
theorem Matching.operation (m : F.Matching F.beta j)
    (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)
    (d : ℕ) (hd : 0 < d) (hkill : ∀ x : X, (d+1) • x = 0) :
    ∃ op : ∀ {Y : Type}, Model (T j) Y → Y → Y → Y → Y,
      (∀ {Y : Type} (B : Model (T j) Y) (b : Y), Law (op B b) d) ∧
      ∀ {Y Z : Type} (B : Model (T j) Y) (C : Model (T j) Z) (l : Y → Z),
        Pres B C l → ∀ b x y, l (op B b x y) = op C (l b) (l x) (l y) := by
  obtain ⟨op,hop,naturality⟩ := m.get_op hadd
  refine ⟨@op,?_,@naturality⟩
  intro Y B b
  apply test_law _ _ hd
  intro a
  obtain ⟨f,hf,hf0,hval,rules⟩ := m.many hadd B b a
  have single (n : ℕ) : m.Rules b f (F.v n) := by
    simpa [sv] using rules {n} (Finset.singleton_nonempty n)
  refine ⟨fun A => f (F.sv A),?_,?_,?_⟩
  · intro n
    simp [sv,hval]
  · intro A D ha hd' disj
    have add : F.sv (A ∪ D) = F.sv A + F.sv D := Finset.sum_union disj
    have both := rules (A ∪ D) (ha.mono Finset.subset_union_left)
    change f (F.sv (A ∪ D)) = op B b (f (F.sv A)) (f (F.sv D))
    rw [add] at both ⊢
    exact (hop B b f hf hf0 _ _ (rules _ ha) (rules _ hd') both).symm
  · intro same
    let l := F.sub (fun n => if n < d+1 then F.v 0 else F.v n)
    have hl : Endo F.m l := F.endo_sub _
    have full : l (F.sv (Finset.range (d+2))) = F.v (d+1) := diagonal_sum F hadd d hkill
    have size : 1 < (Finset.range (d+2)).card := by rw [Finset.card_range]; omega
    have ne : (Finset.range (d+2)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
    have eq : f (F.sv (Finset.range (d+2))) = (f ∘ l) (F.sv (Finset.range (d+2))) := by
      refine m.unique_sum hadd size hf (hf.comp (hl j)) hf0 (hf0.pull hl)
        (fun n _ => single n) ?_ (rules _ ne) ?_ ?_
      · intro n _
        apply Matching.Rules.pull hl
        simp only [l,F.sub_v]
        split <;> exact single _
      · apply Matching.Rules.pull hl
        rw [full]
        exact single _
      · intro n _
        simp only [Function.comp_apply,l,F.sub_v,hval]
        split
        · rename_i hn
          exact (same n hn).trans (hval 0).symm
        · exact (hval n).symm
    change f (F.sv (Finset.range (d+2))) = a (d+1)
    rw [eq,Function.comp_apply,full,hval]

end K1352.Forest
