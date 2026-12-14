import K516.Paths

/-!
For a fixed finite presentation, represent group elements by arbitrary words.
A certificate that a word is in the kernel is a finite list of signed conjugates
of defining relators. The only equality test on words is in the free group.
-/

noncomputable section
namespace K516
namespace Effective

open FreeGroup Encodable
variable {n m : ℕ}

private abbrev Word (n : ℕ) := List (Fin n × Bool)

private theorem prim_invRev : Primrec (invRev : Word n → Word n) := by
  open Primrec in
    exact list_reverse.comp (list_map (g := fun _ (x : Fin n × Bool) => (x.1,!x.2))
      Primrec.id ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))).to₂)

/-- This is the pop-or-push operation used by FreeGroup.reduce. -/
private def cancel (x : Fin n × Bool) (w : Word n) : Word n :=
  List.casesOn w [x] fun y t =>
    if x.1 = y.1 ∧ x.2 = !y.2 then t else x :: y :: t

private theorem prim_cancel : Primrec₂ (cancel (n := n)) := by
  open Primrec in
    refine list_casesOn (h := fun (a : (Fin n × Bool) × Word n)
        (b : (Fin n × Bool) × Word n) =>
      if a.1.1 = b.1.1 ∧ a.1.2 = !b.1.2 then b.2 else a.1 :: b.1 :: b.2)
      snd (list_cons.comp fst (const [])) ?_
    exact (Primrec.ite
      ((Primrec.eq.comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd))).and
        (Primrec.eq.comp (snd.comp (fst.comp fst)) (Primrec.not.comp (snd.comp (fst.comp snd)))))
      (snd.comp snd)
      (list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd) (snd.comp snd)))).to₂

private theorem prim_reduce : Primrec (reduce : Word n → Word n) := by
  open Primrec in
    exact list_rec (h := fun _ x => cancel (n := n) x.1 x.2.2) Primrec.id (const [])
      (prim_cancel.comp (fst.comp snd) (snd.comp (snd.comp snd))).to₂

private abbrev Term (n m : ℕ) := Word n × Fin m × Bool

private def factor (r : Fin m → FreeGroup (Fin n)) (x : Term n m) : Word n :=
  let t := x.1 ++ (r x.2.1).toWord ++ invRev x.1
  if x.2.2 then t else invRev t

private def proofWord (r : Fin m → FreeGroup (Fin n)) (l : List (Term n m)) : Word n :=
  (l.map (factor r)).flatten

variable (r : Fin m → FreeGroup (Fin n))

private theorem prim_factor : Primrec (factor r) := by
  have hw : Primrec fun x : Term n m => x.1 ++ (r x.2.1).toWord ++ invRev x.1 := by
    open Primrec in
      exact list_append.comp (list_append.comp fst
        ((dom_finite fun i => (r i).toWord).comp (fst.comp snd))) (prim_invRev.comp fst)
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
    hw (prim_invRev.comp hw)

private theorem prim_proofWord : Primrec (proofWord r) :=
  Primrec.list_flatten.comp (Primrec.list_map (g := fun _ => factor r) Primrec.id
    ((prim_factor r).comp Primrec.snd).to₂)

private theorem factor_mk (x : Term n m) :
    FreeGroup.mk (factor r x) =
      if x.2.2 then FreeGroup.mk x.1 * r x.2.1 * (FreeGroup.mk x.1)⁻¹
      else (FreeGroup.mk x.1 * r x.2.1 * (FreeGroup.mk x.1)⁻¹)⁻¹ := by
  unfold factor
  split <;> simp only [← inv_mk, ← mul_mk, mk_toWord]

private theorem proofWord_mem (l : List (Term n m)) :
    FreeGroup.mk (proofWord r l) ∈ Subgroup.normalClosure (Set.range r) := by
  induction l with
  | nil => exact (Subgroup.normalClosure (Set.range r)).one_mem
  | cons x xs ih =>
    have hx : FreeGroup.mk x.1 * r x.2.1 * (FreeGroup.mk x.1)⁻¹ ∈ Subgroup.normalClosure (Set.range r) :=
      Subgroup.conjugatesOfSet_subset_normalClosure (Group.mem_conjugatesOfSet_iff.mpr
        ⟨_, ⟨x.2.1,rfl⟩, isConj_iff.mpr ⟨FreeGroup.mk x.1,rfl⟩⟩)
    change FreeGroup.mk (factor r x) * FreeGroup.mk (proofWord r xs) ∈ _
    apply Subgroup.mul_mem _ _ ih
    rw [factor_mk]
    split
    · exact hx
    · exact Subgroup.inv_mem _ hx

private theorem proofWord_complete {g : FreeGroup (Fin n)}
    (hg : g ∈ Subgroup.normalClosure (Set.range r)) :
    ∃ l, FreeGroup.mk (proofWord r l) = g := by
  let P (x : FreeGroup (Fin n)) := ∃ l, FreeGroup.mk (proofWord r l) = x
  have prod {x y} (hx : P x) (hy : P y) : P (x*y) := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a ++ b, by simp [proofWord]⟩
  suffices P g ∧ P g⁻¹ from this.1
  refine Subgroup.closure_induction (k := Group.conjugatesOfSet (Set.range r))
    (p := fun x _ => P x ∧ P x⁻¹) ?_ ?_ ?_ ?_ hg
  · intro x hx
    obtain ⟨_,⟨i,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c,rfl⟩ := isConj_iff.mp hc
    have one (b : Bool) : FreeGroup.mk (proofWord r [(c.toWord,i,b)]) = FreeGroup.mk (factor r (c.toWord,i,b)) := by
      simp [proofWord]
    exact ⟨⟨[(c.toWord,i,true)], by rw [one,factor_mk]; simp [mk_toWord,-inv_mk]⟩,
      ⟨[(c.toWord,i,false)], by rw [one,factor_mk]; simp [mk_toWord,-inv_mk]⟩⟩
  · exact ⟨⟨[],rfl⟩, by rw [inv_one]; exact ⟨[],rfl⟩⟩
  · intro x y _ _ hx hy
    exact ⟨prod hx.1 hy.1, by rw [mul_inv_rev]; exact prod hy.2 hx.2⟩
  · intro x _ hx
    exact ⟨hx.2,by rw [inv_inv]; exact hx.1⟩

private theorem nc_re :
    REPred fun w : Word n => FreeGroup.mk w ∈ Subgroup.normalClosure (Set.range r) := by
  have ok : PrimrecPred fun t : Word n × List (Term n m) =>
      reduce (proofWord r t.2) = reduce t.1 :=
    Primrec.eq.comp (prim_reduce.comp ((prim_proofWord r).comp Primrec.snd))
      (prim_reduce.comp Primrec.fst)
  refine (re_prim_exists (p := fun w l => reduce (proofWord r l) = reduce w) ok).of_eq ?_
  intro w
  constructor
  · rintro ⟨l,hl⟩
    rw [← reduce.exact hl]
    exact proofWord_mem r l
  · intro hw
    obtain ⟨l,hl⟩ := proofWord_complete r hw
    exact ⟨l,reduce.sound hl⟩

/-- Unused codes represent the empty word. -/
private def word (n k : ℕ) : Word n :=
  (Encodable.decode (α := Word n) k).getD []

private theorem word_p : Primrec (word n) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private theorem word_encode (w : Word n) : word n (encode w) = w := by
  simp [word,encodek]

private theorem of_presentation {H : Type} [Group H] (φ : FreeGroup (Fin n) →* H)
    (hφ : Function.Surjective φ) (hker : Subgroup.normalClosure (Set.range r) = φ.ker) :
    Nonempty (Effective H) := by
  let D (a : ℕ) := φ (FreeGroup.mk (word n a))
  let M (a b : ℕ) := encode (word n a ++ word n b)
  let I (a : ℕ) := encode (invRev (word n a))
  have hm : Primrec₂ M :=
    Primrec.encode.comp (Primrec.list_append.comp (word_p.comp Primrec.fst)
      (word_p.comp Primrec.snd))
  have hi : Primrec I := Primrec.encode.comp (prim_invRev.comp word_p)
  refine ⟨⟨D,?_,M,hm.to_comp,?_,I,hi.to_comp,?_,?_,hm,hi⟩⟩
  · intro y
    obtain ⟨x,rfl⟩ := hφ y
    exact ⟨encode x.toWord,by simp [D,word_encode,mk_toWord]⟩
  · intro a b
    simp only [D,M,word_encode,← mul_mk,_root_.map_mul]
  · intro a
    simp only [D,I,word_encode,← inv_mk,_root_.map_inv]
  · let diff (x : ℕ × ℕ) := word n x.1 ++ invRev (word n x.2)
    have hd : Primrec diff := Primrec.list_append.comp (word_p.comp Primrec.fst)
      (prim_invRev.comp (word_p.comp Primrec.snd))
    refine (re_comp (f := diff) (nc_re r) hd.to_comp).of_eq ?_
    intro x
    simp only [diff,hker,MonoidHom.mem_ker,← mul_mk,← inv_mk,_root_.map_mul,_root_.map_inv,
      mul_inv_eq_one,D]

/-- Every finitely presented group admits an effective, possibly redundant coding. -/
theorem exists_of_fp (H : Type) [Group H] [h : Group.IsFinitelyPresented H] :
    Nonempty (Effective H) := by
  obtain ⟨n,φ,hφ,S,hS,hker⟩ := h.out
  let _ := hS.fintype
  let e := (Fintype.equivFin S).symm
  let rel (i : Fin (Fintype.card S)) := (e i).val
  have hr : Set.range rel = S := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩, by simp [rel]⟩
  exact of_presentation rel φ hφ (by rw [hr,hker])

end Effective

/-- An arbitrary fixed finite family of semidecisions can be checked together. -/
theorem re_forall_finite {α β : Type} [Primcodable α] [Finite β] {p : α → β → Prop}
    (hp : ∀ b, REPred fun a => p a b) : REPred fun a => ∀ b, p a b := by
  classical
  have all (s : Finset β) : REPred fun a => ∀ b ∈ s, p a b := by
    induction s using Finset.induction_on with
    | empty =>
      have t : PrimrecPred fun _ : α => true = true :=
        Primrec.eq.comp (Primrec.const true) (Primrec.const true)
      exact t.computablePred.to_re.of_eq fun _ => by simp
    | @insert b s _ ih =>
      exact (re_and (hp b) ih).of_eq fun _ => by simp
  let _ := Fintype.ofFinite β
  exact (all Finset.univ).of_eq fun _ => by simp

end K516
