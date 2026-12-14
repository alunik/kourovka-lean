import K516.PackSchreier
import K516.PackJoint

/-! Reduce marked freeness of a finite tuple to marked freeness of a pair. -/

noncomputable section
namespace K516

namespace Pack
variable {m : ℕ} [NeZero m] {A : Type} [Group A]

/-- The cyclic encoding detects exactly the relations on the original tuple.
Joint faithfulness on the loop system forces a faithful coordinate. -/
theorem free_iff (a : Fin (m + 1) → A) :
    FreePair (lamps a) (rotation a) ↔ Function.Injective (FreeGroup.lift a) := by
  change Function.Injective (read a) ↔ _
  constructor
  · intro h
    have he : Function.Injective (MonoidHom.pi (coord a)) := by
      intro u v e
      apply basis_injective m
      apply h
      refine SemidirectProduct.ext e ?_
      rw [read_right,read_right]
    have hk : 2 ≤ m + 1 := Nat.succ_le_succ (NeZero.pos m)
    obtain ⟨i, hi⟩ := exists_injective hk (coord a) he
    exact faithful_zero a hi
  · intro h
    rw [← universal_eval]
    exact (map_injective m _ h).comp (universal_injective m)

end Pack

/-- Pack the tuple into a fixed countable finitely presented complex linear group.
The two marked words vary computably with the input index. -/
theorem pack {L : Type} [Group L] [Countable L] [Group.IsFinitelyPresented L]
    (hL : ComplexLinear L) {k : ℕ} (hk : 2 ≤ k)
    (a : ℕ → Fin k → L) (ha : ∀ i, WordSequence fun n => a n i) :
    ∃ (M : Type) (_ : Group M) (_ : Countable M) (_ : Group.IsFinitelyPresented M),
      ComplexLinear M ∧ ∃ p q : ℕ → M, WordSequence p ∧ WordSequence q ∧
        ∀ n, FreePair (p n) (q n) ↔ Function.Injective (FreeGroup.lift (a n)) := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : NeZero m := ⟨by omega⟩
    exact ⟨Pack.Blocks m L, inferInstance, Pack.countable m, Pack.fp m, Pack.linear m hL,
      fun n => Pack.lamps (a n), fun n => Pack.rotation (a n),
      Pack.lamp_words ha, Pack.rotation_words ha, fun n => Pack.free_iff (a n)⟩

/-- Arbitrary finite alphabets are allowed by reindexing the tuple. -/
theorem pack_fintype {L : Type} [Group L] [Countable L] [Group.IsFinitelyPresented L]
    (hL : ComplexLinear L) {ι : Type} [Fintype ι] (hk : 2 ≤ Fintype.card ι)
    (a : ℕ → ι → L) (ha : ∀ i, WordSequence fun n => a n i) :
    ∃ (M : Type) (_ : Group M) (_ : Countable M) (_ : Group.IsFinitelyPresented M),
      ComplexLinear M ∧ ∃ p q : ℕ → M, WordSequence p ∧ WordSequence q ∧
        ∀ n, FreePair (p n) (q n) ↔ Function.Injective (FreeGroup.lift (a n)) := by
  let e := (Fintype.equivFin ι).symm
  let b := fun n i => a n (e i)
  obtain ⟨M,gM,cM,fM,hM,p,q,hp,hq,h⟩ := pack hL hk b (fun i => ha (e i))
  refine ⟨M,gM,cM,fM,hM,p,q,hp,hq,fun n => (h n).trans ?_⟩
  let d := FreeGroup.freeGroupCongr e
  have hd : FreeGroup.lift (b n) = (FreeGroup.lift (a n)).comp d.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
    change a n (e i) = FreeGroup.lift (a n) (FreeGroup.map e (FreeGroup.of i))
    rw [FreeGroup.map.of, FreeGroup.lift_apply_of]
  rw [hd]
  constructor
  · intro hinj u v huv
    obtain ⟨u, rfl⟩ := d.surjective u
    obtain ⟨v, rfl⟩ := d.surjective v
    exact congrArg d (hinj huv)
  · exact fun hinj => hinj.comp d.injective

end K516
