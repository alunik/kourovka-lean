import K516.MachineArithRules

/-!
A vertex in the undirected component of a sink also has a directed path to
the sink, since the outgoing step is unique wherever it exists. This permits
simulation from the input without decoding the entire integer line.
-/

noncomputable section
namespace K516.Counter

open Relation
open scoped Classical

namespace Arith

private theorem to_sink {α : Type} {r : α → α → Prop} {z : α}
    (det : ∀ {x y w}, r x y → r x w → y = w) (halt : ∀ y, ¬ r z y)
    (a : α) : EqvGen r a z ↔ ReflTransGen r a z := by
  have inv : ∀ {x y}, EqvGen r x y → (ReflTransGen r x z ↔ ReflTransGen r y z) := by
    intro x y h
    induction h with
    | rel x y h =>
      refine ⟨fun p => ?_, fun p => p.head h⟩
      rcases p.cases_head with e | ⟨w, hw, pw⟩
      · subst x
        exact (halt y h).elim
      · exact (det hw h) ▸ pw
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  refine ⟨fun h => (inv h).mpr .refl, ?_⟩
  have forget : ∀ {x y}, ReflTransGen r x y → EqvGen r x y := by
    intro x y h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)
  exact forget

variable (P : HardProgram) [Fintype P.Q]

private theorem map_path {x y : P.Q × Mem} (h : ReflTransGen (step P.p) x y) :
    ReflTransGen (progStep (rules P)) (encode P x) (encode P y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (simulation P h)

private theorem lift_path {x : P.Q × Mem} {b : ℤ}
    (h : ReflTransGen (progStep (rules P)) (encode P x) b) :
    ∃ y, ReflTransGen (step P.p) x y ∧ b = encode P y := by
  induction h with
  | refl => exact ⟨x, .refl, rfl⟩
  | tail _ h ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    obtain ⟨z, hz, he⟩ := reflection P h
    exact ⟨z, hy.tail hz, he⟩

def target := box P P.z 1

def input (n : ℕ) : ℕ := (label P P.a).val + Fintype.card P.Q * base 0 ^ n

theorem input_computable : Computable (input P) := by
  have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (Primrec.nat_add.comp (Primrec.const (label P P.a).val)
    (Primrec.nat_mul.comp (Primrec.const (Fintype.card P.Q))
      (hp.comp (Primrec.const (base 0)) Primrec.id))).to_comp

theorem input_encode (n : ℕ) : (input P n : ℤ) = encode P (P.a, init n) := by
  simp only [input, encode, box, data_init, Nat.cast_add, Nat.cast_mul]

theorem accepts (n : ℕ) :
    EqvGen (progStep (rules P)) (input P n : ℤ) (target P) ↔
      ∃ s, reaches P.p P.a P.z n s := by
  have sink (y : ℤ) : ¬ progStep (rules P) (target P) y := by
    rintro ⟨i, k, he, -⟩
    exact terminal P P.hz 1 i k he.symm
  rw [input_encode, to_sink (r := progStep (rules P)) (z := target P) (deterministic P) sink]
  constructor
  · intro h
    obtain ⟨⟨q, s⟩, hp, he⟩ := lift_path P h
    have eq : P.z = q := label_eq P he
    subst q
    exact ⟨s, hp⟩
  · rintro ⟨s, hs⟩
    have hc : ReflTransGen (step P.p) (P.a, init n) (P.z, fun _ => 0) :=
      P.clean n s hs
    simpa only [target, encode, data_zero, Nat.cast_one] using map_path P hc

def compile : Progressions where
  r := Fintype.card (Idx P)
  rule := rules P
  τ := target P
  N := input P
  computable := input_computable P
  disjoint i j k l h := (unique P i j k l h).1
  terminal := terminal P P.hz 1
  nonRE := by
    intro h
    exact P.nonRE (h.of_eq (fun n => not_congr (accepts P n)))

end Arith

/-- A hard finite register machine gives a finite disjoint family of progressions
whose terminal component has non-recursively-enumerable complement on inputs. -/
theorem arith (P : HardProgram) : Nonempty K516.Progressions := by
  let : Finite P.Q := P.finite
  let : Fintype P.Q := Fintype.ofFinite _
  exact ⟨Arith.compile P⟩

end K516.Counter

