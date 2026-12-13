import K1715.Rep
import K1715.Syntax
import K1715.Raw

/-! A computable group of certificates. The quotient identifies different spellings of
the same substitution. Its interpretation in the ring is used only in specifications. -/
namespace K1715
open MvPolynomial

variable {n : ℕ} {f : Raw n}

def validate (f : Raw n) (a b : Vec n) : Bool :=
  decide ((∀ i, rawEq (rawSub a (b i)) (vars n i) = true) ∧
          (∀ i, rawEq (rawSub b (a i)) (vars n i) = true) ∧
          rawEq (rawSub a f) f = true)

theorem validate_iff (f : Raw n) (a b : Vec n) :
    validate f a b = true ↔ ∃ g, Witness f a b g := by
  simp only [validate, decide_eq_true_eq, rawEq_iff, denote_rawSub, denote_vars, check_iff]

def Cert.compose (x y : Cert f) : Cert f :=
  ⟨fun i => rawSub x.a (y.a i), fun i => rawSub y.b (x.b i), x.val * y.val,
   fun i => by rw [denote_rawSub, agrees x.spec.1, y.spec.1, RingAut.mul_apply],
   fun i => by rw [denote_rawSub, agrees y.spec.2.1, x.spec.2.1, mul_inv_rev, RingAut.mul_apply],
   by rw [RingAut.mul_apply, y.spec.2.2, x.spec.2.2]⟩

@[simp] theorem Cert.val_compose (x y : Cert f) : (x.compose y).val = x.val * y.val :=
  Cert.val_eq _ (fun i => by
    change denote (rawSub x.a (y.a i)) = _
    rw [denote_rawSub, agrees x.spec.1, y.spec.1, RingAut.mul_apply])

instance certRel (f : Raw n) : Setoid (Cert f) where
  r x y := x.val = y.val
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def Machine (f : Raw n) := Quotient (certRel f)

namespace Machine

def pack (x : Cert f) : Machine f := Quotient.mk (certRel f) x

noncomputable def realize : Machine f → Aut n :=
  Quotient.lift Cert.val (fun _ _ h => h)

@[simp] theorem realize_pack (x : Cert f) : realize (pack x) = x.val := rfl

theorem injective : Function.Injective (@realize n f) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  exact fun _ _ h => Quotient.sound h

theorem fixed (x : Machine f) : realize x (denote f) = denote f := by
  refine Quotient.inductionOn x ?_
  exact fun a => a.spec.2.2

instance : One (Machine f) := ⟨pack (Cert.unit f)⟩

instance : Inv (Machine f) := ⟨Quotient.map Cert.flip (by
  intro a b h
  change a.val = b.val at h
  change a.flip.val = b.flip.val
  rw [Cert.val_flip, Cert.val_flip, h])⟩

instance : Mul (Machine f) := ⟨Quotient.map₂ Cert.compose (by
  intro a b h c d k
  change a.val = b.val at h
  change c.val = d.val at k
  change (a.compose c).val = (b.compose d).val
  rw [Cert.val_compose, Cert.val_compose, h, k])⟩

@[simp] theorem realize_one : realize (1 : Machine f) = 1 := Cert.val_unit f
@[simp] theorem realize_mul (x y : Machine f) : realize (x * y) = realize x * realize y := by
  refine Quotient.inductionOn₂ x y ?_
  exact Cert.val_compose
@[simp] theorem realize_inv (x : Machine f) : realize (x⁻¹) = (realize x)⁻¹ := by
  refine Quotient.inductionOn x ?_
  exact Cert.val_flip

instance : Group (Machine f) where
  mul_assoc x y z := injective (by simp only [realize_mul, mul_assoc])
  one_mul x := injective (by rw [realize_mul, realize_one, one_mul])
  mul_one x := injective (by rw [realize_mul, realize_one, mul_one])
  inv_mul_cancel x := injective (by rw [realize_mul, realize_inv, inv_mul_cancel, realize_one])

private def sameCert (a b : Cert f) : Bool := decide (∀ i, rawEq (a.a i) (b.a i) = true)
private theorem sameCert_iff (a b : Cert f) : sameCert a b = true ↔ a.val = b.val := by
  simp only [sameCert, decide_eq_true_eq, rawEq_iff, Cert.eq_iff]

def same : Machine f → Machine f → Bool :=
  Quotient.lift₂ sameCert (by
    intro a b c d h k
    change a.val = c.val at h
    change b.val = d.val at k
    apply Bool.eq_iff_iff.mpr
    rw [sameCert_iff, sameCert_iff, h, k])

theorem same_iff (x y : Machine f) : same x y = true ↔ x = y := by
  rw [← injective.eq_iff (a := x) (b := y)]
  refine Quotient.inductionOn₂ x y ?_
  exact sameCert_iff

instance : DecidableEq (Machine f) := fun x y => decidable_of_iff _ (same_iff x y)

def readPair (f : Raw n) (a b : Vec n) : Machine f :=
  if h : validate f a b = true then pack ⟨a, b, (validate_iff f a b).mp h⟩ else 1

theorem read_ok {a b : Vec n} {g : Aut n} (h : Witness f a b g) :
    (readPair f a b).realize = g := by
  unfold readPair
  rw [dite_eq_left ((validate_iff f a b).mpr ⟨g,h⟩), realize_pack]
  exact Cert.val_eq _ h.1

def enumerate (f : Raw n) (s : ℕ) : Machine f :=
  readPair f (pairs n s).1 (pairs n s).2

theorem surj_enum (f : Raw n) : Function.Surjective (enumerate f) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  obtain ⟨s, hs⟩ := pairs_surj n (a.a, a.b)
  refine ⟨s, injective ?_⟩
  unfold enumerate
  rw [hs]
  exact read_ok a.spec

theorem range_realize (g : Aut n) : (∃ x : Machine f, x.realize = g) ↔ g (denote f) = denote f := by
  constructor
  · rintro ⟨x, rfl⟩
    exact x.fixed
  intro h
  choose a ha using fun i : Fin n => denote_surj n (g (X i))
  choose b hb using fun i : Fin n => denote_surj n (g⁻¹ (X i))
  exact ⟨readPair f a b, read_ok ⟨ha, hb, h⟩⟩

end Machine
end K1715
