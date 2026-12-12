import K855.Product
import K855.LawCore

/-! The small quasivarieties and the unique factorization property. -/
noncomputable section
namespace K855
universe u

def Indecomposable (A : QVar.{u}) : Prop :=
  Small A ∧ A ≠ 1 ∧
    ∀ (B C : QVar.{u}), Small B → Small C → B * C = A → B = 1 ∨ C = 1

def Factorization (A : QVar.{u}) (l : List QVar.{u}) : Prop :=
  (∀ B ∈ l, Indecomposable B) ∧ l.prod = A

def FreeSmall : Prop :=
  Small (1 : QVar.{u}) ∧
  (∀ A B : QVar.{u}, Small A → Small B → Small (A * B)) ∧
  (∀ A : QVar.{u}, Small A → ∃! l : List QVar.{u}, Factorization A l)

end K855

