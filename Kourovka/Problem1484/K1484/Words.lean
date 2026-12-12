import Mathlib

/-! The substitutions use only multiplication, inverse and powers.
Here mT is (1-A)v, and mL is -((1+B)u+(1+A)v) for translations. -/
namespace K1484
open scoped commutatorElement

variable {G : Type} [Group G]

def sel (a b g : G) : G := ⁅⁅a,b⁆ ^ (3:ℕ),g⁆
def mT (a v : G) : G := ⁅v,a⁆
def mL (a b u v : G) : G := ((u * (b * u * b⁻¹)) * (v * (a * v * a⁻¹)))⁻¹
def moveBy (g u v : G) : G := v * u⁻¹ * g
def hw (a b w : G) : G := moveBy w (sel a b w) (sel a b a * mT a (sel a b w))

def alpha (x : Fin 3 → G) : Fin 3 → G :=
  let a := x 0
  let b := x 1
  let w := x 2
  let p := sel a b a
  let q := sel a b b
  let t := sel a b w
  let l := mL a b t p
  ![moveBy a p (t * (mT a l)⁻¹), moveBy b q (p * (mT b l)⁻¹), moveBy w t l]

def beta (x : Fin 4 → G) : Fin 4 → G :=
  let a := x 0
  let b := x 1
  let w := x 2
  let z := x 3
  let p := sel a b a
  let q := sel a b b
  let t := sel a b w
  let j := sel a b z
  let e := q * mT b t
  let l := mL a b j e
  ![moveBy a p (j * (mT a l)⁻¹), moveBy b q (e * (mT b l)⁻¹), hw a b w, moveBy z j l]

def gamma (x : Fin 4 → G) : Fin 4 → G :=
  let a := x 0
  let b := x 1
  let w := x 2
  let z := x 3
  let p := sel a b a
  let q := sel a b b
  let t := sel a b w
  let j := sel a b z
  let e := q * mT b j
  let l := mL a b t e
  ![moveBy a p (t * (mT a l)⁻¹), moveBy b q (e * (mT b l)⁻¹), moveBy w t l,
    moveBy z j (p * mT a j)]

end K1484
