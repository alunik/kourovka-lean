import Roman.Defs

open scoped Pointwise
namespace Roman
variable {G : Type*} [Group G]

def walk (u a : G) : Set G :=
  let Z := Set.range (fun k : ℤ => u ^ k)
  Z * {a} * Z * {a} * Z * {a⁻¹} * Z * {a⁻¹} * Z

def leftWord (u b : G) : Set G :=
  let P := Set.range (fun k : ℕ => u ^ (k+1))
  {b} * P * {b⁻¹} * P * {b}

def rightWord (u b : G) : Set G :=
  Set.range (fun k : ℕ => u ^ (k+1)) * {b}

def test (u a b : G) : Set G :=
  (leftWord u b * walk u a * (leftWord u b)⁻¹) ∩
  (rightWord u b * walk u a * (rightWord u b)⁻¹)

end Roman
