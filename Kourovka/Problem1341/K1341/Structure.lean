import K1341.Interpret
import K1341.Machine

namespace K1341

variable {G : Type} [Group G] (v : ℕ → G)
def D (x : G) : Prop := Domain (v 0) (v 1) (v 2) x

def zeroD (h : D v (v 0)) : Subtype (D v) := ⟨_, h⟩
def Closed : Prop := ∀ x : G, D v x → D v (x ^ 8)

def succD (h : Closed v) (x : Subtype (D v)) : Subtype (D v) := ⟨x.val ^ 8, h _ x.property⟩

def table (i : ℕ) (x y z : Subtype (D v)) : Prop :=
  Rel (v 1) (v (3 + i)) x.val y.val z.val

def ValidAt (n : ℕ) : Prop :=
  ∀ (ho : D v (v 0)) (hs : Closed v),
  Rules (zeroD v ho) (succD v hs) (table v 0) (table v 1) (table v 2) (table v 3) →
  ∃ y : G, D v y ∧ Rel (v 1) (v 6) (value (v 0) n) (v 0) y

end K1341
