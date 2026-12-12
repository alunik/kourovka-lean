import Kourovka1489.ThreeRoots

/-!
# The degree-five rows for two consecutive root gaps

The coefficients are kept unnormalized here. This allows arbitrary choices
of generator on each singleton without inductive choices of scalings.
-/

namespace Kourovka1489.Three
open Actions Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {u v : L} {G H : Gap F L u v}

structure Pair (G H : Gap F L u v) : Prop where
  link : G.nextH = H.h
  gd : G.d = 0
  hd : H.d = 0
  gs : G.s = 0
  hs : H.s = 0

namespace Pair

set_option linter.unusedSimpArgs false

theorem bP (D : Pair G H) :
    ⁅⁅G.h,v⁆,wordP u v⁆ = ((6*H.c-4*H.b)*G.c*G.r*H.r) • H.nextH := by
  simp only [wordP,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem eP (D : Pair G H) :
    ⁅G.e,wordP u v⁆ = ((6*H.b-4*H.c)*G.r*H.r) • ⁅H.nextH,u⁆ + (H.a*G.r*H.r) • ⁅H.nextH,v⁆ := by
  simp only [wordP,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem bU (D : Pair G H) :
    ⁅⁅G.h,v⁆,wordU u v⁆ = 0 := by
  simp only [wordU,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem eU (D : Pair G H) :
    ⁅G.e,wordU u v⁆ = (2*H.b*G.r*H.r) • ⁅H.nextH,v⁆ := by
  simp only [wordU,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem bV (D : Pair G H) :
    ⁅⁅G.h,v⁆,wordV u v⁆ = 0 := by
  simp only [wordV,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem eV (D : Pair G H) :
    ⁅G.e,wordV u v⁆ = (3*(H.b-H.c)*G.r*H.r) • ⁅H.nextH,v⁆ := by
  simp only [wordV,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem bS (D : Pair G H) :
    ⁅⁅G.h,v⁆,wordS u v⁆ = 0 := by
  rw [wordS,right_commutator]
  simp only [right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem eS (D : Pair G H) :
    ⁅G.e,wordS u v⁆ = 0 := by
  rw [wordS,right_commutator]
  simp only [right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem aS (D : Pair G H) :
    ⁅⁅G.h,u⁆,wordS u v⁆ = 0 := by
  rw [wordS,right_commutator]
  simp only [right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem hU (D : Pair G H) :
    ⁅G.h,wordU u v⁆ = (-4*G.b*G.r*H.c) • H.e := by
  simp only [wordU,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem aU (D : Pair G H) :
    ⁅⁅G.h,u⁆,wordU u v⁆ = (2*G.b*G.r*H.c*H.r) • H.nextH := by
  simp only [wordU,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem hV (D : Pair G H) :
    ⁅G.h,wordV u v⁆ = ((2*G.c*H.b-3*G.b*H.b-3*G.c*H.c)*G.r) • H.e := by
  simp only [wordV,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

theorem aV (D : Pair G H) :
    ⁅⁅G.h,u⁆,wordV u v⁆ = (-3*G.b*(H.b-H.c)*G.r*H.r) • H.nextH := by
  simp only [wordV,right_commutator,sub_lie,smul_lie,G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,
    D.link,H.huu,H.huv,H.hvu,H.hvv,H.eu,H.ev,D.gd,D.hd,D.gs,D.hs,zero_smul,zero_lie]
  module

end Pair
end Kourovka1489.Three
