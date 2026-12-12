import Kourovka1489.ThreeBasic
import Kourovka1489.WeightsGenerators

/-! # Recovering gap data from the homogeneous space and fusion at each double -/

namespace Kourovka1489.Three
open Actions Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {u v z e z' : L} {W : ℕ → Submodule F L} {i : ℕ}

theorem det_of_broad (h : Homogeneous W) (P : Generators W u v)
    (D : Broad W u v (i+1)) (G : Gap F L u v)
    (hh : G.h ∈ W i) (hn : G.h ≠ 0) : G.det ≠ 0 := by
  have ha := h hh P.x
  have hb := h hh P.y
  obtain ⟨hb₀,hi⟩ := independent_of_cover D.large ha hb (D.cover G.h hh hn)
  have rel (x y : F) (hx : x*G.a-y*G.c = 0) (hy : x*G.b-y*G.d = 0) : x = 0 := by
    have he : x • ⁅G.h,u⁆ - y • ⁅G.h,v⁆ = 0 := by
      by_contra he
      have hm := (W (i+1)).sub_mem ((W (i+1)).smul_mem x ha) ((W (i+1)).smul_mem y hb)
      rcases D.detects _ hm he with hu | hv
      · exact hu (by rw [sub_lie,smul_lie,smul_lie,G.huu,G.hvu,
          smul_smul,smul_smul,← sub_smul,hx,zero_smul])
      · exact hv (by rw [sub_lie,smul_lie,smul_lie,G.huv,G.hvv,
          smul_smul,smul_smul,← sub_smul,hy,zero_smul])
    by_contra hx'
    apply hi (x⁻¹*y)
    rw [← smul_smul,← sub_eq_zero.mp he,inv_smul_smul₀ hx']
  intro hd
  unfold Gap.det at hd
  have hc := rel G.c G.a (by ring) (by linear_combination -hd)
  have hd' := rel G.d G.b (by linear_combination hd) (by ring)
  rcases D.detects _ hb hb₀ with hn' | hn'
  · exact hn' (by rw [G.hvu,hc,zero_smul])
  · exact hn' (by rw [G.hvv,hd',zero_smul])

theorem exists_gap [∀ j, Module.Finite F (W j)] (h : Homogeneous W)
    (P : Generators W u v) (D : Broad W u v (i+1))
    (he : Module.finrank F (W (i+2)) ≤ 1)
    (hz' : Module.finrank F (W (i+3)) ≤ 1)
    (hm : z ∈ W i) (hn : z ≠ 0) (hem : e ∈ W (i+2)) (hen : e ≠ 0)
    (hm' : z' ∈ W (i+3)) (hn' : z' ≠ 0)
    (hact : ∃ w ∈ W (i+2), ∃ x ∈ W 1, ⁅w,x⁆ ≠ 0)
    (hskew : ⁅z,⁅v,u⁆⁆ ≠ 0) :
    ∃ G : Gap F L u v, Good G ∧ G.h = z ∧ G.nextH = z' := by
  obtain ⟨a,ha⟩ := multiple he (h (m := i+1) (n := 1) (h hm P.x) P.x) hem hen
  obtain ⟨b,hb⟩ := multiple he (h (m := i+1) (n := 1) (h hm P.x) P.y) hem hen
  obtain ⟨c,hc⟩ := multiple he (h (m := i+1) (n := 1) (h hm P.y) P.x) hem hen
  obtain ⟨d,hd⟩ := multiple he (h (m := i+1) (n := 1) (h hm P.y) P.y) hem hen
  obtain ⟨r,hr⟩ := multiple hz' (h (m := i+2) (n := 1) hem P.x) hm' hn'
  obtain ⟨s,hs⟩ := multiple hz' (h (m := i+2) (n := 1) hem P.y) hm' hn'
  let G : Gap F L u v := ⟨z,e,z',a,b,c,d,r,s,ha,hb,hc,hd,hr,hs⟩
  refine ⟨G,⟨det_of_broad h P D G hm hn,?_,?_,hen⟩,rfl,rfl⟩
  · change c ≠ b
    intro heq
    exact hskew (by rw [right_commutator,hc,hb,heq,sub_self])
  · change r ≠ 0 ∨ s ≠ 0
    obtain ⟨w,hw,x,hx,hwx⟩ := hact
    obtain ⟨q,hq⟩ := multiple he hw hem hen
    have hne : ⁅e,x⁆ ≠ 0 := fun hz => hwx (by rw [hq,smul_lie,hz,smul_zero])
    rcases P.detect (z := e) ⟨x,hx,hne⟩ with hu | hv
    · exact Or.inl (fun heq => hu (by rw [hr,heq,zero_smul]))
    · exact Or.inr (fun heq => hv (by rw [hs,heq,zero_smul]))

end Kourovka1489.Three
