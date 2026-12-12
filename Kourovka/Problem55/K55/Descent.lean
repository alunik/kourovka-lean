import K55.TowerInduction
import K55.SlopeTransfer
import K55.ArraySimple
import K55.Residue

/-! The descent from a stable spanning module through both valuations
to a nonzero residue family over the lower ring. -/
set_option autoImplicit false
noncomputable section
namespace K55
open Residue

variable {K : Type} [Field K] [CharZero K] {E : Subfield K}
  {α β : RingAut K} {σ τ : RingAut E}

theorem descend (D : Step K) [IsNoetherianRing D.S] [IsFractionRing D.S K]
    [IsNoetherianRing D.T] [IsFractionRing D.T K]
    (C : Constants D E) (h : Compatible C α β σ τ)
    (w u : SlopePlace K) (hD : w.v = D.v) (hθ : u.θ = w.θ)
    (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, Real.log (w.v x) = w.θ * z)
    (hu : ∀ a ∈ D.T, a ≠ 0 → 1 ≤ w.v a * u.v a)
    (hw2 : w.v 2 = 1) (hu2 : u.v 2 = 1)
    (hα : ∀ a, w.v (α a) = w.v a) (hβ : ∀ a, w.v (β a) = w.v a)
    (hα' : ∀ a, u.v (α a) = u.v a) (hβ' : ∀ a, u.v (β a) = u.v a)
    (B : Bad D.T α β) : Bad C.R σ τ := by
  obtain ⟨m,hm,A,hA,c,e,tw,V,_,_,_,⟨F⟩⟩ := B.arrays
  obtain ⟨A',hs,ha,W,_,_,_,G,hG⟩ := F.simple_subquotient hA
  have hW := G.nontrivial ha.nonempty
  have tw' : Twists D.T α β c e A' := ⟨fun n hn => tw.cunit n (hs hn),
    fun n hn => tw.eunit n (hs hn), fun n hn => tw.cocycle n (hs hn)⟩
  obtain ⟨T,hT,ht,n₀,hn,he,p,hp,hp',b,hb⟩ :=
    G.two_places D hG hm ha tw' w u hD hθ hv hu hw2 hu2
      (by rw [map_pow,hw2,one_pow]) (by rw [map_pow,hu2,one_pow])
      hα hβ hα' hβ' (fun a => (B.comm a).symm)
  refine ⟨?_,m,hm,T,ht,G.residue h hm (q₀ := (2:E)^(m*m))
    (by rw [map_pow,map_ofNat]) tw' hT hn he p hp hp' b hb⟩
  intro a
  apply (algebraMap E K).injective
  rw [← h.restrictQ,← h.restrictP,← h.restrictP,← h.restrictQ,h.commute]

end K55

