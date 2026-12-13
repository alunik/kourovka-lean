import K1829.ProjectGraph
import K1829.Common

set_option autoImplicit false

namespace K1829
open SemidirectProduct Projection

theorem Projection.abnormal_norm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {V P : Type} [Group V] [Group P] [Finite V] [Finite P]
    (φ : P →* MulAut V) (hv : IsPGroup q V) (hu : IsPGroup p P) :
    Abnormal (complementNorm φ) := by
  let : Finite (V ⋊[φ] P) := finiteSD φ
  apply abnormal_sylow hp _ _ (prime_not_index hp hq hne φ hv)
  exact hu.of_equiv (MonoidHom.ofInjective SemidirectProduct.inr_injective)

/-- Graph extraction for abelian kernels with no nonidentity common fixed point. -/
theorem graph {F : GClass} (h : Rules F) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {V P : Type} [Group V] [Group P] [Finite V] [Finite P]
    (hv : IsPGroup q V) (hc : ∀ v w : V, Commute v w) (_hnt : Nontrivial V)
    (hP : Nat.card P = p) (φ : P →* MulAut V) (hfree : FixedFree φ)
    (him : Image F (V ⋊[φ] P)) : F (V ⋊[φ] P) := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hu : IsPGroup p P := IsPGroup.of_card (hP.trans (pow_one p).symm)
  have hn : complementNorm φ = (inr : P →* V ⋊[φ] P).range := by
    apply Subgroup.ext
    intro x
    rw [complementNorm, normalizer_inr_iff, inr_mem_iff]
    exact ⟨hfree x.left, fun hx u => by rw [hx, map_one]⟩
  have hab := abnormal_norm hp hq hne φ hv hu
  rw [hn] at hab
  obtain ⟨L,instL,hL,f,hf⟩ := him
  apply graph_step f h hc (fun u v => mul_comm' u v) hf hL
  · rw [← subtract_comap f hc]
    exact hab.comap _ (subtract_surjective f hc hf)
  · rw [← push_comap (rho f) φ]
    exact hab.comap _ (push_surjective φ _ (rho_surjective f hf))

end K1829
