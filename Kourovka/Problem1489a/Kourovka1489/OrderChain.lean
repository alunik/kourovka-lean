import Kourovka1489.OrderAverage
import Kourovka1489.PCentral

/-! # Iterating the power maps in a normal series

The argument works for any sequence obtained by taking power subgroups,
provided the p-power operations are multiplicative modulo the next two terms.
-/
namespace Kourovka1489.JZ
open PCentral
variable {G : Type*} [Group G] {p t d m a : ℕ}
variable {S : ℕ → Subgroup G} [hN : ∀ i, (S i).Normal]

structure PowerChain (p : ℕ) (S : ℕ → Subgroup G) [∀ i, (S i).Normal] : Prop where
  step : ∀ n, S (n+1) = pPowers p (S n)
  mul : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n,
    QuotientGroup.mk' (S (n+2)) ((x*y)^p) =
    QuotientGroup.mk' (S (n+2)) (x^p*y^p)

namespace PowerChain
variable (h : PowerChain p S)

include h in
theorem down (n : ℕ) : S (n+1) ≤ S n := (h.step n).le.trans (pPowers_le _ _)

include h in
theorem next {n : ℕ} {x : G} (hx : x ∈ S n) : x^p ∈ S (n+1) := by
  rw [h.step n]
  exact pow_mem_pPowers p hx

include h in
theorem iter_mem {i : ℕ} {x : G} (hx : x ∈ S i) (n : ℕ) :
    x^(p^n) ∈ S (i+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact h.next ih

def stepMap (n : ℕ) : S n →* G ⧸ S (n+2) where
  toFun x := QuotientGroup.mk' (S (n+2)) ((x : G)^p)
  map_one' := by simp
  map_mul' x y := (h.mul n x.val x.property y.val y.property).trans (map_mul _ _ _)

include h in
theorem lift {n : ℕ} {x y : G} (hx : x ∈ S n) (hy : y ∈ S n)
    (he : QuotientGroup.mk' (S (n+1)) x = QuotientGroup.mk' (S (n+1)) y) :
    QuotientGroup.mk' (S (n+2)) (x^p) = QuotientGroup.mk' (S (n+2)) (y^p) := by
  let u : S n := ⟨x,hx⟩
  let v : S n := ⟨y,hy⟩
  change h.stepMap n u = h.stepMap n v
  rw [← div_eq_one, ← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr (h.next (QuotientGroup.eq_iff_div_mem.mp he))

include h in
theorem iter_mul (n : ℕ) {x y : G} (hx : x ∈ S 0) (hy : y ∈ S 0) :
    QuotientGroup.mk' (S (n+1)) ((x*y)^(p^n)) =
    QuotientGroup.mk' (S (n+1)) (x^(p^n)*y^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' : x^(p^n) ∈ S n := by simpa only [zero_add] using h.iter_mem hx n
    have hy' : y^(p^n) ∈ S n := by simpa only [zero_add] using h.iter_mem hy n
    have hxy : (x*y)^(p^n) ∈ S n := by
      simpa only [zero_add] using h.iter_mem ((S 0).mul_mem hx hy) n
    rw [pow_succ, pow_mul, pow_mul x, pow_mul y]
    exact (h.lift hxy ((S n).mul_mem hx' hy') ih).trans (h.mul n _ hx' _ hy')

def iterMap (n : ℕ) : S 0 →* G ⧸ S (n+1) where
  toFun x := QuotientGroup.mk' (S (n+1)) ((x : G)^(p^n))
  map_one' := by simp
  map_mul' x y := (h.iter_mul n x.property y.property).trans (map_mul _ _ _)

include h in
theorem hits (n : ℕ) {y : G} (hy : y ∈ S n) :
    ∃ x : S 0, h.iterMap n x = QuotientGroup.mk' (S (n+1)) y := by
  induction n generalizing y with
  | zero => exact ⟨⟨y,hy⟩,by change QuotientGroup.mk' _ (y^(p^0)) = _; simp⟩
  | succ n ih =>
    have hle : S (n+1) ≤ (h.stepMap n).range.comap (QuotientGroup.mk' (S (n+2))) := by
      rw [h.step n, pPowers_le_iff]
      exact fun z hz => ⟨⟨z,hz⟩,rfl⟩
    obtain ⟨z,hz⟩ := hle hy
    obtain ⟨x,hx⟩ := ih z.property
    have hi : (x : G)^(p^n) ∈ S n := by simpa only [zero_add] using h.iter_mem x.property n
    refine ⟨x,?_⟩
    change QuotientGroup.mk' _ ((x : G)^(p^(n+1))) = _
    rw [pow_succ, pow_mul]
    exact (h.lift hi z.property hx).trans hz

end PowerChain
end Kourovka1489.JZ
