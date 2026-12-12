import ProdMin.StrongBits
import Mathlib.Data.Finset.Sigma

/-!
Reflection of countably many predicates and simultaneous control over the
finite sets of real codes in the auxiliary coloring on the first uncountable
ordinal. This is the closure-point argument replacing elementary submodels.
-/

noncomputable section
namespace ProdMin.Strong
open Cardinal Order Set
set_option linter.unusedSectionVars false

variable {K : Type} [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]
  [Nonempty K] [NoMaxOrder K] [Infinite K]

lemma reflectBoth {T : Type} {s : Set K} (hs : Rich ℕ s) (hT : #T < #K)
    (P : T → K → Prop) (f : K → K) :
    ∃ d ∈ s, High ℕ d ∧ (∀ x < d, f x < d) ∧
      (∀ t y, d < y → P t y → ∀ x < d, ∃ z, x < z ∧ z < d ∧ P t z) ∧
      (∀ t y, d < y → P t y → ∀ x, ∃ z, x < z ∧ P t z) := by
  have top (t : T) : ∃ u, ∀ y, u < y → P t y → ∀ x, ∃ z, x < z ∧ P t z := by
    by_cases ht : ∀ x, ∃ z, x < z ∧ P t z
    · exact ⟨Classical.arbitrary K, fun _ _ _ => ht⟩
    push Not at ht
    obtain ⟨u,hu⟩ := ht
    exact ⟨u,fun y hy hp => (hu y hy hp).elim⟩
  choose u hu using top
  obtain ⟨v,hv⟩ := boundFn hT u
  obtain ⟨d,hd,hh,hf,hb⟩ := richReflect hs hT P (fun x => max v (f x))
  obtain ⟨x,hx⟩ := hh.some
  have hvd := (le_max_left _ _).trans_lt (hf _ hx)
  exact ⟨d,hd,hh,fun x hx => (le_max_right _ _).trans_lt (hf _ hx),hb,
    fun t y hy => hu t y ((hv t).trans (hvd.trans hy))⟩

def low (τ x : K) : Option (Iio τ) :=
  if h : x < τ then some ⟨x,h⟩ else none

lemma low_eq {τ x y : K} (he : low τ x = low τ y) : x = y ∨ τ ≤ x ∧ τ ≤ y := by
  unfold low at he
  split at he <;> split at he <;> simp_all
  exact Or.inl (congrArg Subtype.val he)

abbrev Profiles (τ : K) := Σ n : ℕ, Finset ((Fin n → Bool) × Option (Iio τ))

lemma profiles_small (h : #K = succ #ℕ) (τ : K) : #(Profiles τ) < #K := by
  have ht := mk_Iio_lt τ (ord_cardinalMk (α := K))
  rw [h,lt_succ_iff,mk_nat] at ht
  have := mk_le_aleph0_iff.mp ht
  apply small
  rw [h,mk_nat]
  exact lt_succ _

open Classical in
def profile (τ : K) (b : K ↪ (ℕ → Bool)) (T : K → Finset K) (i : K) (n : ℕ) :=
  (T i).image fun a => (bits b n a, low τ a)

lemma profile_mem {τ : K} {b : K ↪ (ℕ → Bool)} {T : K → Finset K} {i j : K} {n : ℕ}
    (he : profile τ b T i n = profile τ b T j n) {a : K} (ha : a ∈ T i) :
    ∃ a' ∈ T j, bits b n a = bits b n a' ∧ low τ a = low τ a' := by
  have hm : (bits b n a,low τ a) ∈ profile τ b T i n := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  rw [he] at hm
  obtain ⟨a',ha',e⟩ := Finset.mem_image.mp hm
  exact ⟨a',ha', (Prod.mk.inj e.symm)⟩

lemma profileReflect {s : Set K} (hs : Rich ℕ s) (h : #K = succ #ℕ) (τ : K)
    (b : K ↪ (ℕ → Bool)) (T : K → Finset K) (S : Set K) :
    ∃ d ∈ s, High ℕ d ∧ (∀ x < d, ∀ a ∈ T x, a < d) ∧
      (∀ n y, d < y → y ∈ S → ∀ t < d,
        ∃ z ∈ S, t < z ∧ z < d ∧ profile τ b T z n = profile τ b T y n) ∧
      (∀ n y, d < y → y ∈ S → ∀ t,
        ∃ z ∈ S, t < z ∧ profile τ b T z n = profile τ b T y n) := by
  let P (r : Profiles τ) (i : K) := i ∈ S ∧ profile τ b T i r.1 = r.2
  choose f hf using fun x => finiteBound (fun a : T x => a.val)
  obtain ⟨d,hd,hh,hf',hb,ht⟩ := reflectBoth hs (profiles_small h τ) P f
  refine ⟨d,hd,hh,fun x hx a ha => (hf x ⟨a,ha⟩).trans (hf' x hx),?_,?_⟩
  · intro n y hy hS t htd
    obtain ⟨z,hz,hz',hS',he⟩ := hb ⟨n,profile τ b T y n⟩ y hy ⟨hS,rfl⟩ t htd
    exact ⟨z,hS',hz,hz',he⟩
  · intro n y hy hS t
    obtain ⟨z,hz,hS',he⟩ := ht ⟨n,profile τ b T y n⟩ y hy ⟨hS,rfl⟩ t
    exact ⟨z,hS',hz,he⟩


lemma codeEmbedding (h : #K = succ #ℕ) : Nonempty (K ↪ (ℕ → Bool)) := by
  rw [← le_def, h, ← power_def, mk_bool, Order.succ_le_iff]
  exact cantor _

lemma highGuard (h : #K = succ #ℕ) {d : K} (hd : High ℕ d) (T : Finset K) (ν : ℕ) :
    ∃ t < d, ∀ y ∈ T, ∀ x, t < x → x < d → ∀ hxy : x < y,
      ν ≤ enumBelow h y ⟨x,hxy⟩ := by
  let P (u : T × Fin ν) (x : K) := x < d ∧ ∃ hxy : x < u.1.val,
    enumBelow h u.1.val ⟨x,hxy⟩ = u.2.val
  let X := {u : T × Fin ν // ∃ x, P u x}
  choose f hf using (fun u : X => u.property)
  obtain ⟨t,ht,hf'⟩ := hd.fn (J := X) finite_lt f (fun u => (hf u).1)
  refine ⟨t,ht,fun y hy x htx hxd hxy => ?_⟩
  by_contra! he
  let u : X := ⟨(⟨y,hy⟩,⟨_,he⟩),x,hxd,hxy,rfl⟩
  obtain ⟨ha,hb⟩ := (hf u).2
  have hh : f u = x := congrArg (fun z : Iio y => z.val) ((enumBelow h y).injective hb)
  exact (hf' u).not_ge (hh.symm ▸ htx.le)

end ProdMin.Strong
