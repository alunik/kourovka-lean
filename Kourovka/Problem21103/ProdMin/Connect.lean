import ProdMin.Tower
import ProdMin.Extract
import ProdMin.WordsMark
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Filter.AtTopBot.Prod

noncomputable section
namespace ProdMin
open Filter

def Mixed (A : Alphabet) (R : Reduction A) : Prop :=
  ∀ (n k : ℕ) (u v w r : List A.I), 0 < k → u.length = k → v.length = k →
    k ≤ w.length → k ≤ r.length → R.red n w = some w → R.red n r = some r →
    (∀ i ∈ w, ∀ j ∈ r, i < j ∧ A.c i j = some (n,k,mark u v i j)) →
    R.red n (w ++ r) = (if w = u ∧ r = v then some [] else none) ∧
    R.red n (r ++ w) = none

namespace Groups

variable {A : Alphabet} {R : Reduction A} (D : Groups A R)

theorem detect_of_mixed (hm : Mixed A R) (n : ℕ) (B : Set (D.N n))
    (hb : ∀ i, ∃ a ∈ B, a ≠ 1 ∧ a ≠ D.z n ∧ a ∈ D.H n i) :
    ∃ a ∈ B, ∃ b ∈ B, a * b = D.z n * (b * a) := by
  obtain ⟨m, u, hu⟩ := D.blocks_exist n B hb
  obtain ⟨f, ⟨a, ha, hf, hfa, hsf⟩, g, ⟨b, hb', hg, hgb, hsg⟩, hf', hg', hlt, hc⟩ :=
    A.pattern m (D.Blocks n B u) hu (fun i j => some (n,u.length,mark u u i j))
  refine ⟨a,ha,b,hb',D.detect n a b _ _ hf hg ?_⟩
  have hk : 0 < u.length := by
    simpa using List.length_pos_of_ne_nil (D.live n a _ hf).1
  intro w hw r hr
  refine hm n u.length _ _ _ _ hk (List.length_map ..) (List.length_map ..) (hfa w hw)
    (hgb r hr) (D.live n a w hw).2 (D.live n b r hr).2 ?_
  intro i hi j hj
  obtain ⟨s,rfl⟩ := hsf w hw i hi
  obtain ⟨t,rfl⟩ := hsg r hr j hj
  exact ⟨hlt s t, by rw [mark_map f g hf'.injective hg'.injective]; exact hc s t⟩

abbrev Cosets (n : ℕ) := Σ i : A.I, D.N n ⧸ D.H n i

def perm (n : ℕ) : D.N n →* Equiv.Perm (D.Cosets n) where
  toFun a :=
    { toFun := fun t => ⟨t.1, a • t.2⟩
      invFun := fun t => ⟨t.1, a⁻¹ • t.2⟩
      left_inv := by rintro ⟨i,t⟩; simp
      right_inv := by rintro ⟨i,t⟩; simp }
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,t⟩
    change (⟨i, (1 : D.N n) • t⟩ : D.Cosets n) = ⟨i,t⟩
    rw [one_smul]
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨i,t⟩
    change (⟨i,(a*b) • t⟩ : D.Cosets n) = ⟨i,a • b • t⟩
    rw [mul_smul]

theorem inH (n : ℕ) (a : D.N n) (i : A.I)
    (ha : D.perm n a ⟨i,QuotientGroup.mk 1⟩ = ⟨i,QuotientGroup.mk 1⟩) :
    a ∈ D.H n i := by
  have h : (QuotientGroup.mk (a*1) : D.N n ⧸ D.H n i) = QuotientGroup.mk 1 :=
    (sigma_mk_injective (i := i) ha)
  simpa using QuotientGroup.eq.mp h.symm

theorem kill (n : ℕ) (a : D.N (n+1)) (ha : ∀ t, D.perm (n+1) a t = t) :
    D.h n a = 1 := by
  by_cases h : a = 1
  · rw [h, map_one]
  by_cases hz : a = D.z (n+1)
  · rw [hz, D.hz]
  obtain ⟨w,hw⟩ := D.nonempty (n+1) a h hz
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (D.live (n+1) a w hw).1
  exact (lt_irrefl i (D.above (n+1) i a (D.inH _ a i (ha _)) w hw i hi)).elim

abbrev Ind (A : Alphabet) := Finset A.I × A.I

def freshLetter (j : Ind A) : A.I := (A.fresh j.1 j.2).choose

theorem freshSpec (j : Ind A) :
    j.2 < freshLetter j ∧ ∀ a ∈ j.1, A.c a (freshLetter j) = none :=
  (A.fresh j.1 j.2).choose_spec

theorem event_commute (n : ℕ) (a : D.N n) :
    ∀ᶠ j : Ind A in atTop, D.x n (freshLetter j) * a = a * D.x n (freshLetter j) := by
  obtain ⟨i⟩ := A.ne
  filter_upwards [eventually_ge_atTop ((D.letters n a, i) : Ind A)] with j hj
  exact D.commute n _ a (fun _ hw _ hi => (freshSpec j).2 _ (hj.1 (D.mem_letters hw hi)))

theorem event_fix (n : ℕ) (t : D.Cosets n) :
    ∀ᶠ j : Ind A in atTop, D.perm n (D.x n (freshLetter j)) t = t := by
  obtain ⟨i,t⟩ := t
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective t
  filter_upwards [D.event_commute n a, eventually_ge_atTop ((∅,i) : Ind A)] with j h hj
  let x := D.x n (freshLetter j)
  have hv : x ∈ D.H n i := D.xin n i _ (lt_of_le_of_lt hj.2 (freshSpec j).1)
  have hm : (QuotientGroup.mk (x*a) : D.N n ⧸ D.H n i) = QuotientGroup.mk a := by
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    rw [show x * a = a * x from h, inv_mul_cancel_left]
    exact hv
  exact congrArg (fun u => (⟨i,u⟩ : D.Cosets n)) hm

def tower (hm : Mixed A R) : Tower where
  N := D.N
  grp := D.grp
  T := D.Cosets
  p := D.perm
  h := D.h
  z := D.z
  nz := D.nz
  kill := D.kill
  detect := by
    intro n B h
    apply D.detect_of_mixed hm n B
    intro i
    obtain ⟨a,ha,h1,hz,hf⟩ := h ⟨i,QuotientGroup.mk 1⟩
    exact ⟨a,ha,h1,hz,D.inH n a i hf⟩
  I := Ind A
  l := atTop
  ne := inferInstance
  x := fun n j => D.x n (freshLetter j)
  xne := fun j => D.xne 0 (freshLetter j)
  bond := fun n j => D.bond n (freshLetter j)
  fixT := D.event_fix
  fixN := D.event_commute

end Groups
end ProdMin
