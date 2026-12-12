import ProdMin.StrongBase
import ProdMin.Color
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

/-!
Encoding a finite colour matrix in a single colour. The indices of a tuple
are recovered by inspecting a fixed finite set of bits of each vertex.
-/
noncomputable section
namespace ProdMin
open Cardinal Order Set Function
open scoped Classical

def Rectangles (I : Type) [LinearOrder I] : Prop :=
  ∃ c : I → I → I, ∀ (m : ℕ) (S : Set (Fin m → I)),
    (∀ x : I, ∃ f ∈ S, StrictMono f ∧ ∀ i, x < f i) →
    ∀ (D : I → Finset I) (γ : I), ∃ f ∈ S, ∃ g ∈ S, StrictMono f ∧ StrictMono g ∧
    (∀ i j, f i < g j) ∧ ∀ i j, f i ∉ D (g j) ∧ c (f i) (g j) = γ

namespace Amplification
variable {I K : Type}

def bits (e : I ↪ Set K) (s : Finset K) (x : I) := s.filter (fun k => k ∈ e x)

theorem separate [Nonempty K] (e : I ↪ Set K) {m : ℕ} (f : Fin m → I)
    (hf : Injective f) : ∃ s, Injective (bits e s ∘ f) := by
  classical
  have h (p : Fin m × Fin m) : ∃ k : K, (k ∈ e (f p.1) ↔ k ∈ e (f p.2)) → p.1 = p.2 := by
    by_contra! h
    have h' := hf (e.injective (Set.ext (fun k => (h k).1)))
    exact (h (Classical.arbitrary K)).2 h'
  choose pick hpick using h
  refine ⟨Finset.univ.image pick, ?_⟩
  intro i j hij
  apply hpick (i,j)
  have hk : pick (i,j) ∈ Finset.univ.image pick := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he := Finset.ext_iff.mp hij (pick (i,j))
  simpa [Function.comp_apply, bits, hk] using he

abbrev Code (K : Type) := Finset K × Finset (Finset K × Finset K × Colour)

def read (q : Code K) (x y : Finset K) : Colour :=
  if h : ∃ t, (x,y,t) ∈ q.2 then h.choose else none

def table {m : ℕ} (s : Finset K) (p : Fin m → Finset K)
    (C : Fin m → Fin m → Colour) : Code K :=
  (s, Finset.univ.image fun ij : Fin m × Fin m => (p ij.1,p ij.2,C ij.1 ij.2))

theorem read_table {m : ℕ} (s : Finset K) (p : Fin m → Finset K) (hp : Injective p)
    (C : Fin m → Fin m → Colour) (i j : Fin m) :
    read (table s p C) (p i) (p j) = C i j := by
  unfold read
  have he : ∃ t, (p i,p j,t) ∈ (table s p C).2 :=
    ⟨C i j, Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩
  rw [dite_eq_left he]
  obtain ⟨⟨a,b⟩, _, ht⟩ := Finset.mem_image.mp he.choose_spec
  simp only [Prod.mk.injEq] at ht
  exact ht.2.2.symm.trans (congrArg₂ C (hp ht.1) (hp ht.2.1))

theorem code_card [Infinite K] : #(Code K) ≤ #K := by
  have hk := aleph0_le_mk K
  have hc : #Colour ≤ #K := (mk_le_aleph0_iff.mpr inferInstance).trans hk
  simp only [Code, mk_prod, lift_id, mk_finset_of_infinite]
  exact (mul_le_mul' le_rfl ((mul_le_mul' le_rfl ((mul_le_mul' le_rfl hc).trans
    (mul_eq_self hk).le)).trans (mul_eq_self hk).le)).trans (mul_eq_self hk).le

theorem signature_card [Infinite K] (m : ℕ) :
    #(Finset K × (Fin m → Finset K)) ≤ #K := by
  have hk := aleph0_le_mk K
  simp only [mk_prod, lift_id, mk_arrow, mk_finset_of_infinite, mk_fintype (Fin m), Fintype.card_fin]
  exact (mul_le_mul' le_rfl (power_nat_le hk)).trans (mul_eq_self hk).le

variable [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I] [Nonempty I] [NoMaxOrder I]

theorem thin [Infinite K] (hk : #K < #I) (e : I ↪ Set K)
    (m : ℕ) (S : Set (Fin m → I)) (hS : ∀ x : I, ∃ f ∈ S, StrictMono f ∧ ∀ i, x < f i) :
    ∃ (s : Finset K) (p : Fin m → Finset K), Injective p ∧
      ∀ x : I, ∃ f ∈ S, (bits e s ∘ f = p) ∧ StrictMono f ∧ ∀ i, x < f i := by
  choose f hmem hmono hgt using hS
  choose s hs using fun a => separate e (f a) (hmono a).injective
  obtain ⟨⟨u,p⟩, hu⟩ := Strong.often ((signature_card (K := K) m).trans_lt hk)
    (fun a => (s a, bits e (s a) ∘ f a))
  obtain ⟨a,_,ha⟩ := hu (Classical.arbitrary I)
  have eqa : bits e (s a) ∘ f a = p := congrArg Prod.snd ha
  refine ⟨u,p, eqa ▸ hs a, ?_⟩
  intro x
  obtain ⟨b, hxb, hb⟩ := hu x
  refine ⟨f b,hmem b,?_,hmono b,fun i => hxb.trans (hgt b i)⟩
  obtain ⟨hb1,hb2⟩ := Prod.mk.inj hb
  rw [← hb1]
  exact hb2

end Amplification
open Amplification

theorem amplify {I : Type} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
    [Nonempty I] [NoMaxOrder I] (h : #I = succ ℵ₁) (D : I → Finset I)
    (hD : ∀ (s : Finset I) (x : I), ∃ y, x < y ∧ D y = s)
    (hr : Rectangles I) : Nonempty Alphabet := by
  classical
  let K := (ℵ₁ : Cardinal.{0}).out
  have hK : #K = ℵ₁ := mk_out _
  have hinf : Infinite K := aleph0_le_mk_iff.mp (hK.symm ▸ aleph0_lt_aleph_one.le)
  have hk : #K < #I := by rw [hK, h]; exact lt_succ _
  have hc : #I ≤ #(Set K) := by
    rw [h, mk_set, hK]
    exact succ_le_of_lt (cantor _)
  obtain ⟨e⟩ := (le_def _ _).mp hc
  obtain ⟨code⟩ := (le_def (Code K) I).mp (code_card.trans hk.le)
  obtain ⟨c, hc⟩ := hr
  let first (x y : I) : Colour :=
    if x ∈ D y then none else
      let q := invFun code (c x y)
      read q (bits e q.1 x) (bits e q.1 y)
  let col (x y : I) := if x < y then first x y else if y < x then first y x else none
  have h0 : ℵ₀ < #I := (aleph0_le_mk K).trans_lt hk
  refine ⟨⟨I, inferInstance, inferInstance, inferInstance, ?_, col, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    apply Strong.bound
    exact (mk_le_aleph0_iff.mpr (countable_coe_iff.mpr hs)).trans_lt h0
  · intro x y
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · simp [col,hxy,hxy.not_gt]
    · rw [hxy]
    · simp [col,hxy,hxy.not_gt]
  · intro x
    simp [col]
  · intro s x
    obtain ⟨z,hz⟩ := Strong.bound (s := (s : Set I))
      ((mk_le_aleph0_iff.mpr inferInstance).trans_lt h0)
    obtain ⟨y,hy,he⟩ := hD s (max x z)
    refine ⟨y, (le_max_left _ _).trans_lt hy, ?_⟩
    intro a ha
    have hlt := (hz a ha).trans ((le_max_right _ _).trans_lt hy)
    simp [col, hlt, first, he, ha]
  · intro m S hS C
    obtain ⟨s,p,hp,hthin⟩ := thin hk e m S hS
    let S' := {f : Fin m → I | f ∈ S ∧ bits e s ∘ f = p}
    have hs' : ∀ x : I, ∃ f ∈ S', StrictMono f ∧ ∀ i, x < f i := by
      intro x
      obtain ⟨f,hf,hb,hsm,hgt⟩ := hthin x
      exact ⟨f,⟨hf,hb⟩,hsm,hgt⟩
    obtain ⟨f,⟨hf,hfb⟩,g,⟨hg,hgb⟩,hf',hg',hlt,hm⟩ :=
      hc m S' hs' D (code (table s p C))
    refine ⟨f,hf,g,hg,hf',hg',hlt,?_⟩
    intro i j
    obtain ⟨hno,he⟩ := hm i j
    simp only [col, hlt i j, ite_true, first, ite_eq_right hno, he, leftInverse_invFun code.injective _]
    change read (table s p C) (bits e s (f i)) (bits e s (g j)) = C i j
    rw [show bits e s (f i) = p i from congrFun hfb i,
        show bits e s (g j) = p j from congrFun hgb j, read_table s p hp]

end ProdMin
