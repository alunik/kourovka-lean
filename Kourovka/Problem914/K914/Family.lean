import K914.Local
import K914.Pair

/-! Subproducts, exactness, cores and coordinates for a minimal counterexample. -/

set_option autoImplicit false
namespace K914
open scoped commutatorElement
universe u v
variable {G : Type u} [Group G] {D : Type v} [Group D] {ι : Type} {π : Set ℕ}

/-- The order of the inputs is chosen to state the rewriting rule directly. -/
def Swap (A B : Subgroup G) : Prop :=
  ∀ b ∈ B, ∀ a ∈ A, ∃ a' ∈ A, ∃ b' ∈ B, b*a = a'*b'

structure Family (π : Set ℕ) (F : ι → Subgroup G) : Prop where
  ab (i : ι) : ∀ a ∈ F i, ∀ b ∈ F i, Commute a b
  torsion (i : ι) : ∀ a ∈ F i, PiElem π a
  swap (i j : ι) : Swap (F i) (F j)

def rest (F : ι → Subgroup G) (i : ι) : Subgroup G :=
  ⨆ j : {j // j ≠ i}, F j.val

variable {F : ι → Subgroup G}

theorem le_rest {i j : ι} (h : j ≠ i) : F j ≤ rest F i :=
  le_iSup (fun k : {k // k ≠ i} => F k.val) ⟨j,h⟩

theorem Swap.fact {A B : Subgroup G} (hs : Swap A B) :
    ∀ g ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, g = a*b := by
  let U : Subgroup G :=
    { carrier := {g | ∃ a ∈ A, ∃ b ∈ B, g = a*b}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (one_mul _).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨x,hx,y,hy,rfl⟩
        obtain ⟨c,hc,d,hd,he⟩ := hs b hb x hx
        exact ⟨a*c,A.mul_mem ha hc,d*y,B.mul_mem hd hy,by
          rw [mul_assoc, ← mul_assoc b, he, mul_assoc c, mul_assoc]⟩
      inv_mem' := by
        rintro _ ⟨a,ha,b,hb,rfl⟩
        rw [mul_inv_rev]
        exact hs _ (B.inv_mem hb) _ (A.inv_mem ha) }
  have hu : A ⊔ B ≤ U := sup_le
    (fun a ha => ⟨a,ha,1,B.one_mem,(mul_one _).symm⟩)
    (fun b hb => ⟨1,A.one_mem,b,hb,(one_mul _).symm⟩)
  exact fun g hg => hu hg

theorem Swap.symm {A B : Subgroup G} (h : Swap A B) : Swap B A := by
  intro a ha b hb
  obtain ⟨x,hx,y,hy,he⟩ := h _ (B.inv_mem hb) _ (A.inv_mem ha)
  exact ⟨_,B.inv_mem hy,_,A.inv_mem hx,by simpa using congrArg Inv.inv he⟩

theorem Family.reindex (h : Family π F) {κ : Type} (g : κ → ι) :
    Family π (fun i => F (g i)) :=
  ⟨fun i => h.ab (g i), fun i => h.torsion (g i), fun i j => h.swap (g i) (g j)⟩

theorem Family.map (h : Family π F) (f : G →* D) :
    Family π (fun i => (F i).map f) where
  ab := by
    rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (h.ab i x hx y hy).map f
  torsion := by
    rintro i _ ⟨x,hx,rfl⟩
    exact (h.torsion i x hx).map f
  swap := by
    rintro i j _ ⟨b,hb,rfl⟩ _ ⟨a,ha,rfl⟩
    obtain ⟨a',ha',b',hb',he⟩ := h.swap i j _ hb _ ha
    exact ⟨_,⟨a',ha',rfl⟩,_,⟨b',hb',rfl⟩,by rw [← map_mul,he,map_mul]⟩

theorem Family.restrict (h : Family π F) (H : Subgroup G) (hle : ∀ i, F i ≤ H) :
    Family π (fun i => (F i).subgroupOf H) where
  ab i a ha b hb := Subtype.ext (h.ab i a ha b hb).eq
  torsion i a ha := PiElem.of_map H.subtype H.subtype_injective (h.torsion i a ha)
  swap := by
    intro i j b hb a ha
    obtain ⟨a',ha',b',hb',he⟩ := h.swap i j b hb a ha
    exact ⟨⟨a',hle i ha'⟩,ha',⟨b',hle j hb'⟩,hb',Subtype.ext he⟩

theorem Family.swap_rest (h : Family π F) (i : ι) : Swap (F i) (rest F i) := by
  intro b hb
  refine Subgroup.iSup_induction (fun j : {j // j ≠ i} => F j.val)
    (C := fun b => ∀ a ∈ F i, ∃ a' ∈ F i, ∃ b' ∈ rest F i, b*a = a'*b') hb ?_ ?_ ?_
  · intro j x hx a ha
    obtain ⟨c,hc,d,hd,he⟩ := h.swap i j.val _ hx _ ha
    exact ⟨c,hc,d,le_rest j.property hd,he⟩
  · exact fun a ha => ⟨a,ha,1,Subgroup.one_mem _,by simp⟩
  · intro x y hx hy a ha
    obtain ⟨c,hc,d,hd,he⟩ := hy _ ha
    obtain ⟨u,hu,v,hv,hw⟩ := hx _ hc
    exact ⟨u,hu,v*d,(rest F i).mul_mem hv hd,by rw [mul_assoc,he,← mul_assoc,hw,mul_assoc]⟩

theorem sup_rest (F : ι → Subgroup G) (i : ι) : F i ⊔ rest F i = ⨆ j, F j := by
  refine le_antisymm (sup_le (le_iSup F i) (iSup_le fun k => le_iSup F k.val)) ?_
  refine iSup_le fun j => ?_
  by_cases e : j = i
  · exact e ▸ le_sup_left
  · exact (le_rest e).trans le_sup_right

/-- An exact configuration after passing to the radical quotient. -/
structure Reduced (π : Set ℕ) (F : ι → Subgroup G) : Prop extends Family π F where
  full : iSup F = ⊤
  clean (N : Subgroup G) [N.Normal] : LocalPi π N → N = ⊥
  small (i : ι) : LocalPi π (rest F i)

namespace Reduced
variable (h : Reduced π F)
include h

theorem first (i : ι) (g : G) : ∃ a ∈ F i, ∃ r ∈ rest F i, g = a*r :=
  (h.toFamily.swap_rest i).fact g (by rw [sup_rest,h.full]; trivial)

theorem last (i : ι) (g : G) : ∃ r ∈ rest F i, ∃ a ∈ F i, g = r*a :=
  (h.toFamily.swap_rest i).symm.fact g (by rw [sup_comm,sup_rest,h.full]; trivial)

theorem kill (i : ι) (x : G) (hc : ∀ b ∈ F i, b*x*b⁻¹ ∈ rest F i) : x = 1 := by
  let N : Subgroup G :=
    { carrier := {z | ∀ g : G, g*z*g⁻¹ ∈ rest F i}
      one_mem' := by simp
      mul_mem' := by
        intro z w hz hw g
        simpa [mul_assoc] using (rest F i).mul_mem (hz g) (hw g)
      inv_mem' := by
        intro z hz g
        simpa [mul_assoc] using (rest F i).inv_mem (hz g) }
  have : N.Normal := ⟨by
    intro z hz y g
    simpa [mul_assoc] using hz (g*y)⟩
  have hl : N ≤ rest F i := fun z hz => by simpa using hz 1
  have hx : x ∈ N := by
    intro g
    obtain ⟨r,hr,b,hb,rfl⟩ := h.last i g
    simpa [mul_assoc] using (rest F i).mul_mem
      ((rest F i).mul_mem hr (hc b hb)) ((rest F i).inv_mem hr)
  exact Subgroup.mem_bot.mp (h.clean N ((h.small i).mono hl) ▸ hx)

theorem disjoint (i : ι) : Disjoint (F i) (rest F i) := by
  refine Subgroup.disjoint_def.mpr fun {x} hx hr => h.kill i x ?_
  intro b hb
  rwa [(h.ab i _ hb _ hx).eq,mul_inv_cancel_right]

theorem core {i j : ι} (hij : i ≠ j) :
    ∀ a ∈ F i, (∀ b ∈ F j, b*a*b⁻¹ ∈ F i) → a = 1 := by
  intro a _ hc
  exact h.kill j a (fun b hb => le_rest hij (hc b hb))

theorem unique {i : ι} {a a' r r' : G} (ha : a ∈ F i) (ha' : a' ∈ F i)
    (hr : r ∈ rest F i) (hr' : r' ∈ rest F i) (he : a*r = a'*r') : a = a' := by
  have hx : a'⁻¹*a = r'*r⁻¹ := by
    calc
      _ = a'⁻¹*(a*r)*r⁻¹ := by group
      _ = _ := by rw [he]; group
  have ht := Subgroup.disjoint_def.mp (h.disjoint i)
    ((F i).mul_mem ((F i).inv_mem ha') ha) (hx.symm ▸ (rest F i).mul_mem hr' ((rest F i).inv_mem hr))
  exact (inv_mul_eq_one.mp ht).symm

theorem fixed {i j : ι} (hij : i ≠ j) {a b : G} (ha : a ∈ F i) (hb : b ∈ F j)
    (hf : a⁻¹*b*a ∈ rest F i) : Commute a b := by
  obtain ⟨u,hu,v,hv,he⟩ := h.swap i j _ hb _ ha
  have heq : a*(a⁻¹*b*a) = u*v := by simpa [mul_assoc] using he
  have heu := h.unique ha hu hf (le_rest hij.symm hv) heq
  subst u
  have hn := pair_derived_inf_right (h.ab i) (h.ab j) (h.swap i j).fact (h.core hij) (h.core hij.symm)
  have hm : ⁅a⁻¹,b⁆ ∈ ⁅F i ⊔ F j, F i ⊔ F j⁆ :=
    Subgroup.commutator_mem_commutator
      ((le_sup_left : F i ≤ F i ⊔ F j) ((F i).inv_mem ha))
      ((le_sup_right : F j ≤ F i ⊔ F j) hb)
  have hba : a⁻¹*b*a = v := by rw [mul_assoc,he,inv_mul_cancel_left]
  rw [commutatorElement_def,inv_inv,hba] at hm
  have hvb : v*b⁻¹ ∈ (⊥ : Subgroup G) := hn ▸ (show v*b⁻¹ ∈ ⁅F i ⊔ F j, F i ⊔ F j⁆ ⊓ F j from
    ⟨hm,(F j).mul_mem hv ((F j).inv_mem hb)⟩)
  rw [mul_inv_eq_one.mp (Subgroup.mem_bot.mp hvb)] at he
  exact he.symm

end Reduced
end K914
