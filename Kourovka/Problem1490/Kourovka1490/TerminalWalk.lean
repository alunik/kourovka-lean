import Kourovka1490.TerminalString

/-! # Nonzero paths to the last singleton in normalized directions -/

namespace Kourovka1490.Terminal

open Diamond

variable {L F : Type*} [LieRing L] [Field F] [LieAlgebra F L]
  {X Y v : L} {s i n p r : ℕ} {W : ℕ → Submodule F L}

lemma exclude_one {f : F → L} (h : ∀ a b, f a = 0 → f b = 0 → a = b) :
    ∃ a : F, ∀ t, t ≠ a → f t ≠ 0 := by
  by_cases he : ∃ a, f a = 0
  · obtain ⟨a,ha⟩ := he
    exact ⟨a,fun t ht hz => ht (h t a hz ha)⟩
  · exact ⟨0,fun t _ ht => he ⟨t,ht⟩⟩

lemma Run.skip (R : Run W X Y p r) (hi : p < i) (hr : i+1 < r) :
    ∃ a : F, ∀ t, t ≠ a → ∀ v ∈ W i, v ≠ 0 → ⁅v,X+t • Y⁆ ≠ 0 := by
  have d := R.lines i hi (by omega)
  obtain ⟨u,hu,hu0⟩ := gen_line d
  have h (s t : F) (hs : ⁅u,X+s • Y⁆ = 0) (ht : ⁅u,X+t • Y⁆ = 0) : s = t := by
    rw [lie_add,lie_smul] at hs ht
    have hz : (s-t) • ⁅u,Y⁆ = 0 := by
      rw [sub_smul,add_left_cancel (hs.trans ht.symm),sub_self]
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp hz).resolve_right
    intro hy
    rw [hy,smul_zero,add_zero] at hs
    exact R.g.advance R.q (by omega : 0 < i) d
      (by rw [R.lines (i+1) (by omega) hr]; decide) hu hu0 hy hs
  obtain ⟨a,ha⟩ := exclude_one (f := fun t => ⁅u,X+t • Y⁆) h
  refine ⟨a,?_⟩
  intro t ht v hv hv0
  obtain ⟨c,rfl⟩ := line d hu hu0 hv
  rw [smul_lie]
  exact smul_ne_zero (fun hc => hv0 (by rw [hc,zero_smul])) (ha t ht)

variable [Module.Finite F L] [CharP F p]

lemma Run.tail (R : Run W X Y p r) (hi : p < i) (hi' : r-p ≤ i) (he : i+n+1 = r)
    (hn : 2 ≤ n) :
    ∃ a b : F, ∀ t, t ≠ a → t ≠ b → ∀ v ∈ W i, v ≠ 0 → E (X+t • Y) v n ≠ 0 := by
  obtain ⟨a,ha⟩ := R.skip hi (by omega)
  obtain ⟨b,hb⟩ := R.skip (by omega : p < i+1) (by omega)
  refine ⟨a,b,?_⟩
  intro t hta htb v hv hv0
  have hmem := (R.q.shear t).fst
  have h1 := R.g.step i (by omega) _ hv _ hmem
  have h2 := R.g.step (i+1) (by omega) _ h1 _ hmem
  have h20 := hb t htb _ h1 (ha t hta _ hv hv0)
  have hk (j : ℕ) (hj : i+2 ≤ j) (hj' : j < i+2+(n-2)) : Kill W Y j :=
    R.common (by omega) (by omega) (by omega)
  rw [show n = 2+(n-2) by omega, e_add]
  change E (X+t • Y) ⁅⁅v,X+t • Y⁆,X+t • Y⁆ (n-2) ≠ 0
  rw [R.walk_eq (by omega : p < i+2) hk h2 t]
  exact R.walk (by omega : p < i+2) (by omega) hk h2 h20

lemma Run.fix_input (R : Run W X Y p r) (hs : 2 ≤ s) (hsp : s < p) (t : F) :
    E (X+t • Y) (E X Y (s-1)) (p+1-s) = E (X+t • Y) Y p := by
  rw [← shear R.start.quiet t (s-1) (by omega), ← e_add, show s-1+(p+1-s)=p by omega]

lemma Run.power_inj (R : Run W X Y p r) :
    Function.Injective (fun t : F => E (X+t • Y) Y p) := by
  have hp := R.hp
  exact R.start.slope (p := p) (by omega) (by rw [Nat.sub_add_cancel (by omega : 2 ≤ p)]; exact R.det)

lemma Run.power_mem (R : Run W X Y p r) (t : F) :
    E (X+t • Y) Y p ∈ W (p+1) := R.g.mem_E (R.q.shear t) p

lemma Run.enter (R : Run W X Y p r) (hs : 2 ≤ s) (hsp : s ≤ p) :
    ∃ v ∈ W s, ∃ c : F, ∀ t, t ≠ c → E (X+t • Y) v (p+1-s) ≠ 0 := by
  have hp := R.hp
  rcases eq_or_lt_of_le hsp with e | h
  · subst s
    have hdet : Detects W (p-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ p)]; exact R.det
    have hmem := R.start.out.snd
    rw [Nat.sub_add_cancel (by omega : 2 ≤ p)] at hmem
    refine ⟨_,hmem,0,?_⟩
    intro t _
    rw [show p+1-p=1 by omega]
    change ⁅⁅E X Y (p-2),Y⁆,X+t • Y⁆ ≠ 0
    rw [lie_add,lie_smul,bY R.start.quiet (by omega),smul_zero,add_zero]
    exact R.start.f_ne hdet
  · have hmem := R.g.mem_E R.q (s-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hmem
    obtain ⟨c,hc⟩ := exclude_one (f := fun t : F => E (X+t • Y) Y p)
      (fun _ _ ha hb => R.power_inj (ha.trans hb.symm))
    refine ⟨_,hmem,c,?_⟩
    intro t ht
    rw [R.fix_input hs h]
    exact hc t ht

/-- A single fixed input works in every normalized direction except at
most three, irrespective of which side of the double the input lies on. -/
theorem Run.good (R : Run W X Y p r) (he : s+p = r) :
    ∃ v ∈ W s, ∃ B : Finset F, B.card ≤ 3 ∧
      ∀ t ∉ B, E (X+t • Y) v (p-1) ≠ 0 := by
  classical
  have hp := R.hp
  have hr := R.hr
  have hcard (a b c : F) : ({a,b,c} : Finset F).card ≤ 3 := by
    have h1 := Finset.card_insert_le a ({b,c} : Finset F)
    have h2 := Finset.card_insert_le b ({c} : Finset F)
    rw [Finset.card_singleton] at h2
    omega
  by_cases hsp : s ≤ p
  · obtain ⟨v,hv,c,hc⟩ := R.enter (by omega : 2 ≤ s) hsp
    obtain ⟨a,b,hab⟩ := R.tail (by omega : p < p+1) (by omega)
      (by omega : p+1+(s-2)+1=r) (by omega)
    refine ⟨v,hv,{a,b,c},hcard a b c,?_⟩
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    have hm := e_mem R.g (R.q.shear t).fst (by omega : 0 < s) hv (p+1-s)
    rw [show s+(p+1-s)=p+1 by omega] at hm
    rw [show p-1=p+1-s+(s-2) by omega,e_add]
    exact hab t ht.1 ht.2.1 _ hm (hc t ht.2.2)
  · obtain ⟨v,hv,hv0⟩ := gen_line (R.lines s (by omega) (by omega))
    obtain ⟨a,b,hab⟩ := R.tail (by omega : p < s) (by omega)
      (by omega : s+(p-1)+1=r) (by omega)
    refine ⟨v,hv,{a,b,b},hcard a b b,?_⟩
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    exact hab t ht.1 ht.2.1 v hv hv0

end Kourovka1490.Terminal
