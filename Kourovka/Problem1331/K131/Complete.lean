import K131.Statement
open Equiv
noncomputable section
namespace K131
variable {X : Type} [Fintype X] {G : PG X}

omit [Fintype X] in
theorem self_orb (G : PG X) (x : X) : x ∈ Orb G x := ⟨1, G.one_mem, rfl⟩

theorem moved_iff {x : X} : 1 < wt G x ↔ ∃ g ∈ G, g x ≠ x := by
  classical
  let _ : Nonempty (Orb G x) := ⟨⟨x, self_orb G x⟩⟩
  have hpos : 0 < wt G x := Nat.card_pos
  constructor
  · intro h
    by_contra! hn
    have hsub : Subsingleton (Orb G x) := by
      have hv (v : Orb G x) : v.val = x := by
        obtain ⟨g,hg,he⟩ := v.property
        exact he.symm.trans (hn g hg)
      exact ⟨fun v w => Subtype.ext ((hv v).trans (hv w).symm)⟩
    have : wt G x = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
    omega
  · rintro ⟨g,hg,he⟩
    by_contra! h
    have hs := (Nat.card_eq_one_iff_unique.mp (show Nat.card (Orb G x) = 1 from
      (show wt G x = 1 by omega))).1
    exact he (congrArg Subtype.val (hs.elim (⟨g x, g, hg, rfl⟩ : Orb G x)
      ⟨x, self_orb G x⟩))

theorem large_exists (G : PG X) (a : X) : ∃ x, Largest G x := by
  obtain ⟨u,_,h⟩ := Finset.exists_max_image Finset.univ (wt G)
    ⟨a, Finset.mem_univ _⟩
  exact ⟨u, fun y => h y (Finset.mem_univ y)⟩

omit [Fintype X] in
theorem long_move {n : ℕ} (h : Long G (n+1)) : ∃ u, 1 < wt G u := by
  rw [Long] at h
  obtain ⟨u,hu,_⟩ := h
  exact ⟨u,hu⟩

theorem card_drop {x : X} (h : 1 < wt G x) :
    Nat.card (stab G x) < Nat.card G := by
  let i : stab G x → G := fun g => ⟨g.val,(mem_stab.mp g.property).1⟩
  have hi : Function.Injective i := fun g h e => Subtype.ext (congrArg (fun v : G => v.val) e)
  refine lt_of_le_of_ne (Nat.card_le_card_of_injective _ hi) ?_
  intro e
  obtain ⟨g,hg,hm⟩ := moved_iff.mp h
  obtain ⟨v,he⟩ := ((Nat.bijective_iff_injective_and_card i).mpr ⟨hi, e⟩).2 ⟨g,hg⟩
  have hv : v.val = g := congrArg Subtype.val he
  exact hm (hv ▸ (mem_stab.mp v.property).2)

theorem full_run (G : PG X) : ∃ m, Run G m := by
  classical
  generalize eN : Nat.card G = N
  induction N using Nat.strong_induction_on generalizing G
  rename_i N ih
  by_cases e : G = ⊥
  · exact ⟨0, by rw [Run, e]⟩
  obtain ⟨g,hg,hne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr e)
  have : g ≠ 1 := fun h => hne (by rw [h]; exact Subgroup.one_mem _)
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ x := by
    by_contra! h
    exact this (Equiv.ext h)
  obtain ⟨u,hu⟩ := large_exists G x
  have hmove := lt_of_lt_of_le (moved_iff.mpr ⟨g,hg,hx⟩) (hu x)
  obtain ⟨m,hm⟩ := ih _ ((card_drop hmove).trans_eq eN) (stab G u) rfl
  exact ⟨m+1, by rw [Run]; exact ⟨u,hmove,hu,hm⟩⟩


theorem extend_prefix {n : ℕ} (h : Long G n) : ∃ m ≥ n, Run G m := by
  induction n generalizing G with
  | zero =>
    obtain ⟨m,hm⟩ := full_run G
    exact ⟨m, Nat.zero_le _, hm⟩
  | succ n ih =>
    rw [Long] at h
    obtain ⟨x,hx,he,ht⟩ := h
    obtain ⟨m,hm,hr⟩ := ih ht
    exact ⟨m+1, Nat.succ_le_succ hm, by rw [Run]; exact ⟨x,hx,he,hr⟩⟩


theorem free_at_largest {x u : X} (hu : Largest G u)
    (hfree : ∀ g ∈ G, g x = x → g = 1) :
    ∀ g ∈ G, g u = u → g = 1 := by
  classical
  let ev (a : X) (g : G) : Orb G a := ⟨g.val a,g.val,g.property,rfl⟩
  have hin : Function.Injective (ev x) := by
    intro g h he
    have e : g.val x = h.val x := congrArg Subtype.val he
    have : h.val⁻¹ * g.val = 1 := hfree _ (G.mul_mem (G.inv_mem h.property) g.property)
      (by change h.val.symm (g.val x) = x; rw [e]; simp)
    exact Subtype.ext (inv_mul_eq_one.mp this).symm
  have hsurj : Function.Surjective (ev u) := by
    rintro ⟨v,g,hg,e⟩
    exact ⟨⟨g,hg⟩,Subtype.ext e⟩
  let i := Function.surjInv hsurj
  have hi : Function.Injective i := Function.injective_surjInv hsurj
  have eq : Nat.card (Orb G u) = Nat.card G :=
    (Nat.card_le_card_of_injective i hi).antisymm
      ((Nat.card_le_card_of_injective _ hin).trans (hu x))
  have hbij := (Nat.bijective_iff_injective_and_card i).mpr ⟨hi,eq⟩
  have huin : Function.Injective (ev u) := by
    intro a b
    obtain ⟨v,rfl⟩ := hbij.2 a
    obtain ⟨w,rfl⟩ := hbij.2 b
    have h' : Function.RightInverse i (ev u) := Function.rightInverse_surjInv hsurj
    rw [h' v, h' w]
    exact congrArg i
  intro g hg he
  have : (⟨g,hg⟩ : G) = 1 := huin (Subtype.ext he)
  exact congrArg Subtype.val this

theorem no_pair {a : X} {n : ℕ} (h : Long (stab G a) (n+2)) (ht : Trans G)
    (x y : X) : ∃ g ∈ G, g ≠ 1 ∧ g x = x ∧ g y = y := by
  classical
  by_contra! hh
  obtain ⟨p,hp,hpx⟩ := ht a x
  have hfree (g : Perm X) (hg : g ∈ stab G a) (e : g (p.symm y) = p.symm y) : g = 1 := by
    have e' : p * g * p⁻¹ = 1 := by
      by_contra hn
      have ex : (p * g * p⁻¹) x = x := by
        change p (g (p.symm x)) = x
        rw [show p.symm x = a from p.symm_apply_eq.mpr hpx.symm, (mem_stab.mp hg).2,hpx]
      exact hh _ (G.mul_mem (G.mul_mem hp (mem_stab.mp hg).1) (G.inv_mem hp)) hn ex
        (show p (g (p.symm y)) = y by rw [e]; simp)
    have hpg : p * g = p := mul_inv_eq_one.mp e'
    exact mul_left_cancel (show p * g = p * 1 by rw [hpg, mul_one])
  rw [Long] at h
  obtain ⟨u,_,hu,hnext⟩ := h
  obtain ⟨v,hv⟩ := long_move hnext
  obtain ⟨g,hg,hm⟩ := moved_iff.mp hv
  obtain ⟨hg',he⟩ := mem_stab.mp hg
  exact hm (by rw [free_at_largest hu hfree g hg' he]; rfl)

end K131
