import K131.Defs

open Equiv
noncomputable section
namespace K131
variable {X : Type}

private theorem product_orb_eq {G : PG X} {x y : X} {g : Perm X}
    (hg : g ∈ G) (e : g x = y) : Orb G x = Orb G y := by
  subst y
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k * g⁻¹, G.mul_mem hk (G.inv_mem hg), ?_⟩
    exact congrArg k (g.symm_apply_apply x)
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g, G.mul_mem hk hg, rfl⟩

/-- Recording the component orbit in each position already distinguishes
representatives of different wreath-product orbits. -/
theorem rk_W_inner {X : Type} [Fintype X] (H : PG X) (s : ℕ) :
    rk (W H (Fin s)) ≤ rk H ^ s := by
  classical
  let R := Set.range (Orb (W H (Fin s)))
  let v (x : R) : Fin s → X := x.property.choose
  have hv (x : R) : Orb (W H (Fin s)) (v x) = x.val := x.property.choose_spec
  let label (x : R) (i : Fin s) : Set.range (Orb H) := ⟨Orb H (v x i), v x i, rfl⟩
  have inj : Function.Injective label := by
    intro x y hxy
    apply Subtype.ext
    rw [← hv x, ← hv y]
    have h (i : Fin s) : ∃ g ∈ H, g (v x i) = v y i := by
      have he : Orb H (v x i) = Orb H (v y i) := congrArg Subtype.val (congrFun hxy i)
      change v y i ∈ Orb H (v x i)
      rw [he]
      exact ⟨1, H.one_mem, rfl⟩
    choose f hf ef using h
    exact product_orb_eq (act_mem 1 hf) (funext ef)
  simpa only [rk, Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective label inj

/-- Choose one distinct orbit of regular triples for each coordinate. The
unordered set of the labels can be recovered after any wreath action. -/
theorem rich_W {X : Type} [Fintype X] {G : PG X} {B : ℕ} (h : Rich G B)
    (s : ℕ) (hs : 0 < s) : Rich (W G (Fin s)) (B.choose s) := by
  classical
  let _ : NeZero s := ⟨hs.ne'⟩
  obtain ⟨t, ht⟩ := h
  let D := (Finset.univ : Finset (Fin B)).powersetCard s
  have hD : D.card = B.choose s := by simp [D, Finset.card_powersetCard]
  let E : Fin (B.choose s) ≃ D := (Finset.equivFinOfCardEq hD).symm
  have he (i : Fin (B.choose s)) : (E i).val.card = s :=
    (Finset.mem_powersetCard.mp (E i).property).2
  let e (i : Fin (B.choose s)) : Fin s ≃ (E i).val := (Finset.equivFinOfCardEq (he i)).symm
  let label (i : Fin (B.choose s)) (p : Fin s) : Fin B := (e i p).val
  refine ⟨fun i u p => t (label i p) u, ?_⟩
  intro i j g hg hmap
  obtain ⟨σ, f, hf, eg⟩ := mem_W.mp hg
  have match_at (p : Fin s) : label i (σ p) = label j p ∧ f p = 1 := by
    apply ht _ _ _ (hf p)
    intro u
    exact (eg (fun q => t (label i q) u) p).symm.trans (congrFun (hmap u) p)
  have eq : i = j := by
    apply E.injective
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := (e i).surjective ⟨x, hx⟩
      obtain ⟨q, rfl⟩ := σ.surjective p
      have hx' : label i (σ q) = x := congrArg Subtype.val hp
      rw [← hx', (match_at q).1]
      exact (e j q).property
    · intro hx
      obtain ⟨p, hp⟩ := (e j).surjective ⟨x, hx⟩
      have hx' : label j p = x := congrArg Subtype.val hp
      rw [← hx', ← (match_at p).1]
      exact (e i (σ p)).property
  subst j
  refine ⟨rfl, ?_⟩
  ext v p
  have hp : σ p = p := (e i).injective (Subtype.ext (match_at p).1)
  rw [eg, (match_at p).2, hp]
  rfl

private theorem product_pullback {G : PG X} {x : X} {g k : Perm X}
    (hg : g ∈ G) (hk : k ∈ stab G (g x)) : g⁻¹ * k * g ∈ stab G x := by
  obtain ⟨hk, he⟩ := mem_stab.mp hk
  refine ⟨G.mul_mem (G.mul_mem (G.inv_mem hg) hk) hg, ?_⟩
  change g.symm (k (g x)) = x
  rw [he, g.symm_apply_apply]

private theorem product_stab_le {G : PG X} {x y : X} {g : Perm X}
    (hg : g ∈ G) (hle : stab G x ≤ stab G y) : stab G (g x) ≤ stab G (g y) := by
  intro k hk
  have hy := (mem_stab.mp (hle (product_pullback hg hk))).2
  change g.symm (k (g y)) = y at hy
  exact ⟨(mem_stab.mp hk).1, g.symm_apply_eq.mp hy⟩

/-- Equality of point stabilisers is an invariant equivalence. If it is
universal, each point stabiliser acts trivially everywhere. -/
private theorem product_stab_inj {G : PG X} (hG : Prim G) (a : X)
    (ha : ∃ u, 1 < wt (stab G a) u) : Function.Injective (stab G) := by
  intro x y hxy
  by_contra hne
  have all_eq : ∀ p q, stab G p = stab G q := by
    refine hG.2 (fun p q => stab G p = stab G q) ?_ ?_ ⟨x, y, hne, hxy⟩
    · exact ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩
    · intro g hg p q he
      exact le_antisymm (product_stab_le hg (le_of_eq he))
        (product_stab_le hg (le_of_eq (Eq.symm he)))
  obtain ⟨u, hu⟩ := ha
  have fixed (z : Orb (stab G a) u) : z.val = u := by
    obtain ⟨g, hg, eg⟩ := z.property
    rw [all_eq a u] at hg
    exact eg.symm.trans (mem_stab.mp hg).2
  let _ : Subsingleton (Orb (stab G a) u) :=
    ⟨fun z w => Subtype.ext ((fixed z).trans (fixed w).symm)⟩
  have hw : wt (stab G a) u = 1 :=
    Nat.card_of_subsingleton (α := Orb (stab G a) u) ⟨u, 1, (stab G a).one_mem, rfl⟩
  exact (Nat.ne_of_lt hu) hw.symm

/-- Conjugate finite point stabilisers cannot contain one another properly. -/
private theorem product_mover [Fintype X] {G : PG X} (hG : Prim G) (a : X)
    (ha : ∃ u, 1 < wt (stab G a) u) {x y : X} (hne : x ≠ y) :
    ∃ k ∈ stab G x, k y ≠ y := by
  classical
  obtain ⟨g, hg, rfl⟩ := hG.1 x y
  by_contra! h
  have hle : stab G x ≤ stab G (g x) := by
    intro k hk
    exact ⟨(mem_stab.mp hk).1, h k hk⟩
  let f : stab G (g x) → stab G x :=
    fun k => ⟨g⁻¹ * k.val * g, product_pullback hg k.property⟩
  have inj : Function.Injective f := by
    intro k l e
    have eq : g⁻¹ * k.val * g = g⁻¹ * l.val * g := congrArg Subtype.val e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel eq))
  exact hne (product_stab_inj hG a ha
    (Subgroup.eq_of_le_of_card_ge hle (Nat.card_le_card_of_injective f inj)))

/-- On one coordinate line, invariance and a nontrivial pair imply universality. -/
private theorem product_line {G : PG X} (hG : Prim G) [Fintype X] (a : X)
    (ha : ∃ u, 1 < wt (stab G a) u) {s : ℕ}
    (r : (Fin s → X) → (Fin s → X) → Prop) (hr : Equivalence r)
    (hinv : ∀ g ∈ W G (Fin s), ∀ x y, r x y → r (g x) (g y))
    {x y : Fin s → X} (hxy : r x y) {i : Fin s} (hi : x i ≠ y i) :
    ∀ z w : X, r (Function.update y i z) (Function.update y i w) := by
  classical
  let push (g : Perm X) := act (1 : Perm (Fin s)) (fun j => if j = i then g else 1)
  have hpush (g : Perm X) (hg : g ∈ G) : push g ∈ W G (Fin s) := by
    apply act_mem
    intro j
    split
    · exact hg
    · exact G.one_mem
  have push_apply (g : Perm X) (v : Fin s → X) :
      push g v = Function.update v i (g (v i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [push, act]
    · simp [push, act, hj]
  refine hG.2 (fun z w => r (Function.update y i z) (Function.update y i w)) ?_ ?_ ?_
  · exact ⟨fun _ => hr.refl _, fun h => hr.symm h, fun h k => hr.trans h k⟩
  · intro g hg z w h
    have hh := hinv (push g) (hpush g hg) _ _ h
    simpa only [push_apply, Function.update_self, Function.update_idem] using hh
  · obtain ⟨k, hk, hmove⟩ := product_mover hG a ha hi
    obtain ⟨hk, e⟩ := mem_stab.mp hk
    have hh := hinv (push k) (hpush k hk) _ _ hxy
    rw [push_apply, e, Function.update_eq_self, push_apply] at hh
    refine ⟨y i, k (y i), Ne.symm hmove, ?_⟩
    simpa only [Function.update_eq_self] using hr.trans (hr.symm hxy) hh

/-- The full product action is primitive for a primitive component with
nontrivial point stabiliser. -/
theorem prim_W {X : Type} [Fintype X] {G : PG X} (hG : Prim G) (a : X)
    (ha : ∃ u, 1 < wt (stab G a) u) (s : ℕ) (hs : 0 < s) : Prim (W G (Fin s)) := by
  classical
  let _ : NeZero s := ⟨hs.ne'⟩
  constructor
  · intro x y
    choose f hf ef using fun i => hG.1 (x i) (y i)
    exact ⟨act 1 f, act_mem 1 hf, funext ef⟩
  intro r hr hinv hpair
  obtain ⟨x, y, hne, hxy⟩ := hpair
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have line := product_line hG a ha r hr hinv hxy hi
  -- Transport the whole line to any position and any fixed background.
  have step (u v : Fin s → X) (j : Fin s) (he : ∀ k, k ≠ j → u k = v k) : r u v := by
    let σ : Perm (Fin s) := Equiv.swap i j
    have hσ : σ j = i := Equiv.swap_apply_right i j
    choose f hf ef using fun k => hG.1 (y (σ k)) (u k)
    have e₁ : act σ f (Function.update y i (y i)) = u := by
      rw [Function.update_eq_self]
      exact funext ef
    have e₂ : act σ f (Function.update y i ((f j).symm (v j))) = v := by
      funext k
      change f k (Function.update y i ((f j).symm (v j)) (σ k)) = v k
      by_cases h : k = j
      · subst k
        rw [hσ, Function.update_self, Equiv.apply_symm_apply]
      · have hk : σ k ≠ i := fun hki => h (σ.injective (hki.trans hσ.symm))
        rw [Function.update_of_ne hk, ef, he k h]
    have hh := hinv (act σ f) (act_mem σ hf) _ _ (line (y i) ((f j).symm (v j)))
    rwa [e₁, e₂] at hh
  -- Change finitely many coordinates one at a time.
  intro u v
  have go (A : Finset (Fin s)) : r u (fun k => if k ∈ A then v k else u k) := by
    induction A using Finset.induction_on with
    | empty => simpa using hr.refl u
    | @insert j A hj ih =>
      refine hr.trans ih (step _ _ j ?_)
      intro k hk
      simp [hk]
  simpa using go Finset.univ

end K131
