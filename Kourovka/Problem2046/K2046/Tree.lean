import K2046.TreeBasic

/-! # Automorphisms of the trivalent tree

Each vertex records the colours of its path to the root, with the most
recent colour first. Folding this list from the right lifts the path.
We first lift paths to show that a locally bijective map is an automorphism,
then to construct such a map from compatible constraints at vertices.
-/

noncomputable section
namespace K2046

/-- Fold the path from the root in an arbitrary set of states. -/
def walk {A : Type*} (a : A) (F : A → C → A) (x : V) : A :=
  x.1.foldr (fun i s => F s i) a

@[simp] theorem walk_root {A : Type*} (a : A) (F : A → C → A) :
    walk a F root = a := rfl

theorem walk_up {A : Type*} (a : A) (F : A → C → A) {x : V} {i : C}
    (h : (step x i).1 = i :: x.1) : walk a F (step x i) = F (walk a F x) i := by
  unfold walk
  rw [h, List.foldr_cons]

theorem walk_step {A : Type*} (a : A) (F : A → C → A)
    (hF : ∀ s i, F (F s i) i = s) (x : V) (i : C) :
    walk a F (step x i) = F (walk a F x) i := by
  rcases step_cases x i with h | h
  · exact walk_up a F h
  · have e : walk a F x = F (walk a F (step x i)) i := by
      unfold walk
      conv => lhs; rw [h, List.foldr_cons]
    rw [e, hF]

theorem walk_self (x : V) : walk root step x = x := by
  refine root_induct (P := fun y => walk root step y = y) rfl ?_ x
  intro y i e h
  rw [walk_up _ _ e, h]

/-- A local bijection of this tree lifts paths uniquely in either direction. -/
theorem tree_bijective (f : V → V) (s : V → Equiv.Perm C)
    (hf : ∀ x i, f (step x i) = step (f x) (s x i)) : Function.Bijective f := by
  have hs : ∀ x i, s (step x i) i = s x i := by
    intro x i
    apply step_injective (f (step x i))
    rw [← hf, step_step, hf, step_step]
  let back : V → C → V := fun x j => step x ((s x).symm j)
  have back_apply (x : V) (i : C) : back x (s x i) = step x i := by simp [back]
  have back_invol (x : V) (j : C) : back (back x j) j = x := by
    obtain ⟨i, rfl⟩ := (s x).surjective j
    rw [back_apply, ← hs x i, back_apply, step_step]
  have surj : Function.Surjective f := by
    refine reached (P := fun y => ∃ x, f x = y) (f root) ⟨root, rfl⟩ ?_
    rintro _ j ⟨x,rfl⟩
    exact ⟨back x j, by simp [back, hf]⟩
  obtain ⟨z, hz⟩ := surj root
  have left : Function.LeftInverse (walk z back) f := by
    refine reached (P := fun x => walk z back (f x) = x) z (by rw [hz, walk_root]) ?_
    intro x i h
    rw [hf, walk_step z back back_invol, h, back_apply]
  exact ⟨left.injective, surj⟩

theorem promote (f : V → V) (s : V → Equiv.Perm C)
    (hf : ∀ x i, f (step x i) = step (f x) (s x i)) :
    ∃ g : L, (∀ x, g.1 x = f x) ∧ ∀ x, localPerm g x = s x := by
  let e : Equiv.Perm V := Equiv.ofBijective f (tree_bijective f s hf)
  have he : e ∈ AutT := by
    intro x y
    change Adj x y ↔ Adj (f x) (f y)
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨s x i, (hf x i).symm⟩
    · rintro ⟨j,h⟩
      obtain ⟨i,rfl⟩ := (s x).surjective j
      exact ⟨i, (tree_bijective f s hf).1 ((hf x i).trans h)⟩
  let g : L := ⟨e,he⟩
  refine ⟨g, fun _ => rfl, ?_⟩
  intro x
  apply Equiv.ext
  intro i
  exact step_injective (g.1 x) ((map_step g x i).symm.trans (hf x i))

private structure Node (P : V → V → Equiv.Perm C → Prop) where
  src : V
  dst : V
  perm : Equiv.Perm C
  valid : P src dst perm

/-- A change of basepoint and local permutations satisfying a prescribed
    constraint extend to the tree whenever each forward edge admits a lift. -/
theorem extend (P : V → V → Equiv.Perm C → Prop) (v : V) (σ : Equiv.Perm C)
    (hroot : P root v σ)
    (hstep : ∀ x y τ i, P x y τ → ∃ υ : Equiv.Perm C,
      P (step x i) (step y (τ i)) υ ∧ υ i = τ i) :
    ∃ g : L, g.1 root = v ∧ (∀ x, P x (g.1 x) (localPerm g x)) ∧ localPerm g root = σ := by
  let a : Node P := ⟨root, v, σ, hroot⟩
  let H (s : Node P) (i : C) := hstep s.src s.dst s.perm i s.valid
  let F (s : Node P) (i : C) : Node P :=
    ⟨step s.src i, step s.dst (s.perm i), (H s i).choose, (H s i).choose_spec.1⟩
  let t := walk a F
  have src (x : V) : (t x).src = x := by
    refine root_induct (P := fun y => (t y).src = y) rfl ?_ x
    intro y i h hy
    have e : t (step y i) = F (t y) i := walk_up a F h
    rw [e]
    exact congrArg (fun z => step z i) hy
  let f (x : V) := (t x).dst
  let s (x : V) := (t x).perm
  have fwd (x : V) (i : C) (h : (step x i).1 = i :: x.1) :
      f (step x i) = step (f x) (s x i) ∧ s (step x i) i = s x i := by
    have e : t (step x i) = F (t x) i := walk_up a F h
    unfold f s
    rw [e]
    exact ⟨rfl, (H (t x) i).choose_spec.2⟩
  have hf (x : V) (i : C) : f (step x i) = step (f x) (s x i) := by
    rcases step_cases x i with h | h
    · exact (fwd x i h).1
    · have hh := fwd (step x i) i (by rw [step_step, h])
      rw [step_step] at hh
      rw [hh.1, hh.2, step_step]
  obtain ⟨g,hg,hgs⟩ := promote f s hf
  refine ⟨g, hg root, ?_, hgs root⟩
  intro x
  rw [hg, hgs]
  have e := (t x).valid
  rw [src] at e
  exact e

theorem perm_two (a b u v : C) (h : a = b ↔ u = v) :
    ∃ σ : Equiv.Perm C, σ a = u ∧ σ b = v := by
  by_cases e : a = b
  · subst b
    have hu : u = v := h.mp rfl
    subst v
    exact ⟨Equiv.swap a u, by simp, by simp⟩
  · let τ : Equiv.Perm C := Equiv.swap a u
    have ha : τ a = u := Equiv.swap_apply_left _ _
    have hb : u ≠ τ b := by rw [← ha]; exact τ.injective.ne e
    refine ⟨Equiv.swap (τ b) v * τ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, ha, Equiv.swap_apply_of_ne_of_ne hb (mt h.mpr e)]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private theorem shift_exists (v : V) : ∃ g : L, g ∈ W ∧ g.1 root = v := by
  obtain ⟨g, hgr, hgp, _⟩ := extend (fun _ _ τ => τ = 1) v 1 rfl
    (fun _ _ τ _ h => ⟨τ, h, rfl⟩)
  exact ⟨g, hgp, hgr⟩

/-- The unique colour-preserving automorphism sending the root to `v`. -/
def translate (v : V) : L := (shift_exists v).choose

lemma translate_mem (v : V) : translate v ∈ W := (shift_exists v).choose_spec.1
@[simp] lemma translate_root (v : V) : (translate v).1 root = v := (shift_exists v).choose_spec.2

@[simp] lemma translate_step (x y : V) (i : C) :
    (translate x).1 (step y i) = step ((translate x).1 y) i := W_step (translate_mem x) y i

lemma translate_walk (x y : V) : (translate x).1 y = walk x step y := by
  refine root_induct (P := fun z => (translate x).1 z = walk x step z) (translate_root x) ?_ y
  intro z i e hz
  rw [walk_up _ _ e, translate_step, hz]

open Equiv Equiv.Perm

def permParity (σ : Perm C) : ZMod 2 := if sign σ = 1 then 0 else 1

@[simp] theorem permParity_one : permParity 1 = 0 := by simp [permParity]

theorem permParity_swap {i j : C} (h : i ≠ j) : permParity (swap i j) = 1 := by
  rw [permParity, sign_swap h, ite_eq_right (show (-1 : ℤˣ) ≠ 1 by decide)]

theorem permParity_mul (σ τ : Perm C) :
    permParity (σ * τ) = permParity σ + permParity τ := by
  unfold permParity
  rw [map_mul]
  rcases Int.units_eq_one_or (sign σ) with h | h <;>
    rcases Int.units_eq_one_or (sign τ) with k | k <;> rw [h,k] <;> decide

private theorem parity_fixed {σ : Perm C} (i : C) (hi : σ i = i) (hp : permParity σ = 0) :
    σ = 1 := by
  by_contra hn
  have hcard : σ.support.card < 3 := by
    have h : σ.support ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      exact (mem_support.mp (h (Finset.mem_univ i))) hi
    simpa [C] using Finset.card_lt_card h
  have hl := two_le_card_support_of_ne_one hn
  have hs : σ.IsSwap := card_support_eq_two.mp (by omega)
  rw [permParity, hs.sign_eq, ite_eq_right (show (-1 : ℤˣ) ≠ 1 by decide)] at hp
  exact one_ne_zero hp

/-- At a trivalent vertex, one colour image and the sign determine the permutation. -/
theorem permParity_ext {σ τ : Perm C} (i : C) (hi : σ i = τ i)
    (hp : permParity σ = permParity τ) : σ = τ := by
  have ha : permParity (τ⁻¹ * σ) = 0 := by
    rw [permParity_mul, hp, ← permParity_mul, inv_mul_cancel, permParity_one]
  have hb : (τ⁻¹ * σ) i = i := by rw [mul_apply, hi]; exact τ.symm_apply_apply i
  exact (inv_mul_eq_one.mp (parity_fixed i hb ha)).symm

theorem permParity_exists (i j : C) (k : ZMod 2) :
    ∃ σ : Perm C, permParity σ = k ∧ σ i = j := by
  let τ : Perm C := swap i j
  have hτ : τ i = j := swap_apply_left _ _
  by_cases h : permParity τ = k
  · exact ⟨τ,h,hτ⟩
  · have h₁ : ∀ i : C, ∃ a b : C, a ≠ b ∧ i ≠ a ∧ i ≠ b := by decide
    obtain ⟨a,b,hab,hia,hib⟩ := h₁ i
    have h₂ : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide
    refine ⟨τ * swap a b, ?_, ?_⟩
    · rw [permParity_mul, permParity_swap hab]
      exact h₂ _ _ h
    · rw [mul_apply, swap_apply_of_ne_of_ne hia hib, hτ]

def parity (g : L) (v : V) : ZMod 2 := permParity (localPerm g v)

@[simp] theorem parity_one (v : V) : parity 1 v = 0 := by simp [parity]

theorem parity_mul (g h : L) (v : V) :
    parity (g*h) v = parity g (h.1 v) + parity h v := by
  simp only [parity, localPerm_mul, permParity_mul]

theorem prescribe_perm (v : V) (p : V → ZMod 2) (σ : Perm C)
    (h : p root = permParity σ) :
    ∃ g : L, g.1 root = v ∧ (∀ x, parity g x = p x) ∧ localPerm g root = σ := by
  exact extend (fun x _ τ => permParity τ = p x) v σ h.symm
    (fun x _ τ i _ => permParity_exists i (τ i) (p (step x i)))

theorem prescribed_ext {g h : L} (e : g.1 root = h.1 root)
    (p : ∀ x, parity g x = parity h x) (j : localPerm g root 0 = localPerm h root 0) :
    g = h := by
  have a : ∀ x, g.1 x = h.1 x ∧ localPerm g x = localPerm h x := by
    refine reached (P := fun x => g.1 x = h.1 x ∧ localPerm g x = localPerm h x)
      root ⟨e, permParity_ext 0 j (p root)⟩ ?_
    rintro x i ⟨h₁,h₂⟩
    constructor
    · rw [map_step, map_step, h₁, h₂]
    · refine permParity_ext i ?_ (p _)
      rw [localPerm_step_self, localPerm_step_self, h₂]
  exact Subtype.ext (Equiv.ext fun x => (a x).1)

/-- Choose the root image, the sign at every source vertex, and the image
of colour zero at the root. These choices specify a unique automorphism. -/
theorem prescribe (v : V) (p : V → ZMod 2) (j : C) :
    ∃! g : L, g.1 root = v ∧ (∀ x, parity g x = p x) ∧ localPerm g root 0 = j := by
  obtain ⟨σ,hσ,hj⟩ := permParity_exists 0 j (p root)
  obtain ⟨g,hg,hp,he⟩ := prescribe_perm v p σ hσ.symm
  refine ⟨g, ⟨hg,hp,by rw [he,hj]⟩, ?_⟩
  rintro k ⟨hk,hkp,hkj⟩
  exact prescribed_ext (hk.trans hg.symm) (fun x => (hkp x).trans (hp x).symm)
    (by rw [hkj,he,hj])

/-! Compact openness of the root stabilizer, by parametrizing its elements
by a choice of the first colour at the root and the signs at all vertices. -/

private def inverseColor (p : V × V) : C :=
  Function.invFun (step p.1) p.2

lemma continuous_localPerm (x : V) (i : C) :
    Continuous fun g : L => localPerm g x i := by
  have hc := (continuous_of_discreteTopology (f := inverseColor)).comp
    ((continuous_vertex x).prodMk (continuous_vertex (step x i)))
  refine hc.congr ?_
  intro g
  change Function.invFun (step (g.1 x)) (g.1 (step x i)) = localPerm g x i
  rw [map_step]
  exact Function.leftInverse_invFun (step_injective _) _

private abbrev Labels := (V → ZMod 2) × C

private def labelMap (t : Labels) : L := (prescribe root t.1 t.2).exists.choose

private theorem labelMap_spec (t : Labels) :
    (labelMap t).1 root = root ∧ (∀ x, parity (labelMap t) x = t.1 x) ∧
      localPerm (labelMap t) root 0 = t.2 := (prescribe root t.1 t.2).exists.choose_spec

private theorem labelMap_continuous : Continuous labelMap := by
  let pick (i j : C) (p : ZMod 2) := (permParity_exists i j p).choose
  have hc (x : V) (i : C) (f : Labels → C) (hf : Continuous f)
      (hs : ∀ t, localPerm (labelMap t) x i = f t) (j : C) :
      Continuous fun t : Labels => localPerm (labelMap t) x j := by
    have hcomp := (continuous_of_discreteTopology
      (f := fun a : C × ZMod 2 => pick i a.1 a.2 j)).comp
      (hf.prodMk ((continuous_apply x).comp continuous_fst))
    refine hcomp.congr ?_
    intro t
    have h := (permParity_exists i (f t) (t.1 x)).choose_spec
    have e : pick i (f t) (t.1 x) = localPerm (labelMap t) x :=
      permParity_ext i (h.2.trans (hs t).symm) (h.1.trans ((labelMap_spec t).2.1 x).symm)
    exact congrArg (fun σ : Equiv.Perm C => σ j) e
  have hloc : ∀ x : V, ∀ j : C, Continuous fun t : Labels => localPerm (labelMap t) x j := by
    refine reached (P := fun x => ∀ j : C, Continuous fun t : Labels => localPerm (labelMap t) x j)
      root (hc root 0 Prod.snd continuous_snd (fun t => (labelMap_spec t).2.2)) ?_
    intro x i hx
    exact hc (step x i) i _ (hx i) (fun t => localPerm_step_self (labelMap t) x i)
  refine continuous_L_iff.mpr ?_
  refine reached (P := fun x => Continuous fun t : Labels => (labelMap t).1 x) root ?_ ?_
  · exact (continuous_const (y := root)).congr fun t => (labelMap_spec t).1.symm
  · intro x i hx
    have hcomp := (continuous_of_discreteTopology (f := fun a : V × C => step a.1 a.2)).comp
      (hx.prodMk (hloc x i))
    exact hcomp.congr fun t => (map_step (labelMap t) x i).symm

theorem compact_K : IsCompact (K : Set L) := by
  have he : (K : Set L) = Set.range labelMap := by
    ext g
    change g.1 root = root ↔ ∃ t, labelMap t = g
    constructor
    · intro hg
      let t : Labels := (parity g, localPerm g root 0)
      exact ⟨t, prescribed_ext ((labelMap_spec t).1.trans hg.symm)
        (labelMap_spec t).2.1 (labelMap_spec t).2.2⟩
    · rintro ⟨t,rfl⟩
      exact (labelMap_spec t).1
  rw [he]
  exact isCompact_range labelMap_continuous

instance : CompactSpace K := isCompact_iff_compactSpace.mp compact_K

instance : LocallyCompactSpace L :=
  compact_K.locallyCompactSpace_of_mem_nhds_of_group (open_K.mem_nhds K.one_mem)

instance : TotallyDisconnectedSpace L :=
  vertexMap_embedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end K2046
