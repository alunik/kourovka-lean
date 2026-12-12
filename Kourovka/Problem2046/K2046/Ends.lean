import K2046.EndsSeed
import K2046.Tree

/-! # Transitivity and compression on the end space -/
noncomputable section
open Set Filter Topology
namespace K2046

theorem K_transitive (y z : Y) : ∃ g : L, g ∈ K ∧ g • y = z := by
  let P (x v : V) (τ : Equiv.Perm C) := τ (y.1 x) = z.1 v
  have hroot : P root root (Equiv.swap (y.1 root) (z.1 root)) := Equiv.swap_apply_left _ _
  have hstep : ∀ x v τ i, P x v τ →
      ∃ υ : Equiv.Perm C, P (step x i) (step v (τ i)) υ ∧ υ i = τ i := by
    intro x v τ i h
    refine perm_two (y.1 (step x i)) i (z.1 (step v (τ i))) (τ i) ?_
    change τ (y.1 x) = z.1 v at h
    rw [y.2, z.2, ← h]
    exact (not_congr τ.injective.eq_iff).symm
  obtain ⟨g,hg,h,_⟩ := extend P root _ hroot hstep
  refine ⟨g,hg,Subtype.ext ?_⟩
  funext v
  obtain ⟨x,rfl⟩ := g.1.surjective v
  exact (end_apply g y x).trans (h x)

private theorem cone_from_root (v : V) (i j : C) :
    ∃ g : L, ∀ y : Y, g • y ∈ cone v j ↔ y ∈ cone root i := by
  let σ := Equiv.swap i j
  obtain ⟨g,hg,_,hσ⟩ := extend (fun _ _ τ => τ = σ) v σ rfl
    (by intro x y τ k h; subst τ; exact ⟨σ,rfl,rfl⟩)
  refine ⟨g,fun y => ?_⟩
  have h := smul_mem_cone g y root i
  rw [hg,hσ,show σ i = j from Equiv.swap_apply_left _ _] at h
  exact h

theorem cone_nonempty (x : V) (i : C) : (cone x i).Nonempty := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨g,h⟩ := cone_from_root x (y.1 root) i
  exact ⟨g • y,(h y).mpr rfl⟩

theorem cone_move (x v : V) (i j : C) :
    ∃ g : L, ∀ y ∈ cone x i, g • y ∈ cone v j := by
  obtain ⟨a,ha⟩ := cone_from_root x 0 i
  obtain ⟨b,hb⟩ := cone_from_root v 0 j
  refine ⟨b * a⁻¹, ?_⟩
  intro y hy
  rw [mul_smul, hb, ← ha, smul_inv_smul]
  exact hy

theorem other_exists : ∀ i j : C, ∃ k : C, k ≠ i ∧ k ≠ j := by decide

def otherColor (i j : C) := (other_exists i j).choose
theorem otherColor_left (i j : C) : otherColor i j ≠ i := (other_exists i j).choose_spec.1
theorem otherColor_right (i j : C) : otherColor i j ≠ j := (other_exists i j).choose_spec.2

instance : PerfectSpace Y where
  univ_preperfect := by
    apply preperfect_iff_nhds.mpr
    intro y _ s hs
    obtain ⟨n,hn⟩ := rayCone_basis hs
    let x := ray y root n
    let i := y.1 x
    let j := y.1 (step x i)
    obtain ⟨z,hz⟩ := cone_nonempty (step x i) (otherColor i j)
    refine ⟨z,⟨hn (cone_refine x (otherColor_left i j) hz), mem_univ _⟩,?_⟩
    rintro rfl
    exact otherColor_right i j (Eq.symm hz)

/-- The side branches of a single ray give infinitely many disjoint clopen cones. -/
private def chosenEnd : Y := Classical.choice inferInstance
private def chosenDir (n : ℕ) : C := chosenEnd.1 (ray chosenEnd root n)
private def branchDir (n : ℕ) : C := otherColor (chosenDir n) (chosenDir (n+1))

def coneSeq (n : ℕ) : Set Y :=
  cone (ray chosenEnd root (n+1)) (branchDir n)

theorem coneSeq_clopen (n : ℕ) : IsClopen (coneSeq n) := cone_clopen _ _

private theorem coneSeq_disjoint_lt {m n : ℕ} (hmn : m < n) :
    Disjoint (coneSeq m) (coneSeq n) := by
  have hsub : coneSeq n ⊆ rayCone chosenEnd root n :=
    cone_refine (ray chosenEnd root n) (otherColor_left (chosenDir n) (chosenDir (n+1)))
  apply Set.disjoint_left.mpr
  intro z hzm hzn
  have he : z.1 (ray chosenEnd root (m+1)) = chosenDir (m+1) :=
    rayCone_antitone chosenEnd root (show m+1 ≤ n from hmn) (hsub hzn)
  exact otherColor_right (chosenDir m) (chosenDir (m+1)) ((Eq.symm hzm).trans he)

theorem coneSeq_disjoint : Pairwise fun i j => Disjoint (coneSeq i) (coneSeq j) := by
  intro m n h
  rcases lt_or_gt_of_ne h with h|h
  · exact coneSeq_disjoint_lt h
  · exact (coneSeq_disjoint_lt h).symm

theorem coneSeq_compress (s : Set Y) (ho : IsOpen s) (hne : s.Nonempty) (n : ℕ) :
    ∃ g : L, ∀ y : Y, y ∉ coneSeq n → g • y ∈ s := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨k,hk⟩ := rayCone_basis (ho.mem_nhds hz)
  let x := ray chosenEnd root (n+1)
  let v := ray z root k
  obtain ⟨g,hg⟩ := cone_move (step x (branchDir n)) v (branchDir n) (z.1 v)
  exact ⟨g,fun y hy => hk (hg y ((y.2 x (branchDir n)).mpr hy))⟩

/-! # Fixed-point sets of automorphisms on ends -/

/-- Seen from a nonroot vertex, all ends outside one root branch
    are in a single direction. -/
private theorem root_directions (v : V) : v = root ∨
    ∃ i j : C, v.1.head? = some j ∧ ∀ y : Y, y.1 root ≠ i → y.1 v = j := by
  refine root_induct (P := fun x => x = root ∨
    ∃ i j : C, x.1.head? = some j ∧ ∀ y : Y, y.1 root ≠ i → y.1 x = j)
    (.inl rfl) ?_ v
  intro x k h hk
  have hhead : (step x k).1.head? = some k := by rw [h, List.head?_cons]
  right
  rcases hk with rfl|⟨i,j,hj,hy⟩
  · exact ⟨k,k,hhead,fun y e => (y.2 root k).mpr e⟩
  have hjk : j ≠ k := by
    rintro rfl
    have h₁ := congrArg List.length h
    have h₂ := congrArg List.length (step_down hj)
    simp only [List.length_cons] at h₁ h₂
    omega
  exact ⟨i,k,hhead,fun y e => (y.2 x k).mpr (by rw [hy y e]; exact hjk)⟩

private theorem translate_dir (x v : V) (y : Y) :
    ((translate x)⁻¹ • y).1 v = y.1 ((translate x).1 v) := by
  have he := end_apply (translate x) ((translate x)⁻¹ • y) v
  rw [smul_inv_smul,(mem_W _).mp (translate_mem x)] at he
  exact he.symm

private theorem vertex_fixed (g : L) (x : V)
    (h : ∀ i : C, ∃ y : Y, y.1 x = i ∧ g • y = y) : g.1 x = x := by
  let v := (translate x).1.symm (g.1 x)
  have hv : (translate x).1 v = g.1 x := Equiv.apply_symm_apply _ _
  rcases root_directions v with he|⟨i,j,_,hdir⟩
  · rw [← hv,he,translate_root]
  have forced (k : C) (hk : k ≠ i) : localPerm g x k = j := by
    obtain ⟨y,hy,hy'⟩ := h k
    have hne : ((translate x)⁻¹ • y).1 root ≠ i := by
      rw [translate_dir, translate_root, hy]
      exact hk
    have hj := hdir _ hne
    rw [translate_dir, hv] at hj
    rw [← hy, ← end_apply, hy']
    exact hj
  let k := otherColor i i
  let l := otherColor i k
  have hkl : l = k := (localPerm g x).injective
    ((forced l (otherColor_left i k)).trans (forced k (otherColor_left i i)).symm)
  exact False.elim (otherColor_right i k hkl)

theorem end_faithful (g : L) (h : ∀ y : Y, g • y = y) : g = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply vertex_fixed g x
  intro i
  obtain ⟨y, hy⟩ := cone_nonempty x i
  exact ⟨y,hy,h y⟩

/-- Every open cone contains three ends branching at one vertex. -/
theorem W_end_free (g : L) (hg : g ∈ W) (s : Set Y) (hs : IsOpen s)
    (hne : s.Nonempty) (hfix : ∀ y ∈ s, g • y = y) : g = 1 := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨n,hn⟩ := rayCone_basis (hs.mem_nhds hz)
  let x := ray z root n
  let i := z.1 x
  let j := otherColor i i
  let b := step x i
  let c := step b j
  refine W_ext_at hg W.one_mem c (vertex_fixed g c ?_)
  intro k
  by_cases hk : k = j
  · subst k
    obtain ⟨y,hy⟩ := cone_nonempty b (otherColor i j)
    have hmem := cone_refine x (otherColor_left i j) hy
    have hne' : y.1 b ≠ j := by
      rw [show y.1 b = otherColor i j from hy]
      exact otherColor_right i j
    exact ⟨y,(y.2 b j).mpr hne',hfix y (hn hmem)⟩
  · obtain ⟨y,hy⟩ := cone_nonempty c k
    have hmem := cone_refine x (otherColor_left i i) (cone_refine b hk hy)
    exact ⟨y,hy,hfix y (hn hmem)⟩

private theorem fixes_cone_zero (g : L) (hg : g.1 root = root)
    (hp : ∀ x : V, x ≠ root → parity g x = 0)
    (hzero : localPerm g root 0 = 0) (y : Y) (hy : y ∈ cone root 0) : g • y = y := by
  have hr : ∀ n, g.1 (ray y root n) = ray y root n ∧
      localPerm g (ray y root n) (y.1 (ray y root n)) = y.1 (ray y root n) := by
    intro n
    induction n with
    | zero => exact ⟨hg,by rw [ray_zero, (mem_cone y root 0).mp hy]; exact hzero⟩
    | succ n ih =>
      have hn : ray y root (n+1) ≠ root := by
        intro h
        have h' := ray_length y (n+1)
        rw [h] at h'
        exact Nat.succ_ne_zero n h'.symm
      have hσ : localPerm g (ray y root (n+1)) = 1 := by
        refine permParity_ext (y.1 (ray y root n)) ?_ ((hp _ hn).trans permParity_one.symm)
        rw [ray_succ, localPerm_step_self]
        exact ih.2
      exact ⟨by rw [ray_succ, map_step, ih.1, ih.2],by rw [hσ]; rfl⟩
  apply rayCone_ext
  intro n
  have he := end_apply g y (ray y root n)
  rw [(hr n).1,(hr n).2] at he
  exact he

theorem end_open_fix :
    ∃ g : L, g ≠ 1 ∧ (∀ x : V, x ≠ root → parity g x = 0) ∧
      ∃ s : Set Y, IsOpen s ∧ s.Nonempty ∧ ∀ y ∈ s, g • y = y := by
  classical
  let p : V → ZMod 2 := fun x => if x = root then 1 else 0
  obtain ⟨g,⟨hg,hp,hzero⟩,_⟩ := prescribe root p 0
  have hne : g ≠ 1 := by
    intro h
    have h' := hp root
    simp [h,p] at h'
  have hsmall : ∀ x : V, x ≠ root → parity g x = 0 := fun x hx =>
    (hp x).trans (by simp [p,hx])
  exact ⟨g,hne,hsmall,cone root 0,(cone_clopen _ _).isOpen,cone_nonempty _ _,
    fixes_cone_zero g hg hsmall hzero⟩

/-! # End stabilizers

One can use the eventual shifts without choosing an integer for each element.
They imply directly that commutators belong to the increasing union of the
compact subgroups fixing successive vertices of a ray. -/

def endFix (y : Y) (n : ℕ) : Subgroup L where
  carrier := {g | g • y = y ∧ g.1 (ray y root n) = ray y root n}
  one_mem' := ⟨one_smul _ _,rfl⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨(mul_smul g h y).trans ((congrArg (g • ·) hh.1).trans hg.1),
      (congrArg g.1 hh.2).trans hg.2⟩
  inv_mem' := by
    intro g hg
    exact ⟨inv_smul_eq_iff.mpr hg.1.symm,g.1.symm_apply_eq.mpr hg.2.symm⟩

theorem mem_endFix (y : Y) (n : ℕ) (g : L) :
    g ∈ endFix y n ↔ g • y = y ∧ g.1 (ray y root n) = ray y root n := Iff.rfl

theorem endFix_le (y : Y) (n : ℕ) : endFix y n ≤ MulAction.stabilizer L y :=
  fun _ h => h.1

theorem endFix_mono (y : Y) : Monotone (endFix y) := by
  apply monotone_nat_of_le_succ
  intro n g h
  obtain ⟨hg,hv⟩ := (mem_endFix y n g).mp h
  refine ⟨hg,?_⟩
  rw [ray_add, end_ray, hg, hv]

theorem endFix_compact (y : Y) (n : ℕ) : IsCompact (endFix y n : Set L) := by
  let x := ray y root n
  let t := translate x
  have ht : t.1 root = x := translate_root x
  have hc : Continuous fun h : L => t*h*t⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hclosed : IsClosed (endFix y n : Set L) := by
    have hs : Continuous fun g : L => g • y := continuous_id.smul continuous_const
    exact (isClosed_eq hs continuous_const).inter
      (isClosed_eq (continuous_vertex x) continuous_const)
  refine (compact_K.image hc).of_isClosed_subset hclosed ?_
  intro g hg
  refine ⟨t⁻¹ * g * t,?_,by change t * (t⁻¹ * g * t) * t⁻¹ = g; group⟩
  change t.1.symm (g.1 (t.1 root)) = root
  rw [Equiv.symm_apply_eq,ht]
  exact ((mem_endFix y n g).mp hg).2

/-- A tree automorphism fixing an end eventually translates its root ray. -/
theorem end_shift (y : Y) {g : L} (hg : g • y = y) :
    ∃ a b : ℕ, ∀ n : ℕ, g.1 (ray y root (a+n)) = ray y root (b+n) := by
  obtain ⟨a,b,h⟩ := ray_meet y (g.1 root)
  refine ⟨a,b,fun n => ?_⟩
  rw [end_ray,hg,ray_add,h,ray_add y root]

theorem endFix_conj (y : Y) {g h : L} (hg : g • y = y) {n : ℕ} (hh : h ∈ endFix y n) :
    ∃ m, g*h*g⁻¹ ∈ endFix y m := by
  obtain ⟨a,b,he⟩ := end_shift y hg
  have hh' := (mem_endFix y (a+n) h).mp (endFix_mono y (Nat.le_add_left n a) hh)
  refine ⟨b+n,?_⟩
  rw [mem_endFix]
  constructor
  · have hgi : g⁻¹ • y = y := inv_smul_eq_iff.mpr hg.symm
    rw [mul_smul, mul_smul, hgi, hh'.1, hg]
  · change g.1 (h.1 (g.1.symm (ray y root (b+n)))) = ray y root (b+n)
    rw [← he n, Equiv.symm_apply_apply, hh'.2]

theorem endFix_comm (y : Y) {g h : L} (hg : g • y = y) (hh : h • y = y) :
    ∃ n, (g*h)⁻¹ * (h*g) ∈ endFix y n := by
  obtain ⟨a,b,eg⟩ := end_shift y hg
  obtain ⟨c,d,eh⟩ := end_shift y hh
  refine ⟨a+c,?_⟩
  rw [mem_endFix]
  constructor
  · rw [mul_smul, inv_smul_eq_iff]
    simp only [mul_smul, hg, hh]
  · change (g*h).1.symm ((h*g).1 (ray y root (a+c))) = ray y root (a+c)
    rw [Equiv.symm_apply_eq]
    change h.1 (g.1 (ray y root (a+c))) = g.1 (h.1 (ray y root (a+c)))
    rw [eg c, Nat.add_comm b c, eh b, Nat.add_comm a c, eh a, Nat.add_comm d a, eg d,
      Nat.add_comm d b]

end K2046
