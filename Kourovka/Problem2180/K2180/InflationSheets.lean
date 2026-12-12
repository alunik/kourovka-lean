import K2180.Inflation

/-! On an oriented basepoint the half-grid isometries act freely. We
choose orbit representatives in two steps so their transition elements
at every half-grid isometry are trivial. -/
noncomputable section
namespace K2180.Inflation

open Set Function
open scoped Classical

abbrev Perm := Equiv.Perm ℝ

def Signed (f : ℝ → ℝ) := StrictMono f ∨ StrictAnti f
def Grid (f : ℝ → ℝ) : Prop :=
  ∃ n : ℤ, (∀ x : ℝ, f x = x + n / 2) ∨ (∀ x : ℝ, f x = -x + n / 2)

lemma unsigned {f : ℝ → ℝ} (a : StrictMono f) (b : StrictAnti f) : False :=
  (a (show (0:ℝ) < 1 by norm_num)).asymm (b (by norm_num))

lemma Grid.mul {f g : Perm} (a : Grid f) (b : Grid g) : Grid (f * g : Perm) := by
  obtain ⟨i,hi|hi⟩ := a <;> obtain ⟨j,hj|hj⟩ := b
  · refine ⟨i+j,.inl fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring
  · refine ⟨i+j,.inr fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring
  · refine ⟨i-j,.inr fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring
  · refine ⟨i-j,.inl fun x => ?_⟩
    change f (g x) = _
    rw [hi,hj]; push_cast; ring

lemma Grid.inv {f : Perm} (h : Grid f) : Grid (f⁻¹ : Perm) := by
  obtain ⟨i,hi|hi⟩ := h
  · refine ⟨-i,.inl fun x => f.injective ?_⟩
    change f (f.symm x) = _
    rw [Equiv.apply_symm_apply,hi]; push_cast; ring
  · refine ⟨i,.inr fun x => f.injective ?_⟩
    change f (f.symm x) = _
    rw [Equiv.apply_symm_apply,hi]; ring

lemma grid_id : Grid (id : ℝ → ℝ) := ⟨0,.inl fun _ => by simp⟩

def SignedGroup (G : Subgroup Perm) : Prop := ∀ g : G, Signed g.val

namespace Sheets
variable {G : Subgroup Perm}

abbrev pos (g : G) : Prop := StrictMono g.val
abbrev neg (g : G) : Prop := StrictAnti g.val
def rev (g : G) : Bool := if pos g then false else true

theorem rev_pos {g : G} (h : pos g) : rev g = false := ite_eq_left h
theorem rev_neg {g : G} (h : neg g) : rev g = true :=
  ite_eq_right (fun a => unsigned a h)

theorem pos_rev {g : G} : rev g = false ↔ pos g := by
  unfold rev
  split <;> simp_all

@[simp] theorem rev_one : rev (1:G) = false := rev_pos (show StrictMono id from strictMono_id)

theorem rev_mul (s : SignedGroup G) (a b : G) : rev (a*b) = (rev a ^^ rev b) := by
  rcases s a with ha | ha <;> rcases s b with hb | hb
  · rw [rev_pos (show pos (a*b) from ha.comp hb),rev_pos ha,rev_pos hb]; rfl
  · rw [rev_neg (show neg (a*b) from ha.comp_strictAnti hb),rev_pos ha,rev_neg hb]; rfl
  · rw [rev_neg (show neg (a*b) from ha.comp_strictMono hb),rev_neg ha,rev_pos hb]; rfl
  · rw [rev_pos (show pos (a*b) from ha.comp hb),rev_neg ha,rev_neg hb]; rfl

abbrev Head := ℝ × Bool
def move (g : G) (p : Head) : Head := (g.val p.1, rev g ^^ p.2)

theorem move_one (p : Head) : move (1:G) p = p := by
  unfold move; rw [rev_one]; cases p with | mk a b => cases b <;> rfl

theorem move_mul (s : SignedGroup G) (g h : G) (p : Head) :
    move (g*h) p = move g (move h p) := by
  unfold move
  rw [rev_mul s]
  congr 1
  cases rev g <;> cases rev h <;> cases p.2 <;> rfl

theorem grid_free (s : SignedGroup G) {g h : G} {p : Head}
    (a : Grid g.val) (b : Grid h.val) (e : move g p = move h p) : g = h := by
  have eq := congrArg Prod.fst e
  have es := congrArg Prod.snd e
  change g.val p.1 = h.val p.1 at eq
  change (rev g ^^ p.2) = (rev h ^^ p.2) at es
  have v : rev g = rev h := by
    cases eg : rev g <;> cases eh : rev h <;> cases eb : p.2 <;> simp_all only [Bool.xor_false,
      Bool.xor_true,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false]
  obtain ⟨i,hi|hi⟩ := a <;> obtain ⟨j,hj|hj⟩ := b
  · apply Subtype.ext; ext x; rw [hi,hj] at eq ⊢; linarith
  · have hg : pos g := fun x y hxy => by rw [hi,hi]; linarith
    have hh : neg h := fun x y hxy => by rw [hj,hj]; linarith
    rw [rev_pos hg,rev_neg hh] at v; contradiction
  · have hg : neg g := fun x y hxy => by rw [hi,hi]; linarith
    have hh : pos h := fun x y hxy => by rw [hj,hj]; linarith
    rw [rev_neg hg,rev_pos hh] at v; contradiction
  · apply Subtype.ext; ext x; rw [hi,hj] at eq ⊢; linarith

def gridSub (G : Subgroup Perm) : Subgroup G where
  carrier := {g | Grid g.val}
  one_mem' := grid_id
  mul_mem' {a b} ha hb := Grid.mul (f := a.val) (g := b.val) ha hb
  inv_mem' {a} h := Grid.inv (f := a.val) h

variable (H : Subgroup G)
def orbit (p : Head) : Set Head := Set.range (fun g : H => move g.val p)

theorem orbit_nonempty (p : Head) : (orbit H p).Nonempty :=
  Set.range_nonempty _

theorem orbit_eq (s : SignedGroup G) {g : G} (hg : g ∈ H) (p : Head) :
    orbit H (move g p) = orbit H p := by
  ext x; constructor
  · rintro ⟨h,rfl⟩
    exact ⟨⟨h.val*g,H.mul_mem h.2 hg⟩,move_mul s _ _ _⟩
  · rintro ⟨h,rfl⟩
    refine ⟨⟨h.val*g⁻¹,H.mul_mem h.2 (H.inv_mem hg)⟩,?_⟩
    change move (h.val*g⁻¹) (move g p) = _
    rw [← move_mul s,inv_mul_cancel_right]

def root (p : Head) := Classical.choose (orbit_nonempty H p)

theorem root_eq (s : SignedGroup G) {g : G} (hg : g ∈ H) (p : Head) :
    root H (move g p) = root H p := by
  unfold root
  exact congrArg (fun S : {S : Set Head // S.Nonempty} => Classical.choose S.2)
    (show (⟨orbit H (move g p),orbit_nonempty H _⟩ : {S : Set Head // S.Nonempty}) =
      ⟨orbit H p,orbit_nonempty H _⟩ from Subtype.ext (orbit_eq H s hg p))

def pick (p : Head) : G :=
  ((Classical.choose (show ∃ g : H, move g.val p = root H p from
    Classical.choose_spec (orbit_nonempty H p))).val)⁻¹

theorem pick_mem (p : Head) : pick H p ∈ H := H.inv_mem (Subtype.property _)

theorem pick_eq (s : SignedGroup G) (p : Head) : move (pick H p) (root H p) = p := by
  let t : H := Classical.choose (show ∃ g : H, move g.val p = root H p from
    Classical.choose_spec (orbit_nonempty H p))
  have ht : move t.val p = root H p :=
    Classical.choose_spec (show ∃ g : H, move g.val p = root H p from
      Classical.choose_spec (orbit_nonempty H p))
  change move t.val⁻¹ (root H p) = p
  rw [← ht,← move_mul s,inv_mul_cancel,move_one]

def rawBase (G : Subgroup Perm) (p : Head) := root (⊤ : Subgroup G) p

theorem raw_eq (s : SignedGroup G) (g : G) (p : Head) :
    rawBase G (move g p) = rawBase G p := root_eq ⊤ s (Subgroup.mem_top _) p

def origin (G : Subgroup Perm) (p : Head) := rawBase G (root (gridSub G) p)

theorem origin_raw (s : SignedGroup G) (p : Head) : origin G p = rawBase G p := by
  have h := raw_eq s (pick (gridSub G) p) (root (gridSub G) p)
  rw [pick_eq _ s] at h
  exact h.symm

theorem origin_eq (s : SignedGroup G) (g : G) (p : Head) :
    origin G (move g p) = origin G p := by rw [origin_raw s,origin_raw s,raw_eq s]

def path (G : Subgroup Perm) (p : Head) : G :=
  pick (gridSub G) p * pick (⊤ : Subgroup G) (root (gridSub G) p)

theorem path_eq (s : SignedGroup G) (p : Head) :
    move (path G p) (origin G p) = p := by
  unfold path origin rawBase
  rw [move_mul s,pick_eq _ s,pick_eq _ s]

theorem path_grid (s : SignedGroup G) {j : G} (hj : Grid j.val) (p : Head) :
    path G (move j p) = j * path G p := by
  have hm : j ∈ gridSub G := hj
  have sameRoot := root_eq (gridSub G) s hm p
  have hh : pick (gridSub G) (move j p) = j * pick (gridSub G) p := by
    apply grid_free s (p := root (gridSub G) p)
    · exact pick_mem (gridSub G) _
    · exact (gridSub G).mul_mem hm (pick_mem (gridSub G) _)
    · rw [move_mul s,pick_eq _ s]
      exact (congrArg (move (pick (gridSub G) (move j p))) sameRoot.symm).trans
        (pick_eq (gridSub G) s _)
  unfold path
  rw [hh,sameRoot,mul_assoc]

def loop (g : G) (p : Head) : G := (path G (move g p))⁻¹ * g * path G p

theorem loop_mul (s : SignedGroup G) (g h : G) (p : Head) :
    loop (g*h) p = loop g (move h p) * loop h p := by
  unfold loop
  rw [move_mul s]
  group

theorem loop_fix (s : SignedGroup G) (g : G) (p : Head) :
    move (loop g p) (origin G p) = origin G p := by
  unfold loop
  rw [move_mul s, path_eq s, move_mul s]
  have h : move ((path G (move g p))⁻¹) (move g p) = origin G (move g p) := by
    calc
      _ = move ((path G (move g p))⁻¹) (move (path G (move g p)) (origin G (move g p))) :=
        congrArg (move ((path G (move g p))⁻¹)) (path_eq s _).symm
      _ = _ := by rw [←move_mul s,inv_mul_cancel,move_one]
  exact h.trans (origin_eq s _ _)

theorem loop_grid (s : SignedGroup G) (j : G) (hj : Grid j.val) (p : Head) :
    loop j p = 1 := by unfold loop; rw [path_grid s hj]; group

end Sheets
#print axioms Sheets.loop_mul
#print axioms Sheets.loop_fix
#print axioms Sheets.loop_grid
end K2180.Inflation
