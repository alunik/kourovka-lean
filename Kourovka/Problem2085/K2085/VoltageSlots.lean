import K2085.VoltageWalk

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Voltage

variable {α V I : Type} [Fintype I] [Fintype V] {w : Word α}
variable {R : Rich w V I} {x : α} {P B : ℕ} {z : α × V → ZMod P}

abbrev Tag (w : Word α) (x : α) := Bool × AtGen w x

def other (t : Tag w x) : Tag w x := (!t.1,t.2)
@[simp] theorem other_other (t : Tag w x) : other (other t) = t := by simp [other]

def width (R : Rich w V I) (B : ℕ) (a : I) := B * period R a

structure Slots (z : α × V → ZMod P) (B : ℕ) (l : List (Switch R x)) where
  cover : Covers R z
  bound : l.length * B ≤ P
  time : Fin l.length → ZMod P
  idx : Fin l.length → Tag w x → ℕ
  lo : ∀ (r : Fin l.length) (t : Tag w x), r.val * width R B ((l.get r).label t) ≤ idx r t
  hi : ∀ (r : Fin l.length) (t : Tag w x), idx r t < (r.val+1) * width R B ((l.get r).label t)
  at_pos : ∀ r t, walk R z ((l.get r).label t) (idx r t) =
    StateAt w (raw R z) ((l.get r).tail t.1,time r) t.2.val

namespace Switch
variable (s : Switch R x)
def depth (t : Tag w x) := (base_covers R (s.hit t.1 t.2)).choose

theorem depth_lt (t : Tag w x) : s.depth t < period R (s.label t) :=
  (base_covers R (s.hit t.1 t.2)).choose_spec.1

theorem depth_hit (t : Tag w x) :
    base R (s.label t) (s.depth t) = StateAt w R.p (s.tail t.1) t.2.val :=
  (base_covers R (s.hit t.1 t.2)).choose_spec.2

variable (z)
def offset (t : Tag w x) : ZMod P :=
  acc R z (s.label t) (s.depth t) -
    (if (rhs w t.2.val).2 then 0 else z (x,s.tail t.1))

theorem align (t : Tag w x) (k : ℕ) :
    walk R z (s.label t) (k * period R (s.label t) + s.depth t) =
    StateAt w (raw R z) (s.tail t.1,s.offset z t + k • shift R z (s.label t)) t.2.val := by
  rw [walk_period,s.depth_hit]
  have ht := t.2.property
  cases hh : (rhs w t.2.val).2 <;>
    simp [StateAt, up, offset, raw, hh, ht, sub_add_eq_add_sub]

end Switch

def Syncs (R : Rich w V I) (z : α × V → ZMod P) (N B : ℕ) : Prop :=
  ∀ r : Fin N, ∀ δ : I → ZMod P, ∃ t : ZMod P, ∀ a : I, ∃ k : ℕ,
    r.val * B ≤ k ∧ k < (r.val+1) * B ∧ t = δ a + k • shift R z a

theorem slots_exists (l : List (Switch R x)) (hcov : Covers R z)
    (hb : l.length * B ≤ P) (hs : Syncs R z l.length B) :
    Nonempty (Slots z B l) := by
  let δ (r : Fin l.length) := Function.extend (l.get r).label
    ((l.get r).offset z) (fun _ => 0)
  have hδ (r : Fin l.length) (t : Tag w x) :
      δ r ((l.get r).label t) = (l.get r).offset z t :=
    (l.get r).label.injective.extend_apply _ _ _
  choose T hT using fun r => hs r (δ r)
  choose k hk using hT
  let idx (r : Fin l.length) (t : Tag w x) :=
    k r ((l.get r).label t) * period R ((l.get r).label t) + (l.get r).depth t
  refine ⟨⟨hcov,hb,T,idx,?_,?_,?_⟩⟩
  · intro r t
    rw [width, ← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (hk r ((l.get r).label t)).1)
      (Nat.le_add_right _ _)
  · intro r t
    rw [width, ← Nat.mul_assoc]
    have hk' := (hk r ((l.get r).label t)).2.1
    have h := Nat.mul_le_mul_right (period R ((l.get r).label t)) hk'
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left ((l.get r).depth_lt t) _) h
  · intro r t
    have ht := (hk r ((l.get r).label t)).2.2
    rw [hδ] at ht
    rw [ht]
    exact (l.get r).align z t _

namespace Slots
variable {l : List (Switch R x)} (A : Slots z B l)

include A in
theorem stop_le (a : I) : l.length * width R B a ≤ P * period R a := by
  rw [width, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ A.bound

theorem idx_lt (r : Fin l.length) (t : Tag w x) :
    A.idx r t < P * period R ((l.get r).label t) := by
  exact lt_of_lt_of_le (A.hi r t)
    (le_trans (Nat.mul_le_mul_right _ r.isLt) (A.stop_le _))

def event (r : Fin l.length) (t : Tag w x) :=
  walk R z ((l.get r).label t) (A.idx r t)

theorem event_inj {r s : Fin l.length} {t u : Tag w x}
    (h : A.event r t = A.event s u) : r = s ∧ t = u := by
  obtain ⟨hlab,he⟩ := walk_inj R z A.cover (A.idx_lt r t) (A.idx_lt s u) h
  have hrs : r = s := by
    have lo := A.lo r t
    have hi := A.hi r t
    rw [hlab,he] at lo hi
    apply Fin.ext
    have lo' := A.lo s u
    have hi' := A.hi s u
    rcases lt_trichotomy r.val s.val with hlt|heq|hgt
    · exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ hlt) lo') hi).elim
    · exact heq
    · exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ hgt) lo) hi').elim
  subst s
  exact ⟨rfl,(l.get r).label.injective hlab⟩

def port (q : Fin l.length × Bool) : V × ZMod P := ((l.get q.1).tail q.2,A.time q.1)

theorem port_inj (i : AtGen w x) : Function.Injective A.port := by
  rintro ⟨r,b⟩ ⟨s,c⟩ h
  have e : A.event r (b,i) = A.event s (c,i) := by
    rw [event,event,A.at_pos,A.at_pos]
    exact congrArg (fun u => StateAt w (raw R z) u i.val) h
  obtain ⟨he,hf⟩ := A.event_inj e
  exact Prod.ext he (congrArg Prod.fst hf)

end Slots
end K2085.Voltage
