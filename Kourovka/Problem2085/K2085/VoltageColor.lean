import K2085.VoltageRoute

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Voltage

variable {α V I : Type} [Fintype I] [Fintype V] {w : Word α}
variable {R : Rich w V I} {x : α} {P B : ℕ} {z : α × V → ZMod P}
variable {l : List (Switch R x)}

def Cyclic (l : List (Switch R x)) : Prop :=
  ∀ C : I → Prop, (∀ y, C (run l y) ↔ C y) → ∀ a b, C a ↔ C b

omit [Fintype V] in
theorem schedule_travel (l : List (Switch R x)) (D : ℕ → I → Prop)
    (h : ∀ (r : Fin l.length) (a : I),
      D r.val a ↔ D (r.val+1) ((l.get r).run a)) (a : I) :
    D 0 a ↔ D l.length (run l a) := by
  induction l generalizing a D with
  | nil => exact Iff.rfl
  | cons s l ih =>
    refine (h ⟨0,Nat.succ_pos _⟩ a).trans ?_
    exact ih (fun n => D (n+1)) (fun r y => h r.succ y) (s.run a)

namespace Slots
variable (A : Slots z B l) (i : AtGen w x)
variable (C : Lift w V P → Prop) (inv : ∀ s, C (adv w (A.route i) s) ↔ C s)

include A i inv

theorem span_iff (a : I) {m n : ℕ} (hmn : m ≤ n) (hstop : n ≤ P * period R a)
    (hfree : ∀ r t, (l.get r).label t = a → m ≤ A.idx r t → A.idx r t < n → False) :
    C (walk R z a m) ↔ C (walk R z a n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n hm ih =>
    refine (ih (by omega) (fun r t h h₁ h₂ => hfree r t h h₁ (by omega))).trans ?_
    rcases A.route_cases i (walk R z a n) with he|⟨r,t,he⟩
    · rw [walk_succ,← he,inv]
    · obtain ⟨ha,hn⟩ := walk_inj R z A.cover hstop (A.idx_lt r t) he
      exact (hfree r t ha.symm (by omega) (by omega)).elim

theorem block_iff (r : Fin l.length) (a : I) {m n : ℕ}
    (hlo : r.val * width R B a ≤ m) (hmn : m ≤ n)
    (hhi : n ≤ (r.val+1) * width R B a)
    (hfree : ∀ t, (l.get r).label t = a → m ≤ A.idx r t → A.idx r t < n → False) :
    C (walk R z a m) ↔ C (walk R z a n) := by
  apply A.span_iff i C inv a hmn (le_trans hhi
    (le_trans (Nat.mul_le_mul_right _ r.isLt) (A.stop_le a)))
  intro s t ht hm hn
  have lo := A.lo s t
  have hi := A.hi s t
  rw [ht] at lo hi
  rcases lt_trichotomy s.val r.val with h|h|h
  · exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ h) (hlo.trans hm))) hi
  · have eq : s = r := Fin.ext h
    subst s
    exact hfree _ ht hm hn
  · exact (not_lt_of_ge (le_trans hhi (le_trans (Nat.mul_le_mul_right _ h) lo))) hn

theorem before (r : Fin l.length) (t : Tag w x) :
    C (walk R z ((l.get r).label t) (r.val * width R B ((l.get r).label t))) ↔
      C (A.event r t) := by
  apply A.block_iff i C inv r _ le_rfl (A.lo r t) (A.hi r t).le
  intro u hu _ h
  have e := (l.get r).label.injective hu
  subst u
  omega

theorem after (r : Fin l.length) (t : Tag w x) :
    C (adv w (raw R z) (A.event r t)) ↔
      C (walk R z ((l.get r).label t) ((r.val+1) * width R B ((l.get r).label t))) := by
  rw [event,← walk_succ]
  apply A.block_iff i C inv r _ ((A.lo r t).trans (Nat.le_succ _)) (A.hi r t) le_rfl
  intro u hu h _
  have e := (l.get r).label.injective hu
  subst u
  omega

theorem goes (r : Fin l.length) (a : I) :
    C (walk R z a (r.val * width R B a)) ↔
    C (walk R z ((l.get r).run a) ((r.val+1) * width R B ((l.get r).run a))) := by
  by_cases h : a ∈ (l.get r).supp
  · obtain ⟨b,j,rfl⟩ := ((l.get r).mem_supp _).mp h
    rw [Switch.run_label]
    refine (A.before i C inv r (b,j)).trans ?_
    refine (inv _).symm.trans ?_
    rw [A.event_step i]
    exact A.after i C inv r (other (b,j))
  · rw [(l.get r).run_out h]
    apply A.block_iff i C inv r _ le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ _)) le_rfl
    intro t ht _ _
    exact h (((l.get r).mem_supp _).mpr ⟨t.1,t.2,ht⟩)

theorem finish (a : I) {n : ℕ}
    (hl : l.length * width R B a ≤ n) (hn : n ≤ P * period R a) :
    C (walk R z a n) ↔ C (walk R z a 0) := by
  rw [← walk_close R z a]
  apply A.span_iff i C inv a hn le_rfl
  intro r t ht hm _
  have h := A.hi r t
  rw [ht] at h
  exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ r.isLt) (hl.trans hm))) h

theorem roots (hl : Cyclic l) (a b : I) :
    C (walk R z a 0) ↔ C (walk R z b 0) := by
  apply hl (fun y => C (walk R z y 0)) _ a b
  intro y
  have h := schedule_travel l (fun n t => C (walk R z t (n * width R B t)))
    (A.goes i C inv) y
  simpa only [Nat.zero_mul] using
    (h.trans (A.finish i C inv (run l y) le_rfl (A.stop_le _))).symm

theorem boundaries (hl : Cyclic l) {n : ℕ} (hn : n ≤ l.length) (a b : I) :
    C (walk R z a (n * width R B a)) ↔ C (walk R z b 0) := by
  induction n generalizing a with
  | zero => simpa using A.roots i C inv hl a b
  | succ n ih =>
    let r : Fin l.length := ⟨n,hn⟩
    have h := A.goes i C inv r ((l.get r).run a)
    rw [Switch.run_run] at h
    exact h.symm.trans (ih (Nat.le_of_succ_le hn) _)

theorem inside (hl : Cyclic l) (r : Fin l.length) (a b : I) {n : ℕ}
    (hlo : r.val * width R B a ≤ n) (hhi : n < (r.val+1) * width R B a) :
    C (walk R z a n) ↔ C (walk R z b 0) := by
  by_cases h : ∃ t, (l.get r).label t = a ∧ A.idx r t < n
  · obtain ⟨t, ht, htn⟩ := h
    refine Iff.trans ?_ (A.boundaries i C inv hl r.isLt a b)
    apply A.block_iff i C inv r _ hlo hhi.le le_rfl
    intro u hu hu' _
    have he := (l.get r).label.injective (hu.trans ht.symm)
    subst u
    omega
  · refine Iff.trans ?_ (A.boundaries i C inv hl (Nat.le_of_lt r.isLt) a b)
    symm
    apply A.block_iff i C inv r _ le_rfl hlo hhi.le
    intro t ht _ ht'
    exact h ⟨t,ht,ht'⟩

theorem all_walk (hl : Cyclic l) (a b : I) {n : ℕ} (hn : n < P * period R a) :
    C (walk R z a n) ↔ C (walk R z b 0) := by
  by_cases h : l.length * width R B a ≤ n
  · exact (A.finish i C inv _ h hn.le).trans (A.roots i C inv hl a b)
  have hp : 0 < width R B a := by
    by_contra! h'
    simp [Nat.eq_zero_of_le_zero h'] at h
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr (lt_of_not_ge h)
  let r : Fin l.length := ⟨n / width R B a,hdiv⟩
  exact A.inside i C inv hl r a b (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))

omit inv in
theorem joined [NeZero P] (hl : Cyclic l) :
    Joined w (V × ZMod P) (A.window i) := by
  intro s t hs ht
  let F := adv w (A.route i)
  let Col := F.SameCycle s
  have hC (u) : Col (F u) ↔ Col u := Equiv.Perm.sameCycle_apply_right
  obtain ⟨a,m,hm,em⟩ := walk_covers R z A.cover (s := s) hs
  obtain ⟨b,n,hn,en⟩ := walk_covers R z A.cover (s := t) ht
  have h := (A.all_walk i Col hC hl a a hm).trans (A.all_walk i Col hC hl b a hn).symm
  rw [em,en] at h
  have ht' : F.SameCycle s t := h.mp (Equiv.Perm.SameCycle.refl _ _)
  exact ht'.exists_nat_pow_eq

end Slots
end K2085.Voltage
