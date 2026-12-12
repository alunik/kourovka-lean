import Caprace.Spine
import Caprace.Exchange
import Caprace.Probe
import Caprace.Splice

/-!
# A marked occurrence and the paths in its suffix

The finite alphabet of auxiliary tests is bounded by the initial height of
the mark. At any one level a queried address is specified by the underlying
letter and the positive input prefix of that occurrence.
-/
noncomputable section
open scoped Classical

namespace Caprace.Spine
open Schreier Probe

variable {n R H t k l : ℕ} {σ : ℕ → Bool} {D E W W' : Forest n R}

abbrev Alpha (n H : ℕ) (σ : ℕ → Bool) := {y : Letter n (σ 0) // y.height ≤ H}
abbrev Word (n H : ℕ) (σ : ℕ → Bool) := List (Signed (Alpha n H σ))

section Paths

def erase (U : Word n H σ) : List (Signed (Letter n (σ 0))) :=
  U.map (fun a => (a.1.val,a.2))

theorem red_erase (U : Word n H σ) : Red (erase U) ↔ Red U := by
  simp only [Red, erase, List.isChain_map, Subtype.val_inj]

theorem bounded_erase (U : Word n H σ) (a : Signed (Letter n (σ 0))) (ha : a ∈ erase U) :
    a.1.height ≤ H := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  exact e.1.property

theorem exists_erase (U : List (Signed (Letter n (σ 0))))
    (h : ∀ a ∈ U, a.1.height ≤ H) : ∃ V : Word n H σ, erase V = U := by
  induction U with
  | nil => exact ⟨[],rfl⟩
  | cons a U ih =>
    obtain ⟨V,hV⟩ := ih (fun e he => h e (List.mem_cons_of_mem a he))
    exact ⟨(⟨a.1,h a List.mem_cons_self⟩,a.2)::V,by simpa [erase] using hV⟩

def act (σ : ℕ → Bool) (H : ℕ) (D : Forest n R) (k : ℕ) (y : Alpha n H σ) :=
  action σ D k y.val

theorem read_erase (D : Forest n R) (k : ℕ) (U : Word n H σ) :
    readPerm (action σ D k) (erase U) = readPerm (act σ H D k) U := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    obtain ⟨y,b⟩ := a
    rw [show erase ((y,b)::U) = (y.val,b)::erase U by rfl,readPerm,readPerm,ih]
    rfl

theorem trunc_read (D : Forest n R) (U : Word n H σ)
    (h : t ≤ k) (x : Ray (width n σ) k) :
    trunc h (readPerm (act σ H D k) U x) =
      readPerm (act σ H D t) U (trunc h x) := by
  rw [← read_erase,← read_erase,read_trunc]

def pos {ι A : Type*} (p : ι → Equiv.Perm A) (e : Signed ι) (x : A) : A :=
  if e.2 then post p e x else x

theorem pos_eq {ι A : Type*} (p : ι → Equiv.Perm A) (e z : Signed ι) (x v : A)
    (h : e.1 = z.1) (he : pos p e x = pos p z v) :
    e = z ∧ x = v ∨ e = bar z ∧ x = post p z v := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := z
  change a = c at h
  subst c
  cases b <;> cases d <;> simp [pos,bar,post] at he ⊢
  · exact he
  · exact he
  · exact (p a).symm_apply_eq.mp he
  · exact he

theorem trunc_post (D : Forest n R) (e : Signed (Alpha n H σ))
    (h : t ≤ k) (x : Ray (width n σ) k) :
    trunc h (post (act σ H D k) e x) = post (act σ H D t) e (trunc h x) := by
  obtain ⟨y,b⟩ := e
  cases b
  · exact action_trunc σ D y.val h x
  · exact action_trunc_inv σ D y.val h x

theorem trunc_pos (D : Forest n R) (e : Signed (Alpha n H σ))
    (h : t ≤ k) (x : Ray (width n σ) k) :
    trunc h (pos (act σ H D k) e x) = pos (act σ H D t) e (trunc h x) := by
  unfold pos
  split
  · exact trunc_post _ _ _ _
  · rfl

def addr (ht : H+t ≤ R) (a : Alpha n H σ) (x : Ray (width n σ) t) : Address n R :=
  ⟨σ (t+1),σ t,branch σ a.val t x,by
    rw [branch_height]
    exact (Nat.add_le_add_right a.property t).trans ht⟩

@[simp] theorem addr_height (ht : H+t ≤ R) (a : Alpha n H σ) (x : Ray (width n σ) t) :
    (addr ht a x).height = a.val.height + t := branch_height σ a.val x

theorem addr_inj (ht : H+t ≤ R) {a b : Alpha n H σ} {x y : Ray (width n σ) t}
    (h : addr ht a x = addr ht b y) : a = b ∧ x = y := by
  have he : branch σ a.val t x = branch σ b.val t y := by
    simpa [addr] using h
  obtain ⟨h₁,h₂⟩ := (branch_inj σ a.val b.val x y).mp he
  exact ⟨Subtype.ext h₁,h₂⟩

end Paths
end Caprace.Spine
