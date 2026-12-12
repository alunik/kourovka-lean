import K2085.AttachGlue
import K2085.AttachClass
import K2085.AttachRoom

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Attach
open Equiv.Perm
variable {α V Q J : Type} {w : Word α} {N : ℕ} [Fintype J]
    (S : Seed w V) (R : AttachRegular w N Q J) (q : Q)

/-- Recover the source state from the positive tail and position,
also when the occurrence is read backwards. -/
theorem recover (p : α → Equiv.Perm Q) (s : Q × Phase w) :
    StateAt w p (EdgeAt w p s).2 s.2 = s := by
  rcases s with ⟨r,i⟩
  cases h : (rhs w i).2 <;> simp [StateAt,EdgeAt,adv,step,h]

theorem cut_unique (x : α) (s t : Q × Phase w)
    (hs : EdgeAt w R.p s = (x,q)) (ht : EdgeAt w R.p t = (x,q))
    (he : R.tr s = R.tr t) : s = t := by
  have es := recover R.p s
  have et := recover R.p t
  rw [hs] at es
  rw [ht] at et
  let i : AtGen w x := ⟨s.2,congrArg Prod.fst hs⟩
  let j : AtGen w x := ⟨t.2,congrArg Prod.fst ht⟩
  have hi : i = j := R.sep x q (show
    R.tr (StateAt w R.p q s.2) = R.tr (StateAt w R.p q t.2) from
      (congrArg R.tr es).trans (he.trans (congrArg R.tr et).symm))
  exact es.symm.trans ((congrArg (fun k : AtGen w x =>
    StateAt w R.p q k.val) hi).trans et)

theorem reg_pow (s : Q × Phase w) (n : ℕ) :
    R.tr s = R.tr ((adv w R.p ^ n) s) :=
  (R.orbit _ _).mpr ⟨n,rfl⟩

theorem reg_next (s : Q × Phase w) : R.tr s = R.tr (adv w R.p s) :=
  (R.orbit _ _).mpr ⟨1,by rw [pow_one]⟩

/-- Follow a regular track up to its unique cut, or any chosen state if
the track has no cut. -/
theorem to_cut (e : α × V) (s t : Q × Phase w) (he : R.tr s = R.tr t)
    (ht : ∀ u, R.tr u = R.tr t → EdgeAt w R.p u = (e.1,q) → u = t) :
    (adv w (perm S R q)).SameCycle (qi e s) (qi e t) := by
  obtain ⟨n,hn⟩ := (R.orbit _ _).mp he
  clear he
  induction n generalizing s with
  | zero =>
    simp only [pow_zero,one_apply] at hn
    exact (congrArg (qi e) hn).sameCycle _
  | succ n ih =>
    by_cases h : EdgeAt w R.p s = (e.1,q)
    · have he := (R.orbit s t).mpr ⟨n+1,hn⟩
      exact (congrArg (qi e) (ht _ he h)).sameCycle _
    rw [pow_succ, mul_apply] at hn
    exact (cycle_next (advance_right S R q e s h)).trans (ih _ hn)

theorem same_piece (e : α × V) (s t : Q × Phase w) (he : R.tr s = R.tr t) :
    (adv w (perm S R q)).SameCycle (qi e s) (qi e t) := by
  by_cases h : ∃ u, R.tr u = R.tr t ∧ EdgeAt w R.p u = (e.1,q)
  · obtain ⟨u,hu,hcut⟩ := h
    have ht : ∀ v, R.tr v = R.tr u → EdgeAt w R.p v = (e.1,q) → v = u :=
      fun v hv hvc => cut_unique R q e.1 v u hvc hcut hv
    exact (to_cut S R q e s u (he.trans hu.symm) ht).trans
      (to_cut S R q e t u hu.symm ht).symm
  exact to_cut S R q e s t he (fun u hu hcut => (h ⟨u,hu,hcut⟩).elim)

/-- Every intact track evolves exactly as before. -/
theorem intact_pow (e : α × V) (s : Q × Phase w)
    (hs : R.tr s ∉ cuts R q) (n : ℕ) :
    (adv w (perm S R q) ^ n) (qi e s) = qi e ((adv w R.p ^ n) s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : EdgeAt w R.p ((adv w R.p ^ n) s) ≠ (e.1,q) := by
      intro he
      have hr := recover R.p ((adv w R.p ^ n) s)
      rw [he] at hr
      exact hs (Finset.mem_image.mpr
        ⟨_,Finset.mem_univ _,(congrArg R.tr hr).trans (reg_pow R s n).symm⟩)
    rw [pow_succ', mul_apply, ih, advance_right S R q e _ h, pow_succ', mul_apply]

theorem intact_only [Finite α] [Finite V] [Finite Q] (e : α × V) (s t : Q × Phase w)
    (hs : R.tr s ∉ cuts R q)
    (he : (adv w (perm S R q)).SameCycle (qi e s) (qi e t)) :
    R.tr s = R.tr t := by
  obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
  rw [intact_pow S R q e s hs] at hn
  exact (R.orbit _ _).mpr ⟨n,qi_inj e hn⟩

/-- A path with an eventual free edge either enters its copy at this step
or agrees with the seed for one step. -/
theorem leaves (s : V × Phase w) (n : ℕ)
    (hn : free S (EdgeAt w S.p ((adv w S.p ^ n) s))) :
    ∃ (e : α × V) (t : Q × Phase w),
      (adv w (perm S R q)).SameCycle (vi α Q s) (qi e t) := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero,one_apply] at hn
    have hs := advance_left S R q s
    rw [ite_eq_left hn] at hs
    exact ⟨_,_,cycle_next hs⟩
  | succ n ih =>
    have hs := advance_left S R q s
    by_cases h : free S (EdgeAt w S.p s)
    · rw [ite_eq_left h] at hs
      exact ⟨_,_,cycle_next hs⟩
    rw [ite_eq_right h] at hs
    rw [pow_succ,mul_apply] at hn
    obtain ⟨e,t,ht⟩ := ih _ hn
    exact ⟨e,t,(cycle_next hs).trans ht⟩

variable (hne : w ≠ []) (hg : Good w (fun _ => True))

theorem reaches_copy (s : Vertex α V Q × Phase w) (hs : (joinedWindow S R q hne hg).live s) :
    ∃ (e : α × V) (t : Q × Phase w),
      (adv w (perm S R q)).SameCycle s (qi e t) := by
  rcases s with ⟨v|⟨e,r⟩,i⟩
  · have hv : v ≠ S.mark i := fun h => hs (congrArg Sum.inl h)
    obtain ⟨n,hn⟩ := S.escapes (v,i) hv
    exact leaves S R q (v,i) n hn
  · exact ⟨e,(r,i),SameCycle.rfl⟩

def representative (b : J) : Q × Phase w := (R.onto b).choose

theorem rep_tr (b : J) : R.tr (representative R b) = b := (R.onto b).choose_spec

theorem live_qi (e : α × V) (s : Q × Phase w) :
    (joinedWindow S R q hne hg).live (qi e s) := by
  change Sum.inr (e,s.1) ≠ (Sum.inl (S.mark s.2) : Vertex α V Q)
  simp

def lab (e : α × V) (b : J) : Labels (joinedWindow S R q hne hg) :=
  code _ (qi e (representative R b)) (live_qi S R q hne hg _ _)

theorem lab_of_tr (e : α × V) (s : Q × Phase w) :
    lab S R q hne hg e (R.tr s) =
      code _ (qi e s) (live_qi S R q hne hg e s) := by
  unfold lab
  rw [code_eq]
  exact same_piece S R q e _ s (rep_tr R _)

theorem lab_inj [Finite α] [Finite V] [Finite Q] (e : α × V) (b c : J)
    (hb : b ∉ cuts R q) (he : lab S R q hne hg e b = lab S R q hne hg e c) : b = c := by
  unfold lab at he
  rw [code_eq] at he
  have hn : R.tr (representative R b) ∉ cuts R q := by rwa [rep_tr]
  have h := intact_only S R q e (representative R b) (representative R c) hn he
  rwa [rep_tr,rep_tr] at h

def glued [Finite α] [Finite V] [Finite Q] :
    Pieces R q (Vertex α V Q) (Labels (joinedWindow S R q hne hg)) where
  toWindow := joinedWindow S R q hne hg
  tr := label _
  ordinary := label_ordinary _
  onto := label_onto _
  orbit := label_orbit _
  piece := by
    intro a
    obtain ⟨s,hs,ha⟩ := a.property
    obtain ⟨e,t,ht⟩ := reaches_copy S R q hne hg s hs
    refine ⟨lab S R q hne hg e, fun r => Sum.inr (e,r), R.tr t,?_,
      lab_inj S R q hne hg e,?_⟩
    · rw [lab_of_tr]
      exact ((code_eq _ _ _ _ hs).mpr ht.symm).trans (Subtype.ext ha)
    · intro r hr i
      change label (joinedWindow S R q hne hg) (StateAt w (perm S R q) (Sum.inr (e,r)) i) = _
      rw [state_right_glue S R q e r hr i, lab_of_tr]
      exact label_live _ _ _

end K2085.Attach
