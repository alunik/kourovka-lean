import K2180.Profiles

/-! A repeated entrance, a simultaneous controller at a fixed offset and
a free collar on the opposite side of every entrance. -/
namespace K2180.Local
open Set K2179.Recurrence K2179.LocalRules K2179.Selectors
open K2179.Localized (Site chart I₀ shift shift_cancel separated_I₀)
noncomputable section

variable {r : ℕ}

lemma copied {p : Site} {k : ℤ} (h : Straight ternary r (2*p.1) (2*k)) :
    label r p = label r (k,p.2) := by
  rcases p with ⟨j,b⟩
  cases b
  · refine word_eq.mpr ⟨h.1,?_⟩
    intro i hi
    change (!ternary (2*j-i)) = (!ternary (2*k-i))
    simpa only [sub_eq_add_neg] using congrArg Bool.not (h.2 (-i) (by omega))
  exact straight_iff_frontWord.mp h

theorem copies (r : ℕ) (p : Site) :
    Syndetic (fun k => label r p = label r (k,p.2)) := by
  obtain ⟨B,b,h⟩ := ternary_quasiPeriodic.copies r (2*p.1)
  refine ⟨B,b,?_⟩
  intro a
  obtain ⟨m,hm,km,e⟩ := h (2*a)
  have mp := e.1
  refine ⟨m/2,by omega,by omega,copied ?_⟩
  rwa [show 2*(m/2)=m by omega]

theorem shifted_label {p q : Site} {k : ℤ} {s : ℕ} (h : label r p = label r q)
    (hk : 2*k.natAbs + s ≤ r) : label s (shift k p) = label s (shift k q) := by
  unfold label
  rw [doubled_shift,doubled_shift]
  exact word_move h hk

def Wide (T : Set Site) (D : ℤ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1+D < q.1 ∨ q.1+D < p.1

def shifted (T : Set Site) (k : ℤ) : Set Site := {p | shift (-k) p ∈ T}

theorem mem_shifted {p : Site} {T : Set Site} (k : ℤ) : shift k p ∈ shifted T k ↔ p ∈ T := by
  have h := shift_cancel p (-k)
  rw [neg_neg] at h
  change shift (-k) (shift k p) ∈ T ↔ _
  rw [h]

lemma shift_bound (p : Site) (k : ℤ) :
    p.1-k.natAbs ≤ (shift k p).1 ∧ (shift k p).1 ≤ p.1+k.natAbs := by
  unfold shift
  split <;> simp only <;> omega

lemma shifted_rule {T : Set Site} (hr : WindowRule ternary r T) (k : ℤ) :
    WindowRule ternary (2*k.natAbs + r) (shifted T k) := by
  intro p q e
  exact hr _ _ (shifted_label (k := -k) e (by omega))

lemma shifted_wide {T : Set Site} {D : ℤ} (h : Wide T D) (k : ℤ) :
    Wide (shifted T k) (D-2*k.natAbs) := by
  intro p hp q hq ne
  have nh : shift (-k) p ≠ shift (-k) q := fun eq =>
    ne ((shift_cancel p k).symm.trans ((congrArg (shift k) eq).trans (shift_cancel q k)))
  have a := shift_bound p (-k)
  have b := shift_bound q (-k)
  rcases h _ hp _ hq nh with u|u <;> omega

lemma far_atom (D : ℤ) (r₀ : ℕ) :
    ∃ r ≥ r₀, ∀ p, Wide (locations ternary (label r p)) D := by
  obtain ⟨n,_,_,hn⟩ := basic_partition ternary_quasiPeriodic (2*D.natAbs+1)
  refine ⟨max n r₀,le_max_right _ _,?_⟩
  intro p a ha b hb ne
  have eq : label (max n r₀) a = label (max n r₀) b := Eq.trans ha (Eq.symm hb)
  by_contra! h
  apply ne
  apply doubled_injective
  apply hn _ _ (word_shrink eq (le_max_left _ _))
  change (2*a.1-2*b.1).natAbs ≤ _
  omega

theorem far_return (C : Sites) (p : C.T) (D : ℤ) :
    ∃ k > D, shift k p ∈ C.T := by
  obtain ⟨B,_,e⟩ := copies C.radius p
  by_cases hp : p.val.2 = true
  · obtain ⟨n,h,_,hn⟩ := e (p.val.1+D+1)
    refine ⟨n-p.val.1,by omega,?_⟩
    have eq : shift (n-p.val.1) p = (n,p.val.2) := by simp [shift,hp]
    rw [eq]
    exact (C.rule _ _ hn).mp p.property
  obtain ⟨n,_,h,hn⟩ := e (p.val.1-D-B)
  refine ⟨p.val.1-n,by omega,?_⟩
  have eq : shift (p.val.1-n) p = (n,p.val.2) := by simp [shift,hp]
  rw [eq]
  exact (C.rule _ _ hn).mp p.property

structure Pair (C : Sites) (D : ℤ) (r₀ : ℕ) where
  U : Sites
  V : Sites
  k : ℤ
  far : D < k
  offset : V.T = shifted U.T k
  subU : U.T ⊆ C.T
  subV : V.T ⊆ C.T
  wide : Wide U.T (10*k)
  matchU : ∀ p ∈ U.T, ∀ q ∈ U.T, label r₀ p = label r₀ q
  matchV : ∀ p ∈ V.T, ∀ q ∈ V.T, label r₀ p = label r₀ q

theorem paired (C : Sites) (D : ℤ) (hD : 4 ≤ D) (r₀ : ℕ) :
    Nonempty (Pair C D r₀) := by
  obtain ⟨p,hp⟩ := C.nonempty
  obtain ⟨k,hk,kv⟩ := far_return C ⟨p,hp⟩ D
  obtain ⟨r,h₀,hr⟩ := far_atom (10*k) (2*k.natAbs + C.radius + r₀)
  let T := locations ternary (label r p)
  have hw : Wide T (10*k) := hr p
  have ct : WindowRule ternary r T := by
    intro q j e
    change (label r q = label r p) ↔ (label r j = label r p)
    exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩
  have pv : shift k p ∈ shifted T k := (mem_shifted k).mpr (show p ∈ T from rfl)
  have wv := shifted_wide hw k
  have occ {q : Site} (h : q ∈ T) : label r p = label r q := Eq.symm h
  have occ' {q : Site} (h : q ∈ shifted T k) {s : ℕ} (hs : 2*k.natAbs+s ≤ r) :
      label s (shift k p) = label s q := by
    have e := shifted_label (occ (q := shift (-k) q) h) hs
    rwa [shift_cancel] at e
  let U : Sites := ⟨T,⟨p,rfl⟩,r,ct,separated_I₀ (fun a ha b hb e => by
    have := hw a ha b hb e
    omega)⟩
  let V : Sites := ⟨shifted T k,⟨_,pv⟩,_,shifted_rule ct k,separated_I₀ (fun a ha b hb e => by
    have := wv a ha b hb e
    omega)⟩
  refine ⟨⟨U,V,k,hk,rfl,?_,?_,hw,?_,?_⟩⟩
  · exact fun _ h => (C.rule _ _ (word_shrink (occ h) (by omega : C.radius ≤ r))).mp hp
  · exact fun _ h => (C.rule _ _ (occ' h (by omega : 2*k.natAbs+C.radius ≤ r))).mp kv
  · intro a ha b hb
    exact word_shrink ((occ ha).symm.trans (occ hb)) (by omega)
  · intro a ha b hb
    exact (occ' ha (by omega : 2*k.natAbs+r₀ ≤ r)).symm.trans (occ' hb (by omega))

#print axioms paired
end
end K2180.Local
