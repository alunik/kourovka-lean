import K2180.Broadcast
import K2180.Stretch
import K2180.WitnessCode
import K2180.RecursionControlStart

/-! Issuing short transports together with long, type-specific ones. -/
namespace K2180.Windows
open Local Arena Transport Set
open K2179.Localized (Site chart Placed Supported region chart_injective Separated shift translate chart_shift)
open Recursion (Chart small spare inner)
open Recursion.Child (position)
noncomputable section
variable {A : Base.Alphabet} {C V : Sites} {ι τ : Type} {D : ℤ} {r : ℕ}
    {B : Stage A} {P : Local.Pair B.C D r} (M : Markers P) (F : Partition P.V (4*M.working))

theorem allow_shift (t : ℝ) (ht : t ∈ zone P) : t - P.k ∈ M.box.inner := by
  have hp : 0 < (P.k:ℝ) := by exact_mod_cast M.positive
  change -(M.margin:ℝ) < _ ∧ _ < (M.margin:ℝ)
  constructor <;> linarith [room M,ht.1,ht.2]

theorem bundle [Finite ι] [Finite τ] (z : State A B.C B.α) (hz : z ∈ B.states)
    (g : ι → Line) (hg : ∀ i, Supported (zone P) (g i))
    (h : τ → Line) (hh : ∀ i, Supported M.box.inner (h i)) :
    ∃ (v : P.V.T → Line) (hv : Regular (C := P.V) v) (u : ι → Word A.d) (w : F.ι → τ → Word A.d),
      (∀ i, Frozen (A := A) P.V B.access (u i)) ∧
      (∀ j i, Frozen (A := A) (F.cells j) B.access (w j i)) ∧
      (∀ i, Placed P.U.T (zone P) (g i) (eval (alter z P.subV v hv).m.s (u i))) ∧
      ∀ j i, Placed (F.cells j).T M.box.inner (h i)
        (eval (alter z P.subV v hv).m.s (w j i)) := by
  let t : ι ⊕ τ → Line := Sum.elim (fun i => translate P.k (g i)) h
  have ht : ∀ i, Supported M.box.inner (t i) := by
    rintro (i|i)
    · intro x hx
      have hn : x + P.k ∉ zone P := fun he =>
        hx (by simpa using allow_shift M _ he)
      change g i (x + P.k) - P.k = x
      rw [hg i _ hn,add_sub_cancel_right]
    exact hh i
  obtain ⟨v,hv,w,hw,e⟩ := broadcast M F z hz t ht
  let a := fun i j => w j (.inl i)
  refine ⟨v,hv,fun i => combine (a i) (M.assignment F).order,fun j i => w j (.inr i),
    fun i => Frozen.combine (u := a i) (fun j => (hw j _).mono (F.sub j)) _,
    fun j i => hw j _,?_,fun j i => e j (.inr i)⟩
  intro i
  apply all_parts M F _ (hg i)
  intro j
  exact Placed.shifted (e j (.inl i)) (allow_shift M) (hg i)

def move (P : Local.Pair C D r) (c : Chart) : Chart :=
  (Chart.whole (OrderIso.addRight (-(P.k:ℝ)))).comp c

theorem move_at (c : Chart) (j : F.ι) (p : (F.cells j).T) (x : ℝ) :
    chart p (move P c x) = chart (Witness.index M F j p) (c x) := by
  have a : shift P.k (Witness.index M F j p) = p.val := congrArg Subtype.val (M.numbered F j p)
  change chart p (c x + -(P.k:ℝ)) = _
  rw [← sub_eq_add_neg,← a,chart_shift]

theorem move_inside {c : Chart} (h : Inside (zone P) c) : Inside M.box.inner (move P c) := by
  obtain ⟨a,b,hab,he⟩ := h
  refine ⟨a-P.k,b-P.k,?_,?_⟩
  · intro x hx
    have hx' : x + P.k ∈ Icc a b := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simpa using allow_shift M _ (hab hx')
  intro x
  change c x + -(P.k:ℝ) ∈ Icc _ _
  constructor <;> linarith [(he x).1,(he x).2]

theorem put_support {J : Set ℝ} {c : Chart} (h : Inside J c) (f : Line) :
    Supported J (c.put f) := by
  intro x hx
  apply c.put_off
  rintro ⟨y,rfl⟩
  exact hx (h.sub y)

theorem paste_eq {J : Set ℝ} {T : Sites} {e : T.T → Chart} {c : Chart}
    (h : Inside J c) (he : ∀ i x, e i x = chart i (c x)) (hd : Recursion.Separated e)
    {f H : Line} (hp : Placed T.T J (c.put f) H) :
    H = Recursion.paste hd (fun _ => f) := by
  ext x
  by_cases hx : Recursion.Hit e x
  · obtain ⟨i,t,rfl⟩ := hx
    rw [Recursion.paste_on,he,he,hp.inside _ i.property _ (h.sub _),Chart.put_on]
  rw [Recursion.paste_off hd _ hx]
  by_cases hh : x ∈ region T.T J
  · obtain ⟨i,hi,y,hy,rfl⟩ := hh
    have hno : y ∉ range c := by
      rintro ⟨t,rfl⟩
      exact hx ⟨⟨i,hi⟩,t,he _ _⟩
    rw [hp.inside _ hi _ hy,c.put_off _ hno]
  exact hp.outside x hh

theorem near_eq {c : Chart} (h : Inside (zone P) c)
    (hd : Recursion.Separated (position P.U c)) {f H : Line} (hp : Placed P.U.T (zone P) (c.put f) H) :
    H = Recursion.paste hd (fun _ => f) :=
  paste_eq h (fun _ _ => rfl) hd hp

theorem far_eq {c : Chart} (h : Inside (zone P) c)
    (hd : Recursion.Separated (position P.U c)) (j : F.ι) (i : Fin 3)
    {f H : Line} (hp : Placed (F.cells j).T M.box.inner
      ((move P (c.comp (spare (i.val+1)))).put f) H) :
    H = Recursion.paste (Witness.bare_sep M F hd j i) (fun _ => f) :=
  paste_eq (move_inside M (h.comp _)) (fun p x => (move_at M F (c.comp (spare (i.val+1))) j p x).symm)
    (Witness.bare_sep M F hd j i) hp

#print axioms bundle
#print axioms far_eq
end
end K2180.Windows
