import K2180.RecursionControl

/-! The baseline controller uses fixed shifts and no installed terminals. -/
namespace K2180.Recursion.Child
open Local Arena Set
open K2179.Localized (Site chart)
noncomputable section

variable {A : Base.Alphabet} {U C : Sites} {α κ : Type} {z : State A C α}
    {s : U.T ⊆ C.T} {w u v k : Word A.d} {c : κ → Chart}

theorem position_sep {K : Set ℝ} {D : Chart} (h : K2179.Localized.Separated U.T K)
    (hd : ∀ x, D x ∈ K) : Separated (position U D) :=
  fun i j x y he => Subtype.ext (h i i.property j j.property _ (hd x) _ (hd y) he)

theorem position_finite (U : Sites) {D : Chart} (R : ℝ) (hd : ∀ x, |D x| ≤ R) :
    LocallyFinite (fun i => range (position U D i)) := by
  apply Access.site_finite R
  intro p x
  change |chart p (D x) - (p.val.1 : ℝ)| ≤ R
  cases b : p.val.2 <;> simpa [chart,b] using hd x

namespace Control

def base (hc : Separated c) (D F : Chart)
    (acts : ∀ i x, restrict s z.value i (D x) = F x) : Normal z s (ℕ × κ) where
  D := D
  F := F
  e := (frame hc).E
  ℓ := spare 0
  setup := freeSetup (frame hc).tower.toSetup none
  q _ := 1
  r _ := 1
  regular := Regular.const _
  acts := acts
  sol _ := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

def start (v : Word A.d) (hc : Separated c) (D F Y : Chart)
    (acts : ∀ i x, restrict s z.value i (D x) = F x)
    (hw : z.read w)
    (hi : Separated (position U (z.port.comp D)))
    (ho : Separated (position U (z.port.comp F)))
    (hy : Separated (position U Y))
    (hl : LocallyFinite (fun i => range (position U (z.port.comp D) i)))
    (hu : eval z.m.s u = paste hi (fun _ => shift inner))
    (hk : ∀ i x, eval z.m.s k (position U Y i x) =
      position U (z.port.comp F) i ((inner.comp small) x))
    : Control z s κ w u v k where
  B := base hc D F acts
  Y := Y
  f := frame hc
  a _ := Record.start (frame hc) (fun _ => 1)
  common _ := rfl
  track := ⟨fun _ => Record.start_good _ _,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => (empty_start (frame hc)).1.symm⟩
  regular := Regular.const _
  ctrl := by
    refine ⟨hi,ho,hy,fun _ => Record.start_good _ _,?_,?_,hk⟩
    · intro i x
      change eval z.m.s w (chart i (z.port (D x))) =
        chart i (z.port (F ((Record.start (frame hc) (fun _ => 1)).q x)))
      rw [(empty_start _).1]
      exact (base hc D F acts).access_on hw i x
    · rw [hu]
      have h (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : shift inner x = x := by
        apply inner.put_off
        rintro ⟨y,rfl⟩
        exact hx (inner_mem y)
      exact Access.guarded hi hl (S := fun _ => shift inner) (fun _ => h)

/-- No relation between an infinite pasting and its lifts is necessary:
the first correction word has value the identity. -/
theorem initial (hc : Separated c) (D F Y : Chart)
    (acts : ∀ i x, restrict s z.value i (D x) = F x)
    (hw : z.read w)
    (hi : Separated (position U (z.port.comp D)))
    (ho : Separated (position U (z.port.comp F)))
    (hy : Separated (position U Y))
    (hl : LocallyFinite (fun i => range (position U (z.port.comp D) i)))
    (hu : eval z.m.s u = paste hi (fun _ => shift inner))
    (hv : eval z.m.s v = paste ho (fun _ => shift inner))
    (hk : ∀ i x, eval z.m.s k (position U Y i x) =
      position U (z.port.comp F) i ((inner.comp small) x)) :
    eval z.m.s (Access.repair w u v k) = 1 := by
  let a := start v hc D F Y acts hw hi ho hy hl hu hk
  have e := Access.initial (I := position U (z.port.comp D)) (O := position U (z.port.comp F))
    hi ho hy (fun _ => frame hc) (fun _ _ => 1) a.read hk
  rw [Access.eval_repair,hu,hv]
  refine e.trans ?_
  simp only [(empty_start (frame hc)).2,paste_id]

#print axioms start
#print axioms initial
end Control
end
end K2180.Recursion.Child
