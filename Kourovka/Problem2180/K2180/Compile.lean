import K2180.Commission

/-! Controller words have two contracts. At setup they realize an
arbitrary finite list of repeatable maps. Thereafter keeping the value
of the access word on the controller cells keeps every output unchanged. -/
namespace K2180.Windows
open Local Arena Transport Set
open K2179.Localized (Site chart Placed Supported region chart_injective Separated)
open K2179.Recurrence K2179.Selectors
open K2179.Charts (dyad)
noncomputable section
variable {A : Base.Alphabet} {T C : Sites} {α : Type} {l r : ℝ} {n : ℕ}

def unitBox : Box := ⟨0,1,dyad.zero_mem,dyad.one_mem,by norm_num⟩

def gate (z : State A C α) (p : Site) := (pose p).comp z.port

theorem gate_range (z : State A C α) (p : Site) :
    range (gate z p) = atSite z.m.π p unitBox := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨z.m.π (z.port x),?_,(z.m.grid p (z.port x)).symm⟩
    exact (show z.port x ∈ z.m.π ⁻¹' Ioo 0 1 by
      rw [← z.macro_range]; exact mem_range_self x)
  rintro ⟨x,hx,he⟩
  have h : z.m.π (coord p y) = x := chart_injective p (by rw [← z.m.grid,in_out,he])
  have mem : coord p y ∈ range z.port := by rw [z.macro_range]; exact show z.m.π _ ∈ _ from h.symm ▸ hx
  obtain ⟨a,ha⟩ := mem
  exact ⟨a,(congrArg (chart p) ha).trans (in_out _ _)⟩

def gates (z : State A C α) (T : Sites) : Signed z.m.π T.T unitBox unitBox where
  input p := gate z p
  output p := gate z p
  range_input _ := gate_range _ _
  range_output _ := gate_range _ _
  aligned p := matches_sign (W := 1) (q := 1) (fun _ => rfl)

def Frozen (T : Sites) (w out : Word A.d) :=
  ∀ (m : Model A) (s : History.Tuple A.d), s ∘ staticIndex A = m.s ∘ staticIndex A →
    EqOn (K2180.eval s w : Line) (K2180.eval m.s w : Line) (band m.π T.T unitBox) → K2180.eval s out = K2180.eval m.s out

theorem frozen_compile (w : Word A.d) (v s c : Code A)
    (h : ∀ m : Model A, ∃ F : Set ℝ,
      Supported F (FreeGroup.lift (m.s ∘ staticIndex A) s) ∧
      MapsTo (FreeGroup.lift (m.s ∘ staticIndex A) v).symm F (band m.π T.T unitBox)) :
    Frozen (A := A) T w (compile (staticIndex A) w v s c) := by
  intro m a ha he
  obtain ⟨F,hs,hv⟩ := h m
  let R := FreeGroup.lift (m.s ∘ staticIndex A) v
  have hR : EqOn (K2180.eval a w * R⁻¹ : Line) (K2180.eval m.s w * R⁻¹ : Line) F :=
    fun _ hx => he (hv hx)
  rw [eval_compile,eval_compile,ha,fetch_eq,fetch_eq,conjugate_agree hs hR]

theorem regular_read (z : State A C α) (hd : unitBox.In l r)
    {q : T.T → Line} {U : Line} (hu : (gates z T).Reads U q)
    (hr : Repeat z.m T l r U) : Regular (C := T) q := by
  obtain ⟨k,hk⟩ := hr
  refine ⟨k,?_⟩
  intro p p' e
  ext x
  apply (gates z T).transfer hu (hk p p' e) id _ _ x
  · intro y
    refine ⟨z.port y,hd.sub' ?_,rfl,rfl⟩
    exact (show z.port y ∈ z.m.π ⁻¹' Ioo 0 1 by
      rw [← z.macro_range]; exact mem_range_self y)
  · rintro y y' ⟨t,_,h₁,h₂⟩
    exact z.port.inj ((chart_injective p h₁).symm.trans (chart_injective p' h₂))

theorem issue (z : State A C α) (w : Word A.d) {B : Box}
    (W : Transport.Window (FreeGroup.lift A.B) T.T l r) (hd : unitBox.In l r)
    (hb : B.In l r) (H : Fin n → Line) (hh : ∀ i, Supported (target z.m.π T.T B) (H i))
    (hr : ∀ i, Repeat z.m T l r (H i)) :
    ∃ (q : T.T → Line) (out : Fin n → Word A.d),
      Regular (C := T) q ∧ (∀ i, Frozen (A := A) T w (out i)) ∧
      ∀ s : History.Tuple A.d, s ∘ staticIndex A = z.m.s ∘ staticIndex A →
        (gates z T).Reads (K2180.eval s w) q → ∀ i, K2180.eval s (out i) = H i := by
  obtain ⟨v,s,c,I,Z,hv,hs,hc,hI,hZ,h⟩ := W.scopedPrepare hd hd hb n
  obtain ⟨U,hU,fetch,_,tr⟩ := h (static z.m) H hh
  obtain ⟨q,hq⟩ := (gates z T).prescribe hU
  refine ⟨q,fun i => compile (staticIndex A) w v (s i) (c i),regular_read z hd hq ?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := repeat_code (m := z.m) hv
    obtain ⟨b,hb⟩ := repeat_finite (m := z.m) (fun i => repeat_code (hs i))
    obtain ⟨d,hd⟩ := repeat_finite (m := z.m) (fun i => repeat_inv (hs i))
    obtain ⟨e,he⟩ := repeat_finite (m := z.m) (fun i => repeat_code (hc i))
    obtain ⟨f,hf⟩ := repeat_finite (m := z.m) (fun i => repeat_inv (hc i))
    obtain ⟨g,hg⟩ := repeat_finite hr
    refine ⟨a+b+d+e+f+g,?_⟩
    intro p p' k
    apply tr
    exact ⟨fun i => coincide W.sep (hI i).sub' p.property p'.property,
      fun i => coincide W.sep (hZ i).sub p.property p'.property,
      ha p p' (word_shrink k (by omega)),hb p p' (word_shrink k (by omega)),
      hd p p' (word_shrink k (by omega)),he p p' (word_shrink k (by omega)),
      hf p p' (word_shrink k (by omega)),hg p p' (word_shrink k (by omega))⟩
  · intro i
    apply frozen_compile
    intro m
    obtain ⟨_,_,_,guard,_⟩ := h (static m) (fun _ => 1) (fun _ => Supported.one _)
    obtain ⟨F,_,hF,hR⟩ := guard i
    exact ⟨F,hF,hR⟩
  · intro u hu he i
    rw [eval_compile,hu]
    exact fetch _ ((gates z T).agree he hq) i

#print axioms issue
end
end K2180.Windows
