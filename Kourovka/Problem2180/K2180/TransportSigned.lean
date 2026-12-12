import K2180.TransportWords
import K2180.RecursionChart

/-! Programming in arbitrary oriented real coordinates, including
the decreasing charts in the recursive occurrence invariant. -/
namespace K2180.Transport
open Set
open K2179.Localized (Supported Site)
noncomputable section

variable {π : ℝ → ℝ} {T : Set Site} {D E B : Box}
variable {W U : Line}

def Aligned (i o : Recursion.Chart) : Prop :=
  (StrictMono i ∧ StrictMono o) ∨ (StrictAnti i ∧ StrictAnti o)

theorem matches_sign {i o : Recursion.Chart} {q : Line}
    (h : ∀ x, W (i x) = o (q x)) : Aligned i o := by
  rcases i.sign with hi|hi
  · left
    refine ⟨hi,?_⟩
    intro x y xy
    have e := W.strictMono (hi (q.symm.strictMono xy))
    rwa [h,h,q.apply_symm_apply,q.apply_symm_apply] at e
  right
  refine ⟨hi,?_⟩
  intro x y xy
  have e := W.strictMono (hi (q.symm.strictMono xy))
  rwa [h,h,q.apply_symm_apply,q.apply_symm_apply] at e

theorem signed_restriction {i o : Recursion.Chart} (ha : Aligned i o)
    (h : ∀ x, U x ∈ range o ↔ x ∈ range i) :
    ∃ q : Line, ∀ x, U (i x) = o (q x) := by
  have step (x : ℝ) : ∃ y, o y = U (i x) := (h _).mpr ⟨x,rfl⟩
  choose f hf using step
  have mono : StrictMono f := by
    intro x y xy
    rcases ha with ⟨hi,ho⟩|⟨hi,ho⟩
    · apply ho.lt_iff_lt.mp
      rw [hf,hf]
      exact U.strictMono (hi xy)
    apply ho.lt_iff_gt.mp
    rw [hf,hf]
    exact U.strictMono (hi xy)
  have onto : Function.Surjective f := by
    intro y
    have hy : U.symm (o y) ∈ range i :=
      (h _).mp (by rw [U.apply_symm_apply]; exact ⟨y,rfl⟩)
    obtain ⟨x,hx⟩ := hy
    refine ⟨x,o.inj ?_⟩
    rw [hf,hx,U.apply_symm_apply]
  exact ⟨StrictMono.orderIsoOfSurjective f mono onto,fun x => (hf x).symm⟩

structure Signed (π : ℝ → ℝ) (T : Set Site) (D E : Box) where
  input : T → Recursion.Chart
  output : T → Recursion.Chart
  range_input : ∀ p : T, range (input p) = atSite π p D
  range_output : ∀ p : T, range (output p) = atSite π p E
  aligned : ∀ p, Aligned (input p) (output p)

namespace Signed

variable (A : Signed π T D E)

def Reads (W : Line) (q : T → Line) : Prop :=
  ∀ p x, W (A.input p x) = A.output p (q p x)

theorem prescribe (hU : Carries π T D E U) : ∃ q : T → Line, A.Reads U q := by
  have h (p : T) (x : ℝ) : U x ∈ range (A.output p) ↔ x ∈ range (A.input p) := by
    rw [A.range_input,A.range_output]
    exact hU p p.property _
  choose q hq using fun p => signed_restriction (A.aligned p) (h p)
  exact ⟨q,hq⟩

theorem agree {q : T → Line} (hw : A.Reads W q) (hu : A.Reads U q) :
    EqOn W U (band π T D) := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_band.mp hx
  let j : T := ⟨p,hp⟩
  have hx' : x ∈ range (A.input j) := by rw [A.range_input]; exact hx
  obtain ⟨z,rfl⟩ := hx'
  exact (hw j z).trans (hu j z).symm

theorem transfer {ρ : ℝ → ℝ → Prop} {j j' : T} {q : T → Line}
    (h : A.Reads U q) (hU : Compatible ρ U) (σ : ℝ → ℝ)
    (hin : ∀ x, ρ (A.input j x) (A.input j' (σ x)))
    (hout : ∀ x y, ρ (A.output j x) (A.output j' y) → σ x = y) (x : ℝ) :
    σ (q j x) = q j' (σ x) := by
  have e := hU (hin x)
  rw [h,h] at e
  exact hout _ _ e

end Signed

variable {d : ℕ} {ι : Type} {initial : ι → Line} {l r : ℝ}

theorem Window.signed_words (w : Window (FreeGroup.lift initial) T l r)
    (hD : D.In l r) (hE : E.In l r) (hB : B.In l r)
    (k : ι → Fin d) (access : Word d) (n : ℕ) :
    ∃ out : Fin n → Word d,
      ∀ {static : ι → Line} {π : ℝ → ℝ}, Lift π (FreeGroup.lift initial) (FreeGroup.lift static) →
      ∀ (A : Signed π T D E) (H : Fin n → Line), (∀ i, Supported (target π T B) (H i)) →
      ∃ q : T → Line, ∀ u : History.Tuple d, u ∘ k = static →
        A.Reads (eval u access) q → ∀ i, eval u (out i) = H i := by
  obtain ⟨v,s,c,h⟩ := w.prepare hD hE hB n
  refine ⟨fun i => compile k access v (s i) (c i),?_⟩
  intro static π hl A H hH
  obtain ⟨U,hU,e⟩ := h hl H hH
  obtain ⟨q,hq⟩ := A.prescribe hU
  refine ⟨q,?_⟩
  intro u hu ha i
  rw [eval_compile,hu]
  exact e _ (A.agree ha hq) i

#print axioms matches_sign
#print axioms Window.signed_words

theorem Window.signed_local
    (w : Window (FreeGroup.lift initial) T l r)
    (hD : D.In l r) (hE : E.In l r) (hB : B.In l r)
    (k : ι → Fin d) (access : Word d) (n : ℕ) :
    ∃ (v : FreeGroup ι) (s c : Fin n → FreeGroup ι) (I Z : Fin n → Box),
      ∀ {static : ι → Line} {π : ℝ → ℝ}, Lift π (FreeGroup.lift initial) (FreeGroup.lift static) →
      ∀ (A : Signed π T D E) (H : Fin n → Line), (∀ i, Supported (target π T B) (H i)) →
      ∃ q : T → Line, (∀ u : History.Tuple d, u ∘ k = static →
        A.Reads (eval u access) q →
          ∀ i, eval u (compile k access v (s i) (c i)) = H i) ∧
      (∀ {u u' t : History.Tuple d}, u ∘ k = static → ∀ p : History.Lift u u',
        t ∘ k = u' ∘ k → EqOn (fun x => eval t access x) (fun x => eval u' access x) (p.π ⁻¹' band π T D) →
        ∀ i, eval t (compile k access v (s i) (c i)) =
          eval u' (compile k access v (s i) (c i))) ∧
      ∀ ρ, LocalData ρ (fun i => band π T (I i)) (fun i => target π T (Z i))
          (FreeGroup.lift static v) (fun i => FreeGroup.lift static (s i))
          (fun i => FreeGroup.lift static (c i)) H →
        ∀ (j j' : T) (σ : ℝ → ℝ), (∀ x, ρ (A.input j x) (A.input j' (σ x))) →
          (∀ x y, ρ (A.output j x) (A.output j' y) → σ x = y) →
          ∀ x, σ (q j x) = q j' (σ x) := by
  obtain ⟨v,s,c,I,Z,h⟩ := w.prepare_local hD hE hB n
  refine ⟨v,s,c,I,Z,?_⟩
  intro static π hl A H hH
  obtain ⟨U,hU,e,fixed,transfer⟩ := h hl H hH
  obtain ⟨q,hq⟩ := A.prescribe hU
  refine ⟨q,?_,?_,?_⟩
  · intro u hu ha i
    rw [eval_compile,hu]
    exact e _ (A.agree ha hq) i
  · intro u u' t hu p ht ha i
    obtain ⟨F,hF,hs,hR⟩ := fixed i
    rw [← hu] at hs hR
    exact lifted_change p k access v (s i) (c i) hF hs hR ht ha
  intro ρ hρ j j' σ hi ho
  exact A.transfer hq (transfer ρ hρ) σ hi ho

#print axioms Window.signed_local

theorem Window.signed_partial (w : Window (FreeGroup.lift initial) T l r)
    (hD : D.In l r) (hE : E.In l r) (hB : B.In l r)
    (k : ι → Fin d) (access : Word d) (n : ℕ) :
    ∃ out : Fin n → Word d,
      ∀ {static : ι → Line} {π : ℝ → ℝ}, Lift π (FreeGroup.lift initial) (FreeGroup.lift static) →
      ∀ (A : Signed π T D E) (P : Fin n → ∀ p : T, Partial (cell π p B)),
      ∃ q : T → Line, ∀ u : History.Tuple d, u ∘ k = static →
        A.Reads (eval u access) q → ∀ i, Supported (target π T B) (eval u (out i)) ∧
          ∀ p x, eval u (out i) (x : Ioo (P i p).a (P i p).b) = ((P i p).iso x : ℝ) := by
  obtain ⟨out,he⟩ := w.signed_words hD hE hB k access n
  refine ⟨out,?_⟩
  intro static π hl A P
  choose H hs hh using fun i => extend_family w.sep hB (P i)
  obtain ⟨q,hq⟩ := he hl A H hs
  refine ⟨q,?_⟩
  intro u hu ha i
  rw [hq u hu ha i]
  exact ⟨hs i,hh i⟩

#print axioms Window.signed_partial

end
end K2180.Transport
