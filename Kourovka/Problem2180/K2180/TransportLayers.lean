import K2180.TransportGlue
import K2180.TransportSigned

/-! Assemble the layer outputs over a finite selector partition.
The readout lemma accepts any source of these outputs, in particular
terminal stacks with the extraction words chosen in advance. -/
namespace K2180.Transport
open Set
open K2179.Localized (Site Supported)
noncomputable section

variable {d : ℕ} {τ : Type} {T : τ → Set Site} {π : ℝ → ℝ}
variable {a b t : ℤ → ℝ} {C f g : Line} {R M : ℝ}

/-- Different types can have overlapping working windows. Each actual
gap is assigned to a unique occurrence of exactly one type. -/
structure Assignment (T : τ → Set Site) where
  number : ∀ j, T j ↪ ℤ
  unique : ∀ i j, i ≠ j → ∀ p q, number i p ≠ number j q
  cover : ∀ n, ∃ j p, number j p = n
  order : List τ
  nodup : order.Nodup
  full : ∀ j, j ∈ order

namespace Assignment

variable (P : Assignment T)

def zone (S : Strip) (j : τ) : Set ℝ :=
  {x | ∃ p, x ∈ S.box (P.number j p)}

theorem zones (S : Strip) :
    Pairwise fun j k => Disjoint (P.zone S j) (P.zone S k) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨p,hp⟩ ⟨q,hq⟩
  exact Set.disjoint_left.mp (S.disjoint (P.unique i j ne p q)) hp hq

theorem support (S : Strip) (j : τ) : Supported (P.zone S j) (S.restrict (P.number j)) :=
  fun _ hx => S.restrict_off (P.number j) hx

theorem combine_total (S : Strip) (u : History.Tuple d) (w : τ → Word d)
    (hw : ∀ j, eval u (w j) = S.restrict (P.number j)) :
    eval u (combine w P.order) = S.total := by
  rw [combine_eq hw (P.zones S) (P.support S) P.order P.nodup P.full]
  apply DFunLike.ext
  intro x
  by_cases hx : ∃ n, x ∈ S.box n
  · obtain ⟨n,hn⟩ := hx
    obtain ⟨j,p,rfl⟩ := P.cover n
    have hj : x ∈ P.zone S j := ⟨p,hn⟩
    rw [paste_on (P.zones S) (P.support S) j hj,S.restrict_on (P.number j) hn,S.on_box hn]
  rw [S.off hx]
  apply paste_off
  rintro ⟨j,p,hp⟩
  exact hx ⟨_,hp⟩

def phase (w : τ → Fin 3 → Word d) (i : Fin 3) : Word d := combine (fun j => w j i) P.order

def join (w : τ → Fin 3 → Word d) : Word d :=
  (P.phase w 0 ++ P.phase w 1) ++ P.phase w 2

theorem read_layers (L : Layers t a R C) (tag : ℤ → Bool) (u : History.Tuple d)
    (w : τ → Fin 3 → Word d)
    (hw : ∀ j i, eval u (w j i) = (L.strips tag i).restrict (P.number j)) :
    eval u (P.join w) = C := by
  have read (i : Fin 3) : eval u (P.phase w i) = (L.strips tag i).total :=
    P.combine_total _ u _ (fun j => hw j i)
  rw [join,History.append,History.append,read,read,read]
  exact L.exact_product tag

def Enclosed (π : ℝ → ℝ) (B : τ → Box) (t : ℤ → ℝ) (R : ℝ) : Prop :=
  ∀ j (p : T j), Envelope t R (P.number j p) ⊆ cell π p (B j)

theorem requests {B : τ → Box} (encl : P.Enclosed π B t R) (L : Layers t a R C)
    (tag : ℤ → Bool) (ht : Chain t) (pos : 0 < R)
    (ea : ∀ i, |a i - t i| ≤ R) (j : τ) (i : Fin 3) :
    Supported (target π (T j) (B j)) ((L.strips tag i).restrict (P.number j)) := by
  apply supported_mono (P.support _ _)
  rintro x ⟨p,hp⟩
  obtain ⟨z,hz,e⟩ := encl j p (L.fits tag ht pos ea i _ hp)
  exact ⟨p,p.property,z,hz,e⟩

end Assignment

#print axioms Assignment.read_layers
#print axioms Assignment.requests

/-- The three enclosing targets, the actual maps inside them, and the
bound are obtained from the supplied interval conjugacies. -/
theorem Assignment.factorization (P : Assignment T) {B : τ → Box}
    (encl : P.Enclosed π B t R)
    (ha : Chain a) (hb : Chain b) (ht : Chain t)
    (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
    (size : ∀ i, t (i+1) - t i ≤ M)
    (ea : ∀ i, |a i - t i| ≤ R) (eb : ∀ i, |b i - t i| ≤ R)
    (hp : ∀ i, GapMatch f g (a i) (a (i+1)) (b i) (b (i+1)))
    (tag : ℤ → Bool) :
    ∃ (C : Line) (H : τ → Fin 3 → Line),
      C * f * C⁻¹ = g ∧ (∀ i, C (a i) = b i) ∧ (∀ x, |C x - x| ≤ M + 2*R) ∧
      (∀ j i, Supported (target π (T j) (B j)) (H j i)) ∧
      ∀ {d : ℕ} (u : History.Tuple d) (w : τ → Fin 3 → Word d),
        (∀ j i, eval u (w j i) = H j i) → eval u (P.join w) = C := by
  obtain ⟨C,hcuts,hg,hc,⟨L⟩⟩ := bounded_layers ha hb ht wide pos size ea eb hp
  exact ⟨C,fun j i => (L.strips tag i).restrict (P.number j),hg,hcuts,hc,
    P.requests encl L tag ht pos ea,fun u w => P.read_layers L tag u w⟩

variable {ι : Type} {initial : ι → Line}

/-- Geometric data chosen before the contents of the three requests. -/
structure Selectors (initial : ι → Line) (T : τ → Set Site) where
  lo : τ → ℝ
  hi : τ → ℝ
  input : τ → Box
  output : τ → Box
  box : τ → Box
  available : ∀ j, Window (FreeGroup.lift initial) (T j) (lo j) (hi j)
  inside : ∀ j, (input j).In (lo j) (hi j)
  outside : ∀ j, (output j).In (lo j) (hi j)
  fits : ∀ j, (box j).In (lo j) (hi j)

/-- A version with the controller itself reading the three requests.
This interface applies when the access boxes are still freely programmable.
For maps that instead occupy the terminal stacks of another parameter use
Assignment.factorization with the three terminal extraction words. -/
theorem Selectors.conjugator (V : Selectors initial T) (P : Assignment T)
    (k : ι → Fin d) (access : τ → Word d) (tag : ℤ → Bool) :
    ∃ out : Word d, ∀ {static : ι → Line} {π : ℝ → ℝ},
      Lift π (FreeGroup.lift initial) (FreeGroup.lift static) →
      ∀ (A : ∀ j, Signed π (T j) (V.input j) (V.output j))
        {a b t : ℤ → ℝ} {R M : ℝ} {f g : Line},
      P.Enclosed π V.box t R → Chain a → Chain b → Chain t →
      (∀ i, 4*R < t (i+1) - t i) → 0 < R →
      (∀ i, t (i+1) - t i ≤ M) →
      (∀ i, |a i - t i| ≤ R) → (∀ i, |b i - t i| ≤ R) →
      (∀ i, GapMatch f g (a i) (a (i+1)) (b i) (b (i+1))) →
      ∃ (C : Line) (q : ∀ j, T j → Line), C * f * C⁻¹ = g ∧ (∀ i, C (a i) = b i) ∧
        (∀ x, |C x - x| ≤ M + 2*R) ∧
        ∀ u : History.Tuple d, u ∘ k = static →
          (∀ j, (A j).Reads (eval u (access j)) (q j)) → eval u out = C := by
  choose w h using fun j => (V.available j).signed_words (V.inside j) (V.outside j) (V.fits j)
    k (access j) 3
  refine ⟨P.join w,?_⟩
  intro static π hl A a b t R M f g encl ha hb ht wide pos size ea eb hp
  obtain ⟨C,H,hg,hcuts,hc,hs,hr⟩ :=
    P.factorization encl ha hb ht wide pos size ea eb hp tag
  choose q hq using fun j => h j hl (A j) (H j) (hs j)
  refine ⟨C,q,hg,hcuts,hc,?_⟩
  intro u hu hw
  exact hr u w (fun j => hq j u hu (hw j))

#print axioms Assignment.factorization
#print axioms Selectors.conjugator

end
end K2180.Transport
