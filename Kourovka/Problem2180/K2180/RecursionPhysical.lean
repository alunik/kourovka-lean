import K2180.RecursionLift

/-!
# The external correction and its changing copies

We keep the target coordinate, the first strip chart and the actual map
read out by the commutator. Equality off the updated open target fibers
is explicit and survives arbitrary interleavings with coherent lifts.
-/
namespace K2180.Recursion
open Set
noncomputable section

variable {α β : Type*} {E : ℕ × α → Chart} {t : β → Chart} {S : Line}
  {b : Chart} {c : α → Chart} {p : β → Line} {q K M : Line}

/-- A full record of charts in the real parameter and target coordinates. -/
structure Frame (α β : Type*) where
  E : ℕ × α → Chart
  t : β → Chart
  S : Line
  b : Chart
  c : α → Chart
  tower : Tower E t S
  sep : Separated c
  first : ∀ i x, E (0,i) x = b (c i x)

namespace Frame

def initial (D : Chart) (hc : Separated c) (ht : Separated t)
    (hd : ∀ j x, t j x ∉ range D) : Frame α β where
  E := copies (shift D) (D.comp small) c
  t := t
  S := shift D
  b := D.comp small
  c := c
  tower := make_tower D hc ht hd
  sep := hc
  first i x := layer_zero _ _ _

variable (f : Frame α β)

theorem extract_on (q : Line) (x : ℝ) :
    f.tower.entry q (f.b x) = f.b (paste f.sep (fun _ => q) x) := by
  by_cases hx : Hit f.c x
  · obtain ⟨i,y,rfl⟩ := hx
    rw [paste_on, ← f.first, f.tower.entry_on, f.first]
  rw [paste_off f.sep _ hx]
  apply f.tower.entry_off
  rintro ⟨i,y,hy⟩
  rw [f.first] at hy
  exact hx ⟨i,y,f.b.inj hy⟩

def ratio (p p' : β → Line) := solve f.tower.toSetup (fun j => p' j * (p j)⁻¹)
def repair (p p' : β → Line) (M : Line) :=
  paste f.sep (fun _ => f.ratio p p') * M

end Frame

structure Record (α β : Type*) where
  f : Frame α β
  p : β → Line
  q : Line
  K : Line
  M : Line

namespace Record

def start (f : Frame α β) (p : β → Line) : Record α β :=
  let q := solve f.tower.toSetup p
  ⟨f,p,q,f.tower.entry q,paste f.sep (fun _ => q)⟩

def assign (a : Record α β) (p' : β → Line) : Record α β :=
  ⟨a.f,p',change a.f.tower.toSetup a.p p' a.q,
    a.f.tower.adjust a.p p' a.K,a.f.repair a.p p' a.M⟩

structure Good (a : Record α β) : Prop where
  stores : Stored a.f.E a.f.t a.f.S a.p a.q a.K
  readout : ∀ x, a.K (a.f.b x) = a.f.b (a.M x)

theorem start_good (f : Frame α β) (p : β → Line) : (start f p).Good :=
  ⟨f.tower.store p,f.extract_on _⟩

variable {a a' : Record α β}

theorem Good.copy (h : a.Good) (i : α) (x : ℝ) :
    a.M (a.f.c i x) = a.f.c i (a.q x) := by
  apply a.f.b.inj
  rw [← h.readout,← a.f.first,h.stores.first,a.f.first]

theorem Good.hit (h : a.Good) (x : ℝ) : Hit a.f.c (a.M x) ↔ Hit a.f.c x := by
  constructor
  · rintro ⟨i,y,hy⟩
    exact ⟨i,a.q.symm y,a.M.injective (by rw [h.copy,OrderIso.apply_symm_apply,hy])⟩
  · rintro ⟨i,y,rfl⟩
    exact ⟨i,_,(h.copy i y).symm⟩

theorem Good.same_off (h : a.Good) (p' : β → Line) {x : ℝ} (hx : ¬ Hit a.f.c x) :
    (a.assign p').M x = a.M x :=
  paste_off a.f.sep (fun _ => a.f.ratio a.p p') (mt (h.hit x).mp hx)

theorem Good.terminal_change (h : a.Good) (p' : β → Line) : (a.assign p').Good where
  stores := a.f.tower.revise h.stores p'
  readout x := by
    change a.f.tower.entry (a.f.ratio a.p p') (a.K (a.f.b x)) =
      a.f.b (paste a.f.sep (fun _ => a.f.ratio a.p p') (a.M x))
    rw [h.readout,a.f.extract_on]

/-- Relations on the arrows alone. Neither storage nor recovery of the
correction is assumed in the enlarged record. -/
structure Lift (a a' : Record α β) (L : Enlargement) : Prop where
  calls : ∀ i, L.maps (a.f.E i) (a'.f.E i)
  slots : ∀ j, L.maps (a.f.t j) (a'.f.t j)
  shift : L.maps a.f.S a'.f.S
  band : L.maps a.f.b a'.f.b
  target : ∀ i, L.maps (a.f.c i) (a'.f.c i)
  entries : ∀ j, L.maps (a.p j) (a'.p j)
  param : L.maps a.q a'.q
  internal : L.maps a.K a'.K
  external : L.maps a.M a'.M

theorem Good.enlarge (h : a.Good) {L : Enlargement} (l : Lift a a' L) : a'.Good where
  stores := Enlargement.stored l.calls l.slots l.entries l.param l.shift l.internal h.stores
  readout := Enlargement.agree (L.comp l.internal l.band)
    (L.comp l.band l.external) h.readout

inductive Step : Record α β → Record α β → Prop
  | change (a : Record α β) (p' : β → Line) : Step a (a.assign p')
  | lift {a a' : Record α β} {L : Enlargement} (l : Lift a a' L) : Step a a'

theorem Good.steps (h : a.Good) (s : Relation.ReflTransGen Step a a') : a'.Good := by
  induction s with
  | refl => exact h
  | tail _ e ih =>
    cases e with
    | change p' => exact ih.terminal_change p'
    | lift l => exact ih.enlarge l

theorem stable (f : Frame α β) (p : β → Line)
    (s : Relation.ReflTransGen Step (start f p) a) :
    (a.q * a.f.S * a.q⁻¹ * a.f.S⁻¹ = a.K) ∧
    (∀ x, a.K (a.f.b x) = a.f.b (a.M x)) ∧
    (∀ i x, a.M (a.f.c i x) = a.f.c i (a.q x)) ∧
    (∀ w j x, a.q (slot a.f.E a.f.t (w,j) x) =
      slot a.f.E a.f.t (w,j) (a.p j x)) ∧
    (∀ p' x, ¬ Hit a.f.c x → (a.assign p').M x = a.M x) := by
  have h := (start_good f p).steps s
  exact ⟨h.stores.extract,h.readout,h.copy,h.stores.at_slot,
    fun p' _ hx => h.same_off p' hx⟩

end Record
end
end K2180.Recursion
