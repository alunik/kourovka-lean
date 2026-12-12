import K2180.Compile
import K2180.TransportGeometry
import K2180.RecursionLayout

/-! Pasting one fixed list of physical maps on the refined controller
windows. Multiplication of the words is delayed until their finished
supports have been restricted to disjoint smaller sites. -/
namespace K2180.Windows
open Local Arena Transport Set
open K2179.Localized (Site chart Placed Supported region chart_injective Separated)
open K2179.Recurrence K2179.Selectors
noncomputable section
variable {A : Base.Alphabet} {T C V U : Sites} {α ι : Type}
    {f F : Line} {J : Set ℝ} {l r : ℝ} {D : ℤ}

theorem place (sep : Separated T.T J) (h : Supported J f) :
    ∃ H, Placed T.T J f H := by
  let D := fun p : T.T => chart p '' J
  let H := fun p : T.T => (pose p).put f
  have hd : Pairwise (fun p q => Disjoint (D p) (D q)) := by
    intro p q ne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact ne (Subtype.ext (sep _ p.property _ q.property _ hx _ hy he.symm))
  have hs (p : T.T) : Supported (D p) (H p) := by
    intro x hx
    have e := in_out p x
    have hn : coord p x ∉ J := fun h => hx ⟨_,h,e⟩
    change (pose p).put f x = _
    conv_lhs => rw [← e]
    exact ((pose p).put_on f _).trans ((congrArg (chart p) (h _ hn)).trans e)
  refine ⟨Transport.paste hd hs,h,?_,?_⟩
  · intro p hp x hx
    exact (Transport.paste_on hd hs ⟨p,hp⟩ (show chart p x ∈ D ⟨p,hp⟩ from ⟨x,hx,rfl⟩)).trans
      ((pose p).put_on f x)
  · intro x hx
    exact Transport.paste_off hd hs (fun ⟨p,hp⟩ => hx ⟨p,p.property,hp⟩)

theorem prescribed {m : Model A} (sep : Separated T.T (Ioo l r)) {B : Box} (hb : B.In l r)
    (h : Placed T.T J f F) (hj : J ⊆ m.π ⁻¹' B.closed) :
    Supported (target m.π T.T B) F ∧ Repeat m T l r F := by
  have sub : J ⊆ m.π ⁻¹' Ioo l r := hj.trans (preimage_mono hb.sub)
  have sep' : Separated T.T (m.π ⁻¹' Ioo l r) := by
    intro p hp q hq x hx y hy e
    have he := congrArg m.π e
    rw [m.grid,m.grid] at he
    exact sep _ hp _ hq _ hx _ hy he
  have a := h.enlarge sub sep'
  constructor
  · intro t ht
    apply h.outside
    rintro ⟨p,hp,x,hx,rfl⟩
    exact ht ⟨p,hp,_,hj hx,(m.grid _ _).symm⟩
  refine ⟨0,?_⟩
  intro p q _
  rintro _ _ ⟨t,ht,rfl,rfl⟩
  exact ⟨f t,a.supp.maps ht,(a.inside p p.property _ ht).symm,
    (a.inside q q.property _ ht).symm⟩

theorem issue_any [Finite ι] (z : State A C α) (w : Word A.d) {B : Box}
    (W : Transport.Window (FreeGroup.lift A.B) T.T l r) (hd : unitBox.In l r)
    (hb : B.In l r) (H : ι → Line) (hh : ∀ i, Supported (target z.m.π T.T B) (H i) ∧
      Repeat z.m T l r (H i)) :
    ∃ (q : T.T → Line) (out : ι → Word A.d),
      Regular (C := T) q ∧ (∀ i, Frozen (A := A) T w (out i)) ∧
      ∀ s : History.Tuple A.d, s ∘ staticIndex A = z.m.s ∘ staticIndex A →
        (gates z T).Reads (eval s w) q → ∀ i, eval s (out i) = H i := by
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨q,u,hq,hu,he⟩ := issue z w W hd hb (H ∘ e.symm) (fun i => (hh _).1) (fun i => (hh _).2)
  refine ⟨q,u ∘ e,hq,fun _ => hu _,?_⟩
  intro s hs h i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he s hs h (e i)

namespace Partition
variable (P : Partition V D)

theorem unite (v : ∀ i, (P.cells i).T → Line)
    (hv : ∀ i, Regular (C := P.cells i) (v i)) :
    ∃ q : V.T → Line, Regular (C := V) q ∧ ∀ i, restrict (P.sub i) q = v i := by
  let q := fun p : V.T => v (P.tag p) ⟨p,P.belongs p⟩
  have eq (i : P.ι) (p : (P.cells i).T) : q ⟨p,P.sub i p.property⟩ = v i p := by
    have k := P.unique ⟨p,P.sub i p.property⟩ i p.property
    unfold q
    generalize_proofs h
    revert h
    intro hh
    rw [show P.tag ⟨p,hh⟩ = i from k]
    intro
    rfl
  refine ⟨q,?_,fun i => funext (eq i)⟩
  unfold Regular at hv
  choose n hn using hv
  letI := P.finite
  obtain ⟨m,hm⟩ := (finite_range fun i => n i + (P.cells i).radius).bddAbove
  refine ⟨m,?_⟩
  intro p r he
  let i := P.tag p
  have u : n i + (P.cells i).radius ≤ m := hm (mem_range_self i)
  have hp : p.val ∈ (P.cells i).T := P.belongs p
  have hr := ((P.cells i).rule _ _ (word_shrink he (by omega : (P.cells i).radius ≤ m))).mp hp
  exact (eq i ⟨p,hp⟩).trans ((hn i ⟨p,hp⟩ ⟨r,hr⟩ (word_shrink he (by omega))).trans
    (eq i ⟨r,hr⟩).symm)
end Partition

theorem alter_static (z : State A C α) (sub : V.T ⊆ C.T) (v : V.T → Line)
    (h : Regular (C := V) v) :
    (alter z sub v h).m.s ∘ staticIndex A = z.m.s ∘ staticIndex A := by
  funext i
  exact Function.update_of_ne (static_ne A i) _ _

theorem Frozen.mono {w out : Word A.d} (h : Frozen (A := A) T w out) (sub : T.T ⊆ V.T) :
    Frozen (A := A) V w out :=
  fun m s e eq => h m s e (fun _ ⟨p,hp,hx⟩ => eq ⟨p,sub hp,hx⟩)

theorem Frozen.alter_eq {w out : Word A.d} (h : Frozen (A := A) V w out)
    (z : State A C α) (sub : U.T ⊆ C.T) (v : U.T → Line)
    (hv : Regular (C := U) v) (s : V.T ⊆ C.T) (d : Disjoint U.T V.T)
    (h₀ : z.read w) (h₁ : (alter z sub v hv).read w) :
    eval (alter z sub v hv).m.s out = eval z.m.s out := by
  apply h z.m _ (alter_static z sub v hv)
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_band.mp hx
  rw [← gate_range z p] at hx
  obtain ⟨t,rfl⟩ := hx
  let i : C.T := ⟨p,s hp⟩
  have e : (alter z sub v hv).value i = z.value i :=
    congrFun (put_elsewhere sub s d z.value v) ⟨p,hp⟩
  exact (h₁ i t).trans (by rw [e]; exact (h₀ i t).symm)

#print axioms Frozen.alter_eq
#print axioms Partition.unite
end
end K2180.Windows
