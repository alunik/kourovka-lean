import K2180.Program

namespace K2180.Windows
open Local Arena Transport Set
open K2179.Localized (Site chart Placed Supported region chart_injective Separated shift translate)
noncomputable section
variable {A : Base.Alphabet} {C V : Sites} {ι τ : Type} {D : ℤ} {r : ℕ}
    {B : Stage A} {P : Local.Pair B.C D r} (M : Markers P) (F : Partition P.V (4*M.working))

def zone (P : Local.Pair C D r) : Set ℝ := Ioo (-(P.k:ℝ)) P.k

theorem room : 3*(P.k:ℝ)+5 < M.margin := by
  exact_mod_cast (show 3*P.k+5 < M.margin by
    unfold Markers.margin
    have := M.bound_pos
    have := M.positive
    omega)

theorem zone_sep (P : Local.Pair C D r) (hp : 0 < P.k) : Separated P.U.T (zone P) := by
  apply wide_separated P.wide
  push_cast
  linarith [(show 0 < (P.k:ℝ) by exact_mod_cast hp)]

theorem separated (j : F.ι) : Separated (F.cells j).T M.box.inner := by
  intro p hp q hq x hx y hy e
  exact (M.win F A j).sep _ hp _ hq _ (M.fits.sub' hx) _ (M.fits.sub' hy) e

theorem gates_fit : unitBox.In (-(M.working:ℝ)) M.working := by
  have h : 1 < (M.working:ℝ) := by
    exact_mod_cast (show 1 < M.working by
      unfold Markers.working
      have := M.positive
      have := M.bound_pos
      omega)
  exact ⟨by change -(M.working:ℝ) < 0; linarith,h⟩

theorem broadcast [Finite ι] (z : State A B.C B.α) (hz : z ∈ B.states)
    (h : ι → Line) (hs : ∀ i, Supported M.box.inner (h i)) :
    ∃ (v : P.V.T → Line) (hv : Regular (C := P.V) v) (w : F.ι → ι → Word A.d),
      (∀ j i, Frozen (A := A) (F.cells j) B.access (w j i)) ∧
      ∀ j i, Placed (F.cells j).T M.box.inner (h i)
        (eval (alter z P.subV v hv).m.s (w j i)) := by
  choose H hH using fun j i => place (separated M F j) (hs i)
  have sub : M.box.inner ⊆ z.m.π ⁻¹' M.box.closed := by
    intro y hy
    have h₁ := z.m.above_base.2.1 hy.1.le
    have h₂ := z.m.above_base.2.1 hy.2.le
    change z.m.π (-(M.margin : ℝ)) ≤ _ at h₁
    change _ ≤ z.m.π (M.margin : ℝ) at h₂
    rw [← Int.cast_neg,fixes_integer z.m.grid,Int.cast_neg] at h₁
    rw [fixes_integer z.m.grid] at h₂
    exact ⟨h₁,h₂⟩
  choose q w hq hw he using fun j => issue_any z B.access (M.win F A j) (gates_fit M)
    M.fits (H j) (fun i => prescribed (M.win F A j).sep M.fits (hH j i) sub)
  obtain ⟨v,hv,eq⟩ := F.unite q hq
  let y := alter z P.subV v hv
  have hr := B.reads y (inside B hz P.subV v hv)
  refine ⟨v,hv,w,hw,?_⟩
  intro j i
  have e : (gates z (F.cells j)).Reads (eval y.m.s B.access) (q j) := by
    intro p x
    let a : P.V.T := ⟨p,F.sub j p.property⟩
    have k : y.value ⟨p,P.subV a.property⟩ = q j p :=
      (congrFun (put_selected P.subV z.value v) a).trans (congrFun (eq j) p)
    exact (hr ⟨p,P.subV a.property⟩ x).trans (by rw [k]; rfl)
  rw [he j _ (alter_static z P.subV v hv) e i]
  exact hH j i

theorem Frozen.combine {w : Word A.d} {u : τ → Word A.d}
    (hu : ∀ j, Frozen (A := A) V w (u j)) (L : List τ) :
    Frozen (A := A) V w (Transport.combine u L) := by
  intro m s h e
  induction L with
  | nil => simp [Transport.combine,eval]
  | cons i l ih =>
    rw [show Transport.combine u (i::l) = u i ++ Transport.combine u l by simp [Transport.combine],
      History.append,History.append,hu i _ _ h e,ih]

def part (j : F.ι) := shift P.k ⁻¹' (F.cells j).T

theorem part_iff (p : Site) (j : F.ι) : p ∈ part M F j ↔
    ∃ hp : p ∈ P.U.T, F.tag (controller P ⟨p,hp⟩) = j := by
  constructor
  · intro h
    have hp : shift P.k p ∈ P.V.T := F.sub j h
    rw [P.offset] at hp
    exact ⟨(mem_shifted _).mp hp,F.unique _ j h⟩
  rintro ⟨hp,rfl⟩
  exact F.belongs (controller P ⟨p,hp⟩)

theorem all_parts {u : F.ι → Word A.d} {s : History.Tuple A.d} {f : Line}
    (h : ∀ j, Placed (part M F j) (zone P) f (eval s (u j))) (hf : Supported (zone P) f) :
    Placed P.U.T (zone P) f (eval s (Transport.combine u (M.assignment F).order)) := by
  let L := (M.assignment F).order
  have cover (p : Site) (hp : p ∈ P.U.T) : p ∈ part M F (F.tag (controller P ⟨p,hp⟩)) :=
    F.belongs (controller P ⟨p,hp⟩)
  have hd : Pairwise fun j k => Disjoint (region (part M F j) (zone P))
      (region (part M F k) (zone P)) := by
    intro j k ne
    apply disjoint_left.mpr
    rintro x ⟨p,hp,t,ht,rfl⟩ ⟨q,hq,v,hv,eq⟩
    obtain ⟨a,rfl⟩ := (part_iff M F p j).mp hp
    obtain ⟨b,rfl⟩ := (part_iff M F q k).mp hq
    have e := zone_sep P M.positive _ b _ a _ hv _ ht eq
    subst q
    exact ne rfl
  refine ⟨hf,?_,?_⟩
  · intro p hp t ht
    let i := F.tag (controller P ⟨p,hp⟩)
    have hi : chart p t ∈ region (part M F i) (zone P) := ⟨p,cover p hp,t,ht,rfl⟩
    exact (combine_inside (u := s) (w := u) (fun _ => rfl) hd
      (fun j => (h j).outside) (M.assignment F).nodup ((M.assignment F).full i) hi).trans
      ((h i).inside p (cover p hp) t ht)
  · intro x hx
    apply combine_outside (u := s) (w := u) (fun _ => rfl) (fun j => (h j).outside)
    rintro j _ ⟨p,hp,t,ht,e⟩
    obtain ⟨a,_⟩ := (part_iff M F p j).mp hp
    exact hx ⟨p,a,t,ht,e⟩

#print axioms broadcast
#print axioms all_parts
end
end K2180.Windows
