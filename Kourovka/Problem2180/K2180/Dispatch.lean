import K2180.Station

/-! Five words on the entrances and three words for each of the
three terminal entries of each separated family. -/
namespace K2180.Windows
open Local Arena Transport Set
open K2179.Localized (Site chart Placed Supported region chart_injective Separated shift translate chart_shift)
open Recursion (Chart small spare inner)
open Recursion.Child (position)
noncomputable section
variable {A : Base.Alphabet} {C V : Sites} {ι τ : Type} {D : ℤ} {r : ℕ}
    {B : Stage A} {P : Local.Pair B.C D r} (M : Markers P) (F : Partition P.V (4*M.working))

abbrev S := Recursion.shift inner
abbrev bandChart := inner.comp small
abbrev sChart (i : Fin 3) := spare (i.val+1)

structure Dispatch (z : State A B.C B.α) (X O Y : Chart) where
  v : P.V.T → Line
  hv : Regular (C := P.V) v
  u : Fin 5 → Word A.d
  code : Witness.Code F.ι A.d
  sense : Bool
  short : ∀ i, Frozen (A := A) P.V B.access (u i)
  long : Witness.Frozen (A := A) M F code B.access
  hi : Recursion.Separated (position P.U X)
  ho : Recursion.Separated (position P.U O)
  input : eval (alter z P.subV v hv).m.s (u 0) = Recursion.paste hi (fun _ => S)
  output : eval (alter z P.subV v hv).m.s (u 1) = Recursion.paste ho (fun _ => S)
  strip : ∀ p x, eval (alter z P.subV v hv).m.s (u 2) (position P.U Y p x) =
    position P.U O p (bandChart x)
  freeIn : ∀ p : P.U.T, ∀ x, eval (alter z P.subV v hv).m.s (u 3) (chart p (z.port x)) =
    position P.U X p (spare 0 x)
  freeOut : ∀ p : P.U.T, ∀ x, eval (alter z P.subV v hv).m.s (u 4) (chart p (z.port x)) =
    position P.U O p (spare 0 x)
  inShift : ∀ j i, eval (alter z P.subV v hv).m.s (code.input j i) =
    Recursion.paste (Witness.bare_sep M F hi j i) (fun _ => S)
  outShift : ∀ j i, eval (alter z P.subV v hv).m.s (code.output j i) =
    Recursion.paste (Witness.bare_sep M F ho j i) (fun _ => S)
  transfer : ∀ j i p x, eval (alter z P.subV v hv).m.s (code.transfer j i)
    (Witness.target F (M.template sense) j p x) =
    Witness.bare M F (position P.U O) j i p (bandChart x)

theorem template_inside (b : Bool) : Inside M.box.inner (M.template b) := by
  have h : (M.radius:ℝ) < M.margin := by exact_mod_cast M.rad_lt.2
  refine ⟨-M.radius,M.radius,Icc_subset_Ioo (neg_lt_neg h) h,?_⟩
  intro x
  exact Ioo_subset_Icc_self (by rw [← M.template_range b]; exact mem_range_self _)

theorem far_transfer {O : Chart} (ho : Inside (zone P) O) :
    ∃ b : Bool, ∀ i : Fin 3, ∃ f : Line, Supported M.box.inner f ∧
      ∀ x, f (M.template b x) = move P (O.comp (sChart i)) (bandChart x) := by
  have h (i : Fin 3) := (move_inside M (ho.comp (sChart i))).comp bandChart
  have m : StrictMono (Chart.whole (OrderIso.addRight (-(P.k:ℝ)))) :=
    (OrderIso.addRight (-(P.k:ℝ))).strictMono
  rcases O.sign with e|e
  · exact ⟨true,fun i => stretch (template_inside M true) (h i)
      (Or.inl ⟨M.template_positive,(m.comp (e.comp (spare_mono (i.val+1)))).comp band_mono⟩)⟩
  exact ⟨false,fun i => stretch (template_inside M false) (h i)
    (Or.inr ⟨M.template_negative,
      (m.comp_strictAnti (e.comp_strictMono (spare_mono (i.val+1)))).comp_strictMono band_mono⟩)⟩

theorem dispatch (z : State A B.C B.α) (hz : z ∈ B.states)
    {X O Y : Chart} (hx : Inside (zone P) X) (ho : Inside (zone P) O)
    (hy : Inside (zone P) Y) (hz' : Inside (zone P) z.port)
    (ax : Aligned z.port (X.comp (spare 0))) (ao : Aligned z.port (O.comp (spare 0)))
    (ay : Aligned Y (O.comp bandChart)) : Nonempty (Dispatch M F z X O Y) := by
  obtain ⟨s,hs,es⟩ := stretch hy (ho.comp bandChart) ay
  obtain ⟨a,ha,ea⟩ := stretch hz' (hx.comp (spare 0)) ax
  obtain ⟨b,hb,eb⟩ := stretch hz' (ho.comp (spare 0)) ao
  obtain ⟨sense,t⟩ := far_transfer M ho
  choose f hf ef using t
  let g : Fin 5 → Line := ![X.put S,O.put S,s,a,b]
  let h : (Fin 3 × Fin 3) → Line := fun i =>
    ![(move P (X.comp (sChart i.2))).put S,(move P (O.comp (sChart i.2))).put S,f i.2] i.1
  have hg : ∀ i, Supported (zone P) (g i) := by
    intro i
    fin_cases i
    · exact put_support hx _
    · exact put_support ho _
    · exact hs
    · exact ha
    · exact hb
  have hh : ∀ i, Supported M.box.inner (h i) := by
    rintro ⟨j,i⟩
    fin_cases j
    · exact put_support (move_inside M (hx.comp (sChart i))) _
    · exact put_support (move_inside M (ho.comp (sChart i))) _
    · exact hf i
  obtain ⟨v,hv,u,w,hu,hw,eg,eh⟩ := bundle M F z hz g hg h hh
  let code : Witness.Code F.ι A.d := ⟨fun j i => w j (0,i),fun j i => w j (1,i),fun j i => w j (2,i)⟩
  have ix := Recursion.Child.position_sep (zone_sep P M.positive) hx.sub
  have io := Recursion.Child.position_sep (zone_sep P M.positive) ho.sub
  refine ⟨⟨v,hv,u,code,sense,hu,⟨fun j i => hw j (0,i),fun j i => hw j (1,i),
    fun j i => hw j (2,i)⟩,ix,io,near_eq hx ix (eg 0),near_eq ho io (eg 1),?_,?_,?_,?_,?_,?_⟩⟩
  · intro p x
    exact ((eg 2).inside p p.property _ (hy.sub x)).trans (congrArg (chart p) (es x))
  · intro p x
    exact ((eg 3).inside p p.property _ (hz'.sub x)).trans (congrArg (chart p) (ea x))
  · intro p x
    exact ((eg 4).inside p p.property _ (hz'.sub x)).trans (congrArg (chart p) (eb x))
  · exact fun j i => far_eq M F hx ix j i (eh j (0,i))
  · exact fun j i => far_eq M F ho io j i (eh j (1,i))
  intro j i p x
  exact ((eh j (2,i)).inside p p.property _ ((template_inside M sense).sub x)).trans
    ((congrArg (chart p) (ef i x)).trans (move_at M F (O.comp (sChart i)) j p (bandChart x)))

#print axioms dispatch
end
end K2180.Windows
