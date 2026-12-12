import K2180.TransportGuards
import K2180.RecursionSupported

/-! A preassigned chart for each of the three terminals. A single
template is valid on every cell of the partition, including disabled
entries. Its orientation is chosen before the enlargement. -/
namespace K2180.Transport
open Set Local
open K2179.Localized (Site chart shift Supported)
open Recursion (Chart Enlargement)
noncomputable section

namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))

def radius : ℤ := 5 * (P.k + M.bound + 10)

theorem rad_lt : 0 < M.radius ∧ M.radius < M.margin := by
  have := M.positive
  have := M.bound_pos
  unfold radius margin
  omega

theorem rad_lt' : -(M.radius : ℝ) < M.radius :=
  neg_lt_self (by exact_mod_cast M.rad_lt.1)

def template (sense : Bool) : Chart :=
  let c := Chart.interval (-(M.radius : ℝ)) M.radius M.rad_lt'
  if sense then c else c.flip

theorem template_range (sense : Bool) :
    range (M.template sense) = Ioo (-(M.radius : ℝ)) M.radius := by
  let c := Chart.interval (-(M.radius : ℝ)) M.radius M.rad_lt'
  have he : range c.flip = range c := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨-x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨-x,by simp⟩
  cases sense
  · change range c.flip = _
    rw [he]
    exact Chart.interval_range _ _ M.rad_lt'
  · exact Chart.interval_range _ _ M.rad_lt'

theorem template_positive : StrictMono (M.template true) := by
  intro x y xy
  have h : (orderIsoIooNegOneOne ℝ x : ℝ) < (orderIsoIooNegOneOne ℝ y : ℝ) :=
    (orderIsoIooNegOneOne ℝ).strictMono xy
  exact div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left h (sub_pos.mpr M.rad_lt')) _) (by norm_num)

theorem template_negative : StrictAnti (M.template false) :=
  fun _ _ h => M.template_positive (neg_lt_neg h)

end Markers

namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))

theorem radius_fits (i : ℤ) :
    (M.v i).val.1 - M.radius < M.pos (i-1) ∧ M.pos (i+1) < (M.v i).val.1 + M.radius := by
  have h₁ := M.gap (i-1)
  rw [sub_add_cancel] at h₁
  have h₂ := M.gap i
  have e := M.v_bounds i
  have := M.positive
  have := M.bound_pos
  unfold radius
  omega

theorem template_near (i : ℤ) (sense : Bool) :
    Nearby M.t i ⊆ range ((pose (M.v i)).comp (M.template sense)) := by
  intro x hx
  have l : ((M.v i).val.1 : ℝ) - M.radius < M.t (i-1) := by
    unfold t
    exact_mod_cast (M.radius_fits i).1
  have r : M.t (i+1) < ((M.v i).val.1 : ℝ) + M.radius := by
    unfold t
    exact_mod_cast (M.radius_fits i).2
  have h : Windows.coord (M.v i) x ∈ range (M.template sense) := by
    rw [M.template_range]
    unfold Windows.coord
    split_ifs <;> constructor <;> linarith [hx.1,hx.2]
  obtain ⟨y,hy⟩ := h
  refine ⟨y,?_⟩
  change chart (M.v i) (M.template sense y) = x
  rw [hy,Windows.in_out]

theorem reaches_lift (i : ℤ) {sense : Bool} {L : Cover} {c : Chart}
    (hc : L.maps (M.template sense) c) :
    Nearby M.t i ⊆ range ((pose (M.v i)).comp c) := by
  intro x hx
  have h : L.maps ((pose (M.v i)).comp (M.template sense)) ((pose (M.v i)).comp c) :=
    by have h' := L.comp (pose_map L (M.v i)) hc; exact h'
  apply (Enlargement.full h x).mpr
  apply M.template_near
  have e (k : ℤ) : L.π (M.t k) = M.t k :=
    fixes_integer (fun p => L.proj (pose_map L p)) _
  exact ⟨(e _).symm.le.trans (L.mono hx.1),(L.mono hx.2).trans (e _).le⟩

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))

theorem sep (j : F.ι) (sense : Bool) :
    Recursion.Separated (fun p : (F.cells j).T => (pose p).comp (M.template sense)) := by
  intro p q x y h
  have sub (u : ℝ) : M.template sense u ∈ Ioo (-(M.radius : ℝ)) M.radius := by
    rw [← M.template_range sense]
    exact mem_range_self _
  have hwide : 2 * (M.radius : ℝ) ≤ (↑(4*M.working : ℤ) : ℝ) := by
    have := M.margin_pos
    have := M.rad_lt
    unfold working margin radius at *
    exact_mod_cast (show 2 * M.radius ≤ 4*M.working by unfold working radius; omega)
  exact Subtype.ext (Windows.wide_separated (F.spaced j) hwide _ p.property _ q.property
    _ (sub x) _ (sub y) h)

theorem sep_lift (j : F.ι) {sense : Bool} {L : Cover} {c : Chart}
    (hc : L.maps (M.template sense) c) :
    Recursion.Separated (fun p : (F.cells j).T => (pose p).comp c) :=
  Enlargement.sep (L := L.toEnlargement) (fun p => by
    have h := L.comp (pose_map L p) hc
    exact h) (M.sep F j sense)

/-- Closure of the original target interval is inside the permitted macro cell. -/
theorem target_inside {A : Base.Alphabet} (m : Arena.Model A) (p : Site) :
    chart p '' Icc (-(M.radius : ℝ)) M.radius ⊆ atSite m.π p M.box := by
  rintro _ ⟨x,hx,rfl⟩
  have he (k : ℤ) : m.π k = k := fixes_integer m.grid _
  have l := m.above_base.2.1 hx.1
  have u := m.above_base.2.1 hx.2
  have h : (M.radius : ℝ) < M.margin := by exact_mod_cast M.rad_lt.2
  rw [← Int.cast_neg,he,Int.cast_neg] at l
  rw [he] at u
  exact ⟨m.π x,⟨(neg_lt_neg h).trans_le l,u.trans_lt h⟩,(m.grid p x).symm⟩

end Markers

#print axioms Markers.sep_lift
#print axioms Markers.target_inside


namespace Strip
variable {ι : Type} (S : Strip) (e : ι ↪ ℤ) {Y : ι → Chart}

theorem on_chart (sep : Recursion.Separated Y) (sub : ∀ p, S.box (e p) ⊆ range (Y p))
    (p : ι) (x : ℝ) : S.restrict e (Y p x) = S.entry (e p) (Y p x) := by
  by_cases h : Y p x ∈ S.box (e p)
  · exact S.restrict_on e h
  rw [S.supp _ _ h]
  apply S.restrict_off
  rintro ⟨q,hq⟩
  obtain ⟨y,hy⟩ := sub q hq
  exact h ((sep hy) ▸ hq)

theorem outside (sub : ∀ p, S.box (e p) ⊆ range (Y p))
    (x : ℝ) (h : ¬ Recursion.Hit Y x) : S.restrict e x = x := by
  apply S.restrict_off
  rintro ⟨p,hp⟩
  exact h ⟨p,sub p hp⟩

end Strip


def profileAt (p : Site) (f : Line) (x : ℝ) : ℝ :=
  Windows.coord p (f (chart p x))

namespace Markers

variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))
variable {a : ℤ → ℝ} {R : ℝ} {C : Line}

def Repeats (G : Guarded M.t a R C) : Prop :=
  ∃ s, ∀ i j, label s (M.v i) = label s (M.v j) → ∀ k : Fin 3, ∀ x,
    profileAt (M.v i) ((G.slots M.dir M.tag k).entry i) x =
    profileAt (M.v j) ((G.slots M.dir M.tag k).entry j) x

theorem in_target (G : Guarded M.t a R C)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R)
    {sense : Bool} {L : Cover} {c : Chart}
    (hc : L.maps (M.template sense) c) (j : F.ι) (k : Fin 3) (p : (F.cells j).T) :
    (G.slots M.dir M.tag k).box (M.number F j p) ⊆ range ((pose p).comp c) := by
  have h := M.reaches_lift (M.number F j p) hc
  rw [M.numbered] at h
  exact (G.fits M.dir M.tag wide pos k _).trans h

end Markers


namespace Markers

variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) (F : Windows.Partition P.V (4*M.working))
variable {a : ℤ → ℝ} {R : ℝ} {C : Line}

theorem terminal (G : Guarded M.t a R C) (repeated : M.Repeats G)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R)
    {sense : Bool} {L : Cover} {c : Chart}
    (hc : L.maps (M.template sense) c) (j : F.ι) (k : Fin 3) :
    ∃ m : (F.cells j).T → Line, Recursion.paste (M.sep_lift F j hc) m =
      (M.assignment F).outputs G M.dir M.tag j k ∧ Regular (C := F.cells j) m := by
  let Y := fun p : (F.cells j).T => (pose p).comp c
  let e := M.number F j
  let S := G.slots M.dir M.tag k
  have sub : ∀ p, S.box (e p) ⊆ range (Y p) := M.in_target F G wide pos hc j k
  have sep : Recursion.Separated Y := M.sep_lift F j hc
  obtain ⟨m,hm⟩ := Recursion.Access.supported_paste sep (S.outside e sub)
  obtain ⟨s,hs⟩ := repeated
  refine ⟨m,hm,s,?_⟩
  have act (p : (F.cells j).T) (x : ℝ) :
      profileAt p (S.entry (e p)) (c x) = c (m p x) := by
    have h := S.on_chart e sep sub p x
    rw [← hm,Recursion.paste_on] at h
    unfold profileAt
    change chart p (c (m p x)) = S.entry (e p) (chart p (c x)) at h
    rw [← h,Windows.out_in]
  intro p q h
  apply DFunLike.ext
  intro x
  apply c.inj
  rw [← act,← act]
  have he := hs (M.number F j p) (M.number F j q)
  rw [M.numbered,M.numbered] at he
  exact he h k _

end Markers

#print axioms Markers.terminal

end
end K2180.Transport
