import K2180.TransportMatch
import K2180.InflationBands

/-! Repeated and reflected cuts. The interpolation is chosen per normalized
window. A core is determined on its gap by its two walls and the restriction
of the given local conjugator. -/
namespace K2180.Transport
open Set Local Windows
open K2179.Localized (Site shift chart chart_injective Supported)
open K2179.Selectors (word_shrink)
open Recursion (Chart)
noncomputable section

def unpose (p : Site) : Chart where
  fn := coord p
  sign := by
    cases h : p.2
    · right
      intro x y xy
      simp [coord,h,xy]
    · left
      intro x y xy
      simp [coord,h,xy]
  cont := by
    unfold coord
    cases h : p.2 <;> simp <;> fun_prop

theorem coord_inj (p : Site) : Function.Injective (coord p) :=
  (unpose p).inj

theorem profile_inj (p : Site) (f : Line) : Function.Injective (profileAt p f) :=
  (coord_inj p).comp (f.injective.comp (chart_injective p))

theorem profile_at (p : Site) (f : Line) (x : ℝ) :
    (unpose p).put f x = profileAt p f x := by
  have h := (unpose p).put_on f (chart p x)
  change (unpose p).put f (coord p (chart p x)) = profileAt p f x at h
  rwa [out_in] at h

theorem profile_put (p : Site) (f : Line) (x : ℝ) :
    profileAt p ((pose p).put f) x = f x := by
  change coord p ((pose p).put f (pose p x)) = f x
  rw [Chart.put_on]
  exact out_in _ _

theorem profile_mul (p : Site) (f g : Line) (x : ℝ) :
    profileAt p f (profileAt p g x) = profileAt p (f*g) x := by
  unfold profileAt
  rw [in_out]
  rfl


theorem choice_eq {U V : Line → Prop} (u : ∃ f, U f) (v : ∃ f, V f)
    (h : ∀ f, U f ↔ V f) : u.choose = v.choose := by
  have e : U = V := funext (fun f => propext (h f))
  subst V
  rfl

namespace Markers

variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a b : ℤ → ℝ} {C : Line} {R : ℝ}

theorem local_collar (i : ℤ) (R x : ℝ) :
    chart (M.mark i) x ∈ Collar M.t R i ↔ |x| ≤ 2*R := by
  unfold Collar t pos chart
  rw [abs_le]
  split <;> constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

def choices (a : ℤ → ℝ) (C : Line) (R : ℝ) (i : ℤ) (f : Line) : Prop :=
  Supported {x | |x| ≤ 2*R} f ∧ ∀ x, chart (M.mark i) x ∈ Gap a (2*i) →
    f x = profileAt (M.mark i) C x

theorem inhabited_choices (ha : GuardBand M.t R a) (hb : GuardBand M.t R b)
    (hc : ∀ i, C (a i) = b i) (pos : 0 < R) (i : ℤ) : ∃ f, M.choices a C R i f := by
  obtain ⟨J,hJ,h⟩ := ha.interpolation hb pos hc i
  refine ⟨(unpose (M.mark i)).put J,?_,?_⟩
  · intro x hx
    rw [profile_at,profileAt,hJ _ (mt (M.local_collar i R x).mp hx),out_in]
  intro x hx
  rw [profile_at,profileAt,h hx]
  rfl

end Markers


namespace Markers

variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a b : ℤ → ℝ} {C : Line} {R : ℝ}

def SameWalls (G : Guarded M.t a R C) (s : ℕ) : Prop :=
  ∀ i j, label s (M.mark i) = label s (M.mark j) →
    profileAt (M.mark i) (G.wall i) = profileAt (M.mark j) (G.wall j)

theorem install (ha : GuardBand M.t R a) (pos : 0 < R) (f : ℤ → Line)
    (hf : ∀ i, M.choices a C R i (f i))
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) :
    ∃ G : Guarded M.t a R C, ∀ i, profileAt (M.mark i) (G.wall i) = f i := by
  let J i := (pose (M.mark i)).put (f i)
  have h (i : ℤ) (x : ℝ) : J i (chart (M.mark i) x) = chart (M.mark i) (f i x) :=
    (pose _).put_on _ _
  have hs (i : ℤ) : Supported (Collar M.t R i) (J i) := by
    intro x hx
    obtain ⟨y,rfl⟩ : ∃ y, chart (M.mark i) y = x := ⟨_,in_out _ _⟩
    rw [h,(hf i).1 y (mt (M.local_collar i _ _).mpr hx)]
  have he (i : ℤ) : EqOn (J i) C (Gap a (2*i)) := by
    intro x hx
    obtain ⟨y,rfl⟩ : ∃ y, chart (M.mark i) y = x := ⟨_,in_out _ _⟩
    rw [h,(hf i).2 y hx,profileAt,in_out]
  obtain ⟨G,hG⟩ := with_walls ha M.chain wide pos J hs he
  refine ⟨G,fun i => ?_⟩
  rw [hG]
  exact funext (profile_put _ _)

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a b : ℤ → ℝ} {C : Line} {R : ℝ}

theorem coherent_walls (ha : GuardBand M.t R a) (hb : GuardBand M.t R b)
    (hra : Inflation.RegularBand M a) (law : Local.Law C) (hc : ∀ i, C (a i) = b i)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R) :
    ∃ G : Guarded M.t a R C, ∃ s, M.SameWalls G s := by
  obtain ⟨r,hr⟩ := hra
  obtain ⟨s,hs⟩ := law.windows (2*R)
  let h := M.inhabited_choices ha hb hc pos
  let f (i : ℤ) := (h i).choose
  obtain ⟨G,e⟩ := M.install ha pos f (fun i => (h i).choose_spec) wide
  refine ⟨G,max r s,?_⟩
  intro i j he
  rw [e,e]
  refine congrArg (fun F : Line => (F : ℝ → ℝ)) (choice_eq (h i) (h j) ?_)
  intro F
  unfold choices
  apply and_congr Iff.rfl
  apply forall_congr'
  intro x
  have same : chart (M.mark i) x ∈ Gap a (2*i) ↔ chart (M.mark j) x ∈ Gap a (2*j) :=
    hr i j (word_shrink he (le_max_left r s)) x
  rw [← same]
  by_cases hx : chart (M.mark i) x ∈ Gap a (2*i)
  · have bound := (M.local_collar i R x).mp (ha.inside pos i hx)
    have eq : profileAt (M.mark i) C x = profileAt (M.mark j) C x :=
      Windows.copy hs (word_shrink he (le_max_right r s)) x bound
    rw [eq]
  simp [hx]

end Markers

#print axioms Markers.coherent_walls


def rebase (p q : Site) (x : ℝ) : ℝ := coord p (chart q x)

theorem rebase_eq (p q : Site) (x : ℝ) :
    rebase p q x = if p.2 = q.2 then (offset p q : ℝ) + x else (offset p q : ℝ) - x := by
  rcases p with ⟨m,_|_⟩ <;> rcases q with ⟨n,_|_⟩ <;>
    simp [rebase,coord,chart,offset] <;> ring

theorem rebase_onto (p q : Site) : Function.Surjective (rebase p q) := by
  intro x
  exact ⟨rebase q p x,by simp [rebase]⟩

theorem profile_change {p q u v : Site} {f g : Line} (ho : offset p u = offset q v)
    (hd : p.2 = u.2 ↔ q.2 = v.2) (hf : profileAt u f = profileAt v g) :
    profileAt p f = profileAt q g := by
  have e : rebase p u = rebase q v := by
    ext x
    simp only [rebase_eq,hd,ho]
  have value (p u : Site) (f : Line) (x : ℝ) :
      profileAt p f (rebase p u x) = rebase p u (profileAt u f x) := by
    simp only [rebase,profileAt,in_out]
  ext x
  obtain ⟨y,rfl⟩ := rebase_onto p u x
  rw [value,e,value,hf]


namespace Guarded

variable {t a : ℤ → ℝ} {R : ℝ} {C : Line}
variable (G : Guarded t a R C) (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
include wide pos

theorem endpoints {i u v : ℤ} (e : (u = i ∧ v = i+1) ∨ (u = i+1 ∧ v = i))
    {x : ℝ} (hx : x ∈ OpenGap t i) : G.wall u (G.wall v x) = G.J x := by
  have ne : u ≠ v := by omega
  by_cases hv : x ∈ Collar t R v
  · rw [G.walls u _ (Set.disjoint_left.mp (G.apart ne.symm) ((G.walls v).maps hv))]
    exact (paste_on G.apart G.walls v hv).symm
  rw [G.walls v _ hv]
  by_cases hu : x ∈ Collar t R u
  · exact (paste_on G.apart G.walls u hu).symm
  rw [G.walls u _ hu]
  symm
  apply paste_off
  rintro ⟨m,hm⟩
  have ml : i ≤ m := by
    by_contra h
    have k := G.source.strict.monotone (show m+1 ≤ i by omega)
    linarith [wide m,hm.2,hx.1]
  have mr : m ≤ i+1 := by
    by_contra h
    have k := G.source.strict.monotone (show i+1+1 ≤ m by omega)
    linarith [wide (i+1),hm.1,hx.2]
  rcases (show m = u ∨ m = v by omega) with rfl|rfl
  · exact hu hm
  exact hv hm

end Guarded


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P)

def first (slot : Bool) (i : ℤ) : ℤ := Seam.atEnd M.dir slot i - 1

theorem pair (slot : Bool) (i : ℤ) :
    (i = M.first slot i ∧ M.neighbor slot i = M.first slot i + 1) ∨
    (i = M.first slot i + 1 ∧ M.neighbor slot i = M.first slot i) := by
  unfold first Seam.atEnd neighbor
  split <;> omega

theorem in_gap (slot : Bool) (i : ℤ) (x : ℝ) :
    chart (M.mark i) x ∈ OpenGap M.t (M.first slot i) ↔
      (if slot then (M.step slot i : ℝ) < x ∧ x < 0 else 0 < x ∧ x < (M.step slot i : ℝ)) := by
  unfold OpenGap t pos first Seam.atEnd step neighbor offset chart dir
  cases slot <;> cases h : (M.mark i).2 <;> simp
  all_goals first
    | (intro h; constructor <;> intro k <;> linarith)
    | (constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith)

theorem in_bound {slot : Bool} {i : ℤ} {x : ℝ}
    (hx : chart (M.mark i) x ∈ OpenGap M.t (M.first slot i)) : |x| ≤ (M.bound : ℝ) := by
  have h := (M.step_signed slot i).2
  have b := M.bound_pos
  have hl : -(M.bound : ℝ) ≤ M.step slot i := by
    exact_mod_cast (show -M.bound ≤ M.step slot i by omega)
  have hr : (M.step slot i : ℝ) ≤ M.bound := by
    exact_mod_cast (show M.step slot i ≤ M.bound by omega)
  rw [M.in_gap] at hx
  rw [abs_le]
  split at hx <;> constructor <;> linarith [hx.1,hx.2]

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a : ℤ → ℝ} {R : ℝ} {C : Line} (G : Guarded M.t a R C)

theorem local_identity (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R)
    (slot : Bool) (i : ℤ) {x : ℝ} (hx : chart (M.mark i) x ∈ OpenGap M.t (M.first slot i)) :
    profileAt (M.mark i) (G.wall i)
      (profileAt (M.mark i) (G.wall (M.neighbor slot i))
        (profileAt (M.mark i) (G.core (M.first slot i)) x)) =
    profileAt (M.mark i) C x := by
  have h := G.endpoints wide pos (M.pair slot i) ((G.cores (M.first slot i)).maps hx)
  have hc : G.J (G.core (M.first slot i) (chart (M.mark i) x)) = C (chart (M.mark i) x) := by
    rw [G.core_formula _ hx,G.J.apply_symm_apply]
  simp only [profileAt,in_out,h,hc]

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a : ℤ → ℝ} {R : ℝ} {C : Line} (G : Guarded M.t a R C)
variable (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R)
variable {s : ℕ} (walls : M.SameWalls G s)
variable (law : K2179.Baseline.RuleAt K2179.Recurrence.ternary C M.bound s)
include wide pos walls law

theorem core_eq (slot : Bool) {i j : ℤ}
    (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) :
    profileAt (M.mark i) (G.core (M.first slot i)) =
    profileAt (M.mark j) (G.core (M.first slot j)) := by
  have e := M.shrink h
  obtain ⟨hd,hn⟩ := M.adjacent slot h
  have near := walls i j e
  have far := profile_change (p := M.mark i) (q := M.mark j) (M.step_eq slot h) hd (walls _ _ hn)
  ext x
  have gap : chart (M.mark i) x ∈ OpenGap M.t (M.first slot i) ↔
      chart (M.mark j) x ∈ OpenGap M.t (M.first slot j) := by
    rw [M.in_gap,M.in_gap,M.step_eq slot h]
  by_cases hx : chart (M.mark i) x ∈ OpenGap M.t (M.first slot i)
  · have hl := M.local_identity G wide pos slot i hx
    rw [near,far] at hl
    apply profile_inj (M.mark j) (G.wall (M.neighbor slot j))
    apply profile_inj (M.mark j) (G.wall j)
    rw [hl,M.local_identity G wide pos slot j (gap.mp hx)]
    exact Windows.copy law e _ (M.in_bound hx)
  unfold profileAt
  rw [G.cores _ _ hx,G.cores _ _ (mt gap.mpr hx),out_in,out_in]

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a : ℤ → ℝ} {R : ℝ} {C : Line} (G : Guarded M.t a R C)
variable (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R)
variable {s : ℕ} (walls : M.SameWalls G s)
variable (law : K2179.Baseline.RuleAt K2179.Recurrence.ternary C M.bound s)
include wide pos walls law

theorem end_eq (slot : Bool) {i j : ℤ}
    (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) :
    profileAt (M.mark i) ((Ends.strip G.interiors M.dir M.tag slot).entry i) =
    profileAt (M.mark j) ((Ends.strip G.interiors M.dir M.tag slot).entry j) := by
  change profileAt _ (Seam.entry G.interiors.entry M.dir M.tag slot i) =
    profileAt _ (Seam.entry G.interiors.entry M.dir M.tag slot j)
  unfold Seam.entry
  by_cases hi : Seam.owner M.tag (Seam.atEnd M.dir slot i) = i
  · rw [ite_eq_left hi,ite_eq_left ((M.owns slot h).mp hi)]
    exact M.core_eq G wide pos walls law slot h
  rw [ite_eq_right hi,ite_eq_right (mt (M.owns slot h).mpr hi)]
  ext x
  simp [profileAt]

theorem outputs_eq {i j : ℤ}
    (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) (k : Fin 3) :
    profileAt (M.mark i) ((G.slots M.dir M.tag k).entry i) =
    profileAt (M.mark j) ((G.slots M.dir M.tag k).entry j) := by
  fin_cases k
  · exact walls i j (M.shrink h)
  · exact M.end_eq G wide pos walls law true h
  · exact M.end_eq G wide pos walls law false h

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a b : ℤ → ℝ} {R : ℝ} {C : Line}

theorem from_controller (i : ℤ) : shift (-2*P.k) (M.v i) = M.mark i := by
  rw [M.at_v,M.at_u]
  unfold shift
  split_ifs <;> refine Prod.ext ?_ rfl <;> dsimp <;> omega

theorem repeated (G : Guarded M.t a R C)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R)
    {s : ℕ} (walls : M.SameWalls G s)
    (law : K2179.Baseline.RuleAt K2179.Recurrence.ternary C M.bound s) : M.Repeats G := by
  refine ⟨2*(-2*P.k).natAbs + M.look s,?_⟩
  intro i j h k x
  have e := shifted_label (k := -2*P.k) (s := M.look s) h le_rfl
  rw [M.from_controller,M.from_controller] at e
  have eq : offset (M.v i) (M.mark i) = offset (M.v j) (M.mark j) := by
    rw [← M.from_controller i,← M.from_controller j,offset_shift,offset_shift]
  exact congrFun (profile_change eq (iff_of_true rfl rfl)
    (M.outputs_eq G wide pos walls law e k)) x

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {a b : ℤ → ℝ} {R : ℝ} {C : Line}

theorem regular (ha : GuardBand M.t R a) (hb : GuardBand M.t R b)
    (hra : Inflation.RegularBand M a) (law : Local.Law C) (hc : ∀ i, C (a i) = b i)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R) :
    ∃ G : Guarded M.t a R C, M.Repeats G := by
  obtain ⟨G,s,hs⟩ := M.coherent_walls ha hb hra law hc wide pos
  obtain ⟨n,hn⟩ := law.windows M.bound
  have hw : M.SameWalls G (max s n) :=
    fun i j he => hs i j (word_shrink he (le_max_left _ _))
  exact ⟨G,M.repeated G wide pos hw (hn.enlarge (le_max_right _ _))⟩

end Markers

#print axioms Markers.regular

end
end K2180.Transport
