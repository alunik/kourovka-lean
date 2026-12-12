import K2180.Witness
import K2180.Restrict
import K2180.GenericStops
import K2180.TransportMarkers

/-! Both families of adjustable sites miss a fixed collar about each marker,
including the extra unit needed for a preliminary enlargement. -/
noncomputable section
namespace K2180.Witness
open Set History Local Arena Generic Generic.Fibers
open K2179.Localized (Site shift)

variable {C U : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r} (M : Transport.Markers P)

lemma offsets (i : ℤ) :
    (M.pos i + P.k = (M.u i).val.1 ∧ M.pos i + 2*P.k = (M.v i).val.1) ∨
    ((M.u i).val.1 + P.k = M.pos i ∧ (M.v i).val.1 + 2*P.k = M.pos i) := by
  unfold Transport.Markers.pos
  rw [M.at_u, M.at_v]
  unfold shift
  split_ifs <;> omega

lemma source_gap (i : ℤ) (j : P.U.T) :
    M.t i + P.k ≤ center j ∨ center j + P.k ≤ M.t i := by
  have e : M.pos i + P.k ≤ j.val.1 ∨ j.val.1 + P.k ≤ M.pos i := by
    have h := offsets M i
    have hk := M.positive
    by_cases he : M.u i = j
    · subst j; omega
    have hw := P.wide _ (M.u i).property _ j.property (fun eq => he (Subtype.ext eq))
    omega
  unfold Transport.Markers.t Generic.center
  exact_mod_cast e

lemma control_gap (i : ℤ) (j : P.V.T) :
    M.t i + P.k ≤ center j ∨ center j + P.k ≤ M.t i := by
  obtain ⟨m,rfl⟩ := M.v.surjective j
  have e : M.pos i + P.k ≤ (M.v m).val.1 ∨ (M.v m).val.1 + P.k ≤ M.pos i := by
    have h := offsets M i
    have hk := M.positive
    by_cases he : i = m
    · subst m; omega
    have h' := offsets M m
    have hw := P.wide _ (M.u i).property _ (M.u m).property
      (fun eq => he (M.u.injective (Subtype.ext eq)))
    omega
  unfold Transport.Markers.t Generic.center
  exact_mod_cast e

variable {A : Base.Alphabet} {α : Type} {w : Word A.d} {S : Set ℝ}
  {z : State A C α} {L : Cover} {R : ℝ}

lemma alter_moves {sub : U.T ⊆ C.T} {u : U.T → Line} (hu : Regular (C := U) u)
    (h : Moves z.m.s w S)
    (sep : ∀ j : U.T, Disjoint S (Ioo (center j - 2) (center j + 2))) :
    Moves (alter z sub u hu).m.s w S := by
  rw [alter_tuple]
  apply h.change
  intro b _ y hy
  symm
  apply replace_fixed (s := z.m.s) (a := Base.extra A) (selected z sub) u
  intro hit
  obtain ⟨j,hj⟩ := port_window (U := U) (a := Base.extra A) z.a z.b b y hit
  exact disjoint_left.mp (sep j) hy hj

theorem protected_moves (i : ℤ) (far : R + 5 ≤ (P.k : ℝ))
    (band : S ⊆ Ioo (M.t i - R) (M.t i + R)) (h : Moves z.m.s w S)
    {u : P.U.T → Line} {hu : Regular (C := P.U) u}
    {y : State A C α} (above : L.Marks (alter z P.subU u hu).m.s y.m.s)
    {v : P.V.T → Line} (hv : Regular (C := P.V) v) :
    Moves (alter y P.subV v hv).m.s w (L.π ⁻¹' S) := by
  have sep : ∀ j : P.U.T, Disjoint S (Ioo (center j - 2) (center j + 2)) := by
    intro j
    apply disjoint_left.mpr
    rintro x hx ⟨l,r⟩
    obtain ⟨a,b⟩ := band hx
    rcases source_gap M i j with e|e <;> linarith
  apply alter_moves hv ((alter_moves (sub := P.subU) hu h sep).above above)
  intro j
  apply disjoint_left.mpr
  rintro x hx ⟨l,r⟩
  obtain ⟨a,b⟩ := band (show L.π x ∈ S from hx)
  obtain ⟨a',b'⟩ := abs_le.mp (L.bounded x)
  rcases control_gap M i j with e|e <;> linarith

#print axioms protected_moves
end K2180.Witness
