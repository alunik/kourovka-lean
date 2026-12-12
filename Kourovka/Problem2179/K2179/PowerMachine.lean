import K2179.PowerCharts
import K2179.Bridge

namespace K2179.Wandering
open K2179.Insert
open K2179.Bridge (front_eq Admissible)

theorem finite_regular {U : Sep.Code} (h : U.Finite) : Sep.Reg U := by
  have ht := h.biUnion (fun w _ => List.finite_toSet w.tails)
  apply ht.powerset.subset
  rintro _ ⟨p, rfl⟩ v hv
  exact Set.mem_iUnion₂.mpr ⟨p ++ v, hv, (List.mem_tails v (p ++ v)).mpr ⟨p,rfl⟩⟩

theorem state_shift (b : Bool) : Sep.FiniteState (binaryShift b) := by
  let once (i : Bool) := fun x => binaryShift b (cons i x)
  let S : Set (X → X) := insert id (insert (binaryShift b) (Set.range once))
  refine ⟨S, ((Set.finite_range once).insert _).insert _, ?_⟩
  rintro (_ | ⟨i, _ | ⟨j, u⟩⟩)
  · exact ⟨binaryShift b, Or.inr (Or.inl rfl), [], fun _ => rfl⟩
  · exact ⟨once i, Or.inr (Or.inr ⟨i,rfl⟩), [], fun _ => rfl⟩
  · refine ⟨id, Or.inl rfl, ?_⟩
    cases b <;> cases i <;> cases j
    · exact ⟨false :: u, fun _ => rfl⟩
    · exact ⟨true :: false :: u, fun _ => rfl⟩
    · exact ⟨true :: true :: false :: u, fun _ => rfl⟩
    · exact ⟨true :: true :: true :: u, fun _ => rfl⟩
    · exact ⟨false :: false :: false :: u, fun _ => rfl⟩
    · exact ⟨false :: false :: true :: u, fun _ => rfl⟩
    · exact ⟨false :: true :: u, fun _ => rfl⟩
    · exact ⟨true :: u, fun _ => rfl⟩

theorem powered_shift (n : ℕ) (b : Bool) : Sep.FiniteState (power binaryShift n b) := by
  induction n with
  | zero =>
    exact ⟨{id}, Set.finite_singleton _, fun p => ⟨id, rfl, p, fun _ => rfl⟩⟩
  | succ n ih =>
    have he : power binaryShift (n+1) b = binaryShift b ∘ power binaryShift n b :=
      funext fun x => Function.iterate_succ_apply' _ _ _
    rw [he]
    exact (state_shift b).comp ih

def source (b : Bool) (j n : ℕ) : List Bool := addresses (if b then j+n else j)
def dest (b : Bool) (j n : ℕ) : List Bool := addresses (if b then j else j+n)

theorem through {j m n : ℕ} (h : crossing j m n) (b : Bool) (x : X) (f : Pair) :
    power (move m f) n b (put (source b j n) x) = put (dest b j n) (f b x) := by
  cases b
  · exact (pass_right j m n x f).trans (by rw [ite_eq_left h]; rfl)
  · exact (pass_left j m n x f).trans (by rw [ite_eq_left h]; rfl)

theorem charts {n m : ℕ} (hn : n ≤ m) (b : Bool) (x : X) :
    (∃ y, ∀ f, power (move m f) n b x = y) ∨
      ∃ j z, crossing j m n ∧ x = put (source b j n) z := by
  have hinj := Function.LeftInverse.injective ((power_valid (move_valid m blank_valid) n).undo b)
  cases b
  · rcases forward m n x with h | ⟨j, z, hj, hm, hz⟩
    · exact Or.inl h
    have hc : crossing (j-n) m n := by unfold crossing; omega
    refine Or.inr ⟨j-n, z, hc, hinj ?_⟩
    rw [hz, through hc]
    change put (addresses j) z = put (addresses (j-n+n)) z
    rw [Nat.sub_add_cancel (by omega : n ≤ j)]
  · rcases backward m n hn x with h | ⟨j, z, hj, hm, hz⟩
    · exact Or.inl h
    have hc : crossing j m n := ⟨hj, hm⟩
    refine Or.inr ⟨j, z, hc, hinj ?_⟩
    rw [hz, through hc]
    rfl

theorem finite_power {n m : ℕ} (hn : n ≤ m) :
    Admissible (fun f => power (move m f) n) := by
  refine ⟨power_family hn, fun b => ?_⟩
  let L : Bool → Sep.Code := fun c =>
    {w | c = b ∧ ∃ j, crossing j m n ∧ w = source b j n}
  refine ⟨?_, L, ?_, ?_, ?_⟩
  · change Sep.FiniteState (power (move m blank) n b)
    rw [move_blank]
    exact powered_shift n b
  · intro c
    apply finite_regular
    apply ((Set.finite_Iic m).image (fun j => source b j n)).subset
    rintro _ ⟨_, j, hj, rfl⟩
    exact ⟨j, hj.1, rfl⟩
  · rintro c _ ⟨he, j, hj, rfl⟩
    subst c
    refine ⟨dest b j n, ?_⟩
    intro f z
    rw [front_eq, front_eq]
    exact through hj _ _ _
  · intro x ho f
    rcases charts hn b x with ⟨y, hy⟩ | ⟨j, z, hj, hx⟩
    · exact (hy f).trans (hy _).symm
    · exact (ho ⟨b, source b j n, z, ⟨rfl, j, hj, rfl⟩, hx.trans (front_eq _ _).symm⟩).elim

theorem admissible_signed (m : ℕ) (n : ℤ) (hn : n.natAbs ≤ m) :
    Admissible (fun f => flip (decide (n < 0)) (power (move m f) n.natAbs)) :=
  ⟨signed_family m n hn, fun _b => (finite_power hn).rational _⟩

#print axioms admissible_signed
end K2179.Wandering
