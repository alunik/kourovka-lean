import K2180.GenericDistrict

/-! Transfer a whole protected correction by the signed change of site
coordinates. The path to the first altered input is a suffix preceded by
an integer number of whole iterates. All its letter positions are tested
on the source side only. -/

noncomputable section
namespace K2180.Generic.Fibers

open History Set

variable {I T : Type} {d : ℕ} (L : Fibers I d)

def Match (g : ℝ → ℝ) (i j : I) : Prop := ∀ z, g (L.box i z) = L.box j z

def Commutes (s : Tuple d) (w : Word d) (W : Set I) (g : ℝ → ℝ) : Prop :=
  ∀ i ∈ W, ∀ b u v, w = u ++ b :: v → ∀ z,
    g (signed s b (L.box (L.walk v i) z)) = signed s b (g (L.box (L.walk v i) z))

def approach (b : Letter d) (v : Word d) := if b.2 then v else b :: v

lemma approach_eq (b : Letter d) (v : Word d) (i : I) :
    L.walk (approach b v) i = L.entry b (L.walk v i) := by
  rcases b with ⟨b,_|_⟩ <;> rfl

variable {L} {a : Fin d} {s : Tuple d} {w : Word d} {W S : Set I} {g : ℝ → ℝ}
  {site : S → T} {t u : T}

theorem district_pow (i : I) (n : ℤ) :
    (L.walk w ^ n) i ∈ L.district w a site t ↔ i ∈ L.district w a site t := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m+n,?_⟩
    rw [zpow_add]
    exact hm
  · rintro ⟨m,hm⟩
    refine ⟨m-n,?_⟩
    change (L.walk w ^ (m-n) * L.walk w ^ n) i ∈ _
    rw [← zpow_add,sub_add_cancel]
    exact hm

theorem Commutes.part (hc : L.Commutes s w W g) (h : L.Coherent s) (i : I)
    (hi : i ∈ W) (j : I) (u v : Word d) (hw : w = u ++ v) :
    L.Match g (L.walk v i) (L.walk v j) ↔ L.Match g i j := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih =>
    rw [← ih (u ++ [b]) (by simpa using hw)]
    constructor
    · intro e z
      apply (signed s b).injective
      rw [← hc i hi b u v hw z,base_signed h,base_signed h]
      exact e z
    · intro e z
      change g (L.box (L.turn b (L.walk v i)) z) = L.box (L.turn b (L.walk v j)) z
      rw [← base_signed h b,← base_signed h b,hc i hi b u v hw z,e]

theorem Commutes.iterate (hc : L.Commutes s w (L.district w a site t) g) (h : L.Coherent s)
    (i : I) (hi : i ∈ L.district w a site t) (j : I) (n : ℤ) :
    L.Match g ((L.walk w ^ n) i) ((L.walk w ^ n) j) ↔ L.Match g i j := by
  have step (m : ℤ) :
      L.Match g ((L.walk w ^ (m+1)) i) ((L.walk w ^ (m+1)) j) ↔
      L.Match g ((L.walk w ^ m) i) ((L.walk w ^ m) j) := by
    rw [add_comm m,zpow_add,zpow_one]
    exact hc.part h _ ((district_pow i m).mpr hi) _ [] w rfl
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ k ih => exact (step _).trans ih
  | pred k ih =>
    have e := step (-(k:ℤ)-1)
    rw [sub_add_cancel] at e
    exact e.symm.trans ih

theorem Commutes.transfer (hc : L.Commutes s w (L.district w a site t) g) (h : L.Coherent s)
    (ports : ∀ i ∈ slice site t, ∃ j ∈ slice site u, L.Match g i j)
    (i : I) (hi : i ∈ L.district w a site t) :
    ∃ j ∈ L.district w a site u, L.Match g i j := by
  obtain ⟨n,b,r,v,hw,hb,hx⟩ := show ∃ n : ℤ, (L.walk w ^ n) i ∈
    L.exposed w (L.calls a (slice site t)) from hi
  obtain ⟨j,hj,e⟩ := ports _ hx
  obtain ⟨k,rfl⟩ := (L.walk (approach b v)).surjective j
  obtain ⟨l,rfl⟩ := (L.walk w ^ n).surjective k
  have hp : ∃ r', w = r' ++ approach b v := by
    unfold approach
    split
    · exact ⟨r ++ [b],by simpa using hw⟩
    · exact ⟨r,hw⟩
  obtain ⟨r',hr⟩ := hp
  rw [approach_eq] at hj
  refine ⟨l,⟨n,b,r,v,hw,hb,hj⟩,(hc.iterate h i hi l n).mp ?_⟩
  apply (hc.part h _ ((district_pow i n).mpr hi) _ r' _ hr).mp
  rw [L.approach_eq b v ((L.walk w ^ n) i)]
  exact e

end K2180.Generic.Fibers
