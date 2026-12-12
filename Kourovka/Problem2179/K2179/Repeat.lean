import K2179.Stages
import K2179.Baseline

/-! Repeat a finite prescription by a bounded window rule. This file
also reduces finding a moving baseline to forward evaluation on dyadics. -/
namespace K2179.Stages
open K2179.Recurrence K2179.Selectors K2179.Units
noncomputable section

theorem dense_dyad : Dense (Charts.dyad : Set ℝ) := by
  apply dense_iff_exists_between.mpr
  intro x y hy
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hy) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  let d := (2 : ℝ)⁻¹ ^ n
  have hd : 0 < d := by unfold d; positivity
  have dm : d ∈ Charts.dyad := by
    unfold d
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact Charts.two_pow _
  let k := ⌊x/d⌋
  have kl : (k : ℝ)*d ≤ x := (le_div_iff₀ hd).mp (Int.floor_le _)
  have kr : x < ((k : ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  have lt : d < y-x := hn
  exact ⟨_,Charts.dyad.mul_mem (show (k : ℝ)+1 ∈ Charts.dyad by
    exact Charts.dyad.add_mem (by simp) Charts.dyad.one_mem) dm,kr,by linarith⟩

def FinitePieces (q : Values) : Prop := ∀ i, Insert.perm (q i).property ∈ Rotations.F

theorem repeat_on (q : Values) (hq : FinitePieces q) (I : Finset ℤ) :
    ∃ r : Values, FinitePieces r ∧ (∀ m ∈ I, r m = q m) ∧
      ∃ k : ℕ, ∀ m n : ℤ,
        word ternary k ⟨m,ternary m⟩ = word ternary k ⟨n,ternary n⟩ → r m = r n := by
  classical
  obtain ⟨k,hk⟩ := ternary_quasiPeriodic.finite_separation I
  let tag := fun m => word ternary k ⟨m,ternary m⟩
  let f (w : Window k) := if h : ∃ m ∈ I, tag m = w then q h.choose else Units.empty
  refine ⟨fun m => f (tag m),?_,?_,k,fun _ _ e => congrArg f e⟩
  · intro m
    change Insert.perm (f (tag m)).property ∈ Rotations.F
    by_cases h : ∃ j ∈ I, tag j = tag m
    · have e : f (tag m) = q h.choose := dite_eq_left h
      rw [e]
      exact hq _
    · have e : f (tag m) = Units.empty := dite_eq_right h
      rw [e]
      exact Rotations.F.one_mem
  · intro m hm
    have h : ∃ j ∈ I, tag j = tag m := ⟨m,hm,rfl⟩
    have e := hk h.choose h.choose_spec.1 m hm (word_same h.choose_spec.2)
    exact (show f (tag m) = q h.choose from dite_eq_left h).trans (congrArg q e)

/-- The units hit by the finite test set are all that need to agree. -/
theorem repeat_tests (G : Grid) (q : Values) (hq : FinitePieces q) (Y : Finset ℝ) :
    ∃ r : Values, FinitePieces r ∧ (∀ y ∈ Y, G.extra r y = G.extra q y) ∧
      ∃ k : ℕ, ∀ m n : ℤ,
        word ternary k ⟨m,ternary m⟩ = word ternary k ⟨n,ternary n⟩ → r m = r n := by
  obtain ⟨r,hr,e,h⟩ := repeat_on q hq (Y.image (fun y => G.tile ⌊y⌋))
  refine ⟨r,hr,?_,h⟩
  intro y hy
  have he : r (G.tile ⌊y⌋) = q (G.tile ⌊y⌋) := e _ (Finset.mem_image_of_mem _ hy)
  have hm : G.maps r ⌊y⌋ = G.maps q ⌊y⌋ := by
    unfold Stage.maps
    exact congrArg (fun p : Parameter => oriented (G.pos ⌊y⌋) ((G.letter ⌊y⌋).ok.family.valid _ p.property)) he
  change action (G.maps r) y = action (G.maps q) y
  rw [action, action, hm]

namespace Alphabet
variable (A : Alphabet)

abbrev signed (G : Grid) (q : Values) :=
  Barriers.signed (fun i : Fin A.d × Bool => !i.2) (fun i => A.tuple G q i.1)

theorem agrees (G : Grid) (q r : Values) (i : Fin A.d) (x : ℝ)
    (h : G.extra r x = G.extra q x) : A.tuple G q i x = A.tuple G r i x := by
  obtain ⟨i,rfl⟩ := A.index.surjective i
  cases i
  · rw [A.extra,A.extra,h]
  · rw [A.static,A.static]

theorem tests_aux {ι : Type} (w : List ι) (σ : ι → Bool) (F : ι → Line)
    (h : Barriers.eval (Barriers.signed σ F) w ≠ 1)
    (d : ∀ i y, F i y ∈ Charts.dyad ↔ y ∈ Charts.dyad) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, y ∈ Charts.dyad) ∧
      ∀ K : ι → Line, (∀ y ∈ Y, ∀ i, F i y = K i y) →
        ∃ x, Barriers.eval (Barriers.signed σ K) w x ≠ x := by
  classical
  obtain ⟨x,hx,hne⟩ := Barriers.dense_move h dense_dyad
  have pr : ∀ i ∈ w, ∀ y ∈ (Charts.dyad : Set ℝ),
      F i y ∈ (Charts.dyad : Set ℝ) ∧ (F i)⁻¹ y ∈ (Charts.dyad : Set ℝ) := by
    intro i _ y hy
    refine ⟨(d i y).mpr hy,?_⟩
    apply (d i _).mp
    change F i ((F i).symm y) ∈ Charts.dyad
    rwa [(F i).apply_symm_apply]
  obtain ⟨_,K,good,eq⟩ := Barriers.finite_tests σ hx pr
  refine ⟨K.image Prod.snd,?_,?_⟩
  · intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    exact (good k hk).2.1
  intro G hg
  have e := eq G (fun k hk => hg k.2 (Finset.mem_image_of_mem _ hk) k.1)
  exact ⟨x, fun hm => hne (e.trans hm)⟩

theorem signed_value (G : Grid) (q : Values) (g : K2179.Word A.d) :
    Barriers.eval (A.signed G q) g = K2179.eval (A.tuple G q) g :=
  Barriers.eval_free _ _

theorem tests (G : Grid) (q : Values) (g : K2179.Word A.d)
    (h : K2179.eval (A.tuple G q) g ≠ 1) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, y ∈ Charts.dyad) ∧
      ∀ r : Values, (∀ y ∈ Y, G.extra r y = G.extra q y) →
        ∃ x, Barriers.eval (A.signed G r) g x ≠ x := by
  have h' := (A.signed_value G q g).trans_ne h
  obtain ⟨Y,hy,hY⟩ := tests_aux g (fun i => !i.2) (fun i => A.tuple G q i.1)
    h' (fun i => A.dyadic G q i.1)
  exact ⟨Y,hy,fun r hr => hY (fun i => A.tuple G r i.1)
    (fun y h i => A.agrees G q r i.1 y (hr y h))⟩

end Alphabet
#print axioms dense_dyad
#print axioms repeat_tests
#print axioms Alphabet.tests
end
end K2179.Stages
