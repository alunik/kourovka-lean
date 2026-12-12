import Kourovka1490.Terminal

/-! # Backward induction from the terminal double -/

namespace Kourovka1490.Terminal

open Diamond

variable {L F : Type*} [LieRing L] [Field F] [LieAlgebra F L]
  {X Y v : L} {i n p r : ℕ} {W : ℕ → Submodule F L}

def Kill (W : ℕ → Submodule F L) (Y : L) (i : ℕ) : Prop := ∀ v ∈ W i, ⁅v,Y⁆ = 0

structure Run (W : ℕ → Submodule F L) (X Y : L) (p r : ℕ) : Prop where
  start : Adapted W (p-2) X Y
  hp : 7 ≤ p
  hr : p+4 ≤ r
  det : Detects W p
  lines : ∀ i, p < i → i < r → Module.finrank F (W i) = 1
  final : 2 ≤ Module.finrank F (W r)

lemma Run.g (R : Run W X Y p r) : Grades W := R.start.pattern.grades

lemma Run.q (R : Run W X Y p r) : Pair (W 1) X Y := R.start.pair

lemma e_mem (g : Grades W) (hx : X ∈ W 1) (hi : 0 < i) (hv : v ∈ W i) (n : ℕ) :
    E X v n ∈ W (i+n) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact g.step (i+n) (by omega) _ ih X hx

lemma gen_line {U : Submodule F L} (hd : Module.finrank F U = 1) :
    ∃ v ∈ U, v ≠ 0 := by
  obtain ⟨v,hv,h⟩ := Kourovka1489.Jacobi.exists_generator hd
  exact ⟨v,by rw [h]; exact Submodule.mem_span_singleton_self _,hv⟩

lemma kill_of_ne (hd : Module.finrank F (W i) = 1)
    (hv : v ∈ W i) (hne : v ≠ 0) (hy : ⁅v,Y⁆ = 0) : Kill W Y i := by
  intro u hu
  obtain ⟨c,rfl⟩ := line hd hv hne hu
  rw [smul_lie,hy,smul_zero]

lemma Run.walk (R : Run W X Y p r) (hi : p < i) (hr : i+n < r)
    (hk : ∀ j, i ≤ j → j < i+n → Kill W Y j)
    (hv : v ∈ W i) (hne : v ≠ 0) : E X v n ≠ 0 := by
  induction n with
  | zero => exact hne
  | succ n ih =>
    have hm := e_mem R.g R.q.fst (by omega : 0 < i) hv n
    exact R.g.advance R.q (by omega : 0 < i+n)
      (R.lines _ (by omega) (by omega))
      (by rw [R.lines _ (by omega) (by omega)]; decide)
      hm (ih (by omega) (fun j hj hj' => hk _ hj (by omega)))
      (hk _ (by omega) (by omega) _ hm)

lemma Run.walk_eq (R : Run W X Y p r) (hi : p < i)
    (hk : ∀ j, i ≤ j → j < i+n → Kill W Y j)
    (hv : v ∈ W i) (t : F) :
    E (X+t • Y) v n = E X v n := by
  apply e_move
  intro k hk'
  exact hk (i+k) (by omega) (by omega) _ (e_mem R.g R.q.fst (by omega) hv k)

lemma Run.terminal (R : Run W X Y p r) (hv : v ∈ W (r-1)) (hne : v ≠ 0) :
    Pair (W r) ⁅v,X⁆ ⁅v,Y⁆ := by
  have hr := R.hr
  have h := R.g.next_pair R.q (by omega : 0 < r-1)
    (R.lines (r-1) (by omega) (by omega)) hv hne
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h

variable [Module.Finite F L] [CharP F p]

lemma Run.extend (R : Run W X Y p r) (hi : p+2 ≤ i) (he : i+n+2 = r) (hn : n+1 < p-2)
    (hk : ∀ j, i < j → j+1 < r → Kill W Y j) :
    Kill W Y i ∧ (n % 2 = 0 → Kill W Y (i-1)) := by
  have hp := R.hp
  have du := R.lines (i-1) (by omega) (by omega)
  have dw := R.lines i (by omega) (by omega)
  have dz := R.lines (i+1) (by omega) (by omega)
  obtain ⟨u,hu,hu0⟩ := gen_line du
  obtain ⟨w,hw,hw0⟩ := gen_line dw
  obtain ⟨z,hz,hz0⟩ := gen_line dz
  have uh (x : L) (hx : x ∈ W 1) : ⁅u,x⁆ ∈ W i := by
    have h := R.g.step (i-1) (by omega) _ hu _ hx
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
  obtain ⟨d,hd⟩ := line dw hw hw0 (uh X R.q.fst)
  obtain ⟨c,hc⟩ := line dw hw hw0 (uh Y R.q.snd)
  obtain ⟨b,hb⟩ := line dz hz hz0 (R.g.step i (by omega) w hw X R.q.fst)
  obtain ⟨a,ha⟩ := line dz hz hz0 (R.g.step i (by omega) w hw Y R.q.snd)
  have hl : E X z n ∈ W (r-1) := by
    rw [show r-1 = i+1+n by omega]
    exact e_mem R.g R.q.fst (by omega) hz n
  have hl0 := R.walk (by omega : p < i+1) (by omega : i+1+n < r)
    (fun j hj hj' => hk j (by omega) (by omega)) hz hz0
  have hs := two_slots (R.terminal hl hl0) R.final hb.symm ha.symm hd.symm hc.symm
    (R.start.quiet _ hn)
    (fun k hk1 hk2 => hk (i+k) (by omega) (by omega) _ (e_mem R.g R.q.fst (by omega) hw k))
    (fun k hk1 hk2 => hk (i-1+k) (by omega) (by omega) _ (e_mem R.g R.q.fst (by omega) hu k))
  have h2 : (2:F) ≠ 0 := by
    have h : ((2:ℕ):F) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt
      (by omega) (show 2 < p by omega) ((CharP.cast_eq_zero_iff F p 2).mp e)
    simpa only [Nat.cast_ofNat] using h
  have hm : ((n+1:ℕ):F) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt
    (by omega) (show n+1 < p by omega) ((CharP.cast_eq_zero_iff F p _).mp e)
  have hb0 (e : a = 0) : b ≠ 0 := by
    intro eb
    apply R.g.advance R.q (by omega : 0 < i) dw (by omega) hw hw0
      (by rw [← ha,e,zero_smul])
    rw [← hb,eb,zero_smul]
  have hd0 (e : c = 0) : d ≠ 0 := by
    intro ed
    apply R.g.advance R.q (by omega : 0 < i-1) du
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ i),dw]; decide) hu hu0
      (by rw [← hc,e,zero_smul])
    rw [← hd,ed,zero_smul]
  obtain ⟨a0,c0⟩ := scalar_step h2 hm hb0 hd0 hs
  exact ⟨kill_of_ne dw hw hw0 (by rw [← ha,a0,zero_smul]),
    fun ev => kill_of_ne du hu hu0 (by rw [← hc,c0 ev,zero_smul])⟩

lemma Run.extend_all (R : Run W X Y p r) (n : ℕ) :
    ∀ i, p+2 ≤ i → i+n+2 = r → n+1 < p-2 →
    Kill W Y i ∧ (n % 2 = 0 → Kill W Y (i-1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi he hn
    apply R.extend hi he hn
    intro j hj hj'
    exact (ih (r-j-2) (by omega) j (by omega) (by omega) (by omega)).1

/-- All but at most two transitions in the final length-p section kill Y. -/
theorem Run.common (R : Run W X Y p r) (hi : p+2 ≤ i) (hi' : r-p+2 ≤ i)
    (hr : i+1 < r) : Kill W Y i :=
  (R.extend_all (r-i-2) i hi (by omega) (by omega)).1

/-- When the exceptional first step goes into the double, no exceptions
remain in the terminal string. -/
theorem Run.special (R : Run W X Y p r) (hs : r+1 = 2*p)
    (hi : p < i) (hr : i+1 < r) : Kill W Y i := by
  have hp := R.hp
  by_cases h : i = p+1
  · have hodd := (middle F R.start.quiet R.start.b_ne).1
    have hk := (R.extend_all (p-5) (p+2) le_rfl (by omega) (by omega)).2 (by omega)
    rwa [show p+2-1 = i by omega] at hk
  · exact R.common (by omega) (by omega) hr

end Kourovka1490.Terminal
