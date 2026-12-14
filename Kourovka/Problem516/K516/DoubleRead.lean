import K516.DoubleWords

/-! Reading blocks in the semidirect product yields a reduced free word with two
letters per block. The two arguments are the transverse coordinates at its endpoints. -/
noncomputable section
namespace K516.Double

variable {P : Progressions}

def pos (x y : ℤ) : D := Multiplicative.ofAdd (x,y)

theorem Tile.forward (P : Progressions) (i : I P) (k : ℤ) :
    (⟨i,false,true,k⟩ : Tile P).move =
      pos (code (source P i false k)) (-code (source P i true k)) := by
  apply Multiplicative.toAdd.injective
  cases i <;> ext <;>
    simp [move, pitch, gate, pos, source, code, ProgRule.src, ProgRule.dst] <;> ring

theorem Tile.backward (P : Progressions) (i : I P) (k : ℤ) :
    (⟨i,true,false,k⟩ : Tile P).move =
      pos (-code (source P i false (-k))) (code (source P i true (-k))) := by
  apply Multiplicative.toAdd.injective
  cases i <;> ext <;>
    simp [move, pitch, gate, pos, source, code, ProgRule.src, ProgRule.dst] <;> ring

theorem pitch_ne (P : Progressions) (i : I P) (t : Bool) : delta P (pitch P i) (i,t) ≠ 0 := by
  cases i with
  | none => cases t <;> norm_num [delta, pitch, source, code]
  | some i =>
    have hp := (P.rule i).p_pos
    have hq := (P.rule i).q_pos
    cases t <;> simp [delta, pitch, source, code, ProgRule.src, ProgRule.dst] <;> omega

theorem delta_mul (P : Progressions) (d e : D) (t : Tag P) :
    delta P (d * e) t = delta P d t + delta P e t := by
  unfold delta; split <;> rfl

theorem Tile.ne_ends {a : Tile P} (ha : a.proper) (d : D) :
    (a.start, delta P d a.start) ≠ (a.finish, delta P (d * a.move) a.finish) := by
  obtain ⟨i,s,t,k⟩ := a
  intro h
  have st : s = t := (Prod.mk.inj (Prod.mk.inj h).1).2
  subst t
  have hk : k ≠ 0 := ha rfl
  have he : delta P d (i,s) = delta P (d * (pitch P i)^k) (i,s) := by
    have hmove : (⟨i,s,s,k⟩ : Tile P).move = (pitch P i)^k := by
      change (gate P i s)⁻¹ * (pitch P i)^k * gate P i s = _
      rw [mul_comm _ (gate P i s), ← mul_assoc, mul_inv_cancel, one_mul]
    have eq := (Prod.mk.inj h).2
    rw [hmove] at eq
    exact eq
  have hz : delta P ((pitch P i)^k) (i,s) = 0 :=
    (add_eq_left.mp (by rw [← delta_mul]; exact he.symm))
  have ep : delta P ((pitch P i)^k) (i,s) = k * delta P (pitch P i) (i,s) := by
    unfold delta
    cases s <;> simp [zsmul_eq_mul]
  rw [ep] at hz
  exact (mul_ne_zero hk (pitch_ne P i s)) hz

def trace (d : D) : List (Tile P) → List ((Tag P × ℤ) × Bool)
  | [] => []
  | a::l => ((a.start, delta P d a.start), true) ::
      ((a.finish, delta P (d*a.move) a.finish), false) :: trace (d*a.move) l

def stop (d : D) : List (Tile P) → D
  | [] => d
  | a::l => stop (d*a.move) l

theorem trace_reduced {prev : Option (Tag P)} {l : List (Tile P)} (h : normal prev l) (d : D) :
    FreeGroup.IsReduced (trace d l) := by
  induction l generalizing d prev with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a l ih =>
    have hr := ih h.2.2 (d*a.move)
    rw [trace, FreeGroup.isReduced_cons_cons]
    refine ⟨fun he => (a.ne_ends h.2.1 d he).elim, ?_⟩
    cases l with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b l =>
      rw [trace, FreeGroup.isReduced_cons_cons]
      refine ⟨?_, hr⟩
      intro he
      exact (h.2.2.1 (congrArg some (Prod.mk.inj he).1)).elim

open SemidirectProduct in
theorem emit (P : Progressions) (d : D) (z : K P) :
    (inr d : J P) * inl z = inl (act P d z) * inr d := by
  rw [inl_aut, map_inv, mul_assoc, inv_mul_cancel, mul_one]

open SemidirectProduct in
theorem read_word (l : List (Tile P)) (d : D) :
    (inr d : J P) * embed P (word l) = inl (FreeGroup.mk (trace d l)) * inr (stop d l) := by
  induction l generalizing d with
  | nil =>
    change (inr d : J P) * embed P 1 = inl 1 * inr d
    simp
  | cons a l ih =>
    let x : K P := FreeGroup.of (a.start, (0 : ℤ))
    let y : K P := FreeGroup.of (a.finish, (0 : ℤ))
    have key : FreeGroup.mk (trace d (a::l)) =
        act P d x * act P (d*a.move) y⁻¹ * FreeGroup.mk (trace (d*a.move) l) := by
      simp only [x, y, map_inv, act_of, zero_add]
      rfl
    rw [word, map_mul, Tile.embed_word, key, map_mul, map_mul, stop]
    change inr d * (inl x * inr a.move * (inl y)⁻¹ * embed P (word l)) = _
    rw [← map_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, emit P d,
        mul_assoc (inl _) (inr d), ← map_mul, mul_assoc (inl _) (inr _), emit,
        ← mul_assoc, mul_assoc _ (inr _), ih]
    simp only [mul_assoc]

theorem read_one (l : List (Tile P)) :
    embed P (word l) = ⟨FreeGroup.mk (trace 1 l), stop 1 l⟩ := by
  simpa using read_word l 1

theorem reduced_read {prev : Option (Tag P)} {l : List (Tile P)} (hn : normal prev l) :
    (embed P (word l)).left.toWord = trace 1 l := by
  rw [read_one]
  exact FreeGroup.toWord_mk.trans (trace_reduced hn 1).reduce_eq

theorem embed_injective (P : Progressions) : Function.Injective (embed P) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  obtain ⟨l, hn, rfl⟩ := normalize z
  have h := reduced_read hn
  rw [hz, SemidirectProduct.one_left, FreeGroup.toWord_one] at h
  cases l with
  | nil => rfl
  | cons a l => simp [trace] at h

end K516.Double
