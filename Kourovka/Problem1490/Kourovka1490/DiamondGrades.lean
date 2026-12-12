import Kourovka1490.Diamond

/-!
# Width hypotheses and the adapted pair

No extension of scalars is required. If an early nonzero bracket b = [E_i,Y]
appears in a line, then [b,Y] = 0, so [b,X] has to be nonzero by generation.
-/

namespace Kourovka1490.Diamond

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {W : ℕ → Submodule F L} {U : Submodule F L} {X Y u : L} {n : ℕ}

structure Grades (W : ℕ → Submodule F L) : Prop where
  step : ∀ i, 0 < i → ∀ u ∈ W i, ∀ z ∈ W 1, ⁅u,z⁆ ∈ W (i+1)
  gen : ∀ i, 0 < i → ∀ S : Submodule F L,
    (∀ u ∈ W i, ∀ z ∈ W 1, ⁅u,z⁆ ∈ S) → W (i+1) ≤ S

structure Pair (U : Submodule F L) (X Y : L) : Prop where
  fst : X ∈ U
  snd : Y ∈ U
  repr : ∀ z ∈ U, ∃ a b : F, a • X + b • Y = z

def Detects (W : ℕ → Submodule F L) (j : ℕ) : Prop :=
  ∀ u ∈ W j, (∀ z ∈ W 1, ⁅u,z⁆ = 0) → u = 0

lemma Pair.swap (h : Pair U X Y) : Pair U Y X := by
  refine ⟨h.snd,h.fst,?_⟩
  intro z hz
  obtain ⟨a,b,e⟩ := h.repr z hz
  exact ⟨b,a,by rw [add_comm,e]⟩

lemma Pair.shear (h : Pair U X Y) (s : F) : Pair U (X+s • Y) Y := by
  refine ⟨U.add_mem h.fst (U.smul_mem s h.snd), h.snd, ?_⟩
  intro z hz
  obtain ⟨a,b,rfl⟩ := h.repr z hz
  exact ⟨a,b-a*s,by module⟩

lemma Pair.kill (h : Pair U X Y) (hx : ⁅u,X⁆ = 0) (hy : ⁅u,Y⁆ = 0) :
    ∀ z ∈ U, ⁅u,z⁆ = 0 := by
  intro z hz
  obtain ⟨a,b,rfl⟩ := h.repr z hz
  rw [lie_add, lie_smul, lie_smul, hx, hy, smul_zero, smul_zero, add_zero]

lemma Grades.mem_E (g : Grades W) (q : Pair (W 1) X Y) (i : ℕ) :
    E X Y i ∈ W (i+1) := by
  induction i with
  | zero => exact q.snd
  | succ i ih => exact g.step (i+1) (by omega) _ ih X q.fst

lemma Grades.exists_br (g : Grades W) (i : ℕ) (hi : 0 < i)
    (hd : 0 < Module.finrank F (W (i+1))) :
    ∃ u ∈ W i, ∃ z ∈ W 1, ⁅u,z⁆ ≠ 0 := by
  by_contra! he
  have hz : W (i+1) = ⊥ := bot_unique (g.gen i hi ⊥ (by
    intro u hu z hz
    rw [he u hu z hz]
    exact Submodule.zero_mem _))
  rw [hz, finrank_bot] at hd
  omega

lemma line {u v : L} (d : Module.finrank F U = 1) (hu : u ∈ U)
    (hne : u ≠ 0) (hv : v ∈ U) : ∃ c : F, c • u = v := by
  rw [eq_span_singleton_of_mem_of_finrank_eq_one d hu hne] at hv
  exact Submodule.mem_span_singleton.mp hv

lemma Grades.advance (g : Grades W) (q : Pair (W 1) X Y) {i : ℕ} (hi : 0 < i)
    (d : Module.finrank F (W i) = 1) (hd : 0 < Module.finrank F (W (i+1)))
    (hu : u ∈ W i) (hne : u ≠ 0) (hy : ⁅u,Y⁆ = 0) : ⁅u,X⁆ ≠ 0 := by
  intro hx
  obtain ⟨v,hv,z,hz,h⟩ := g.exists_br i hi hd
  obtain ⟨c,rfl⟩ := line d hu hne hv
  apply h
  rw [smul_lie, q.kill hx hy z hz, smul_zero]

lemma Grades.next_pair (g : Grades W) (q : Pair (W 1) X Y) {i : ℕ} (hi : 0 < i)
    (d : Module.finrank F (W i) = 1) (hu : u ∈ W i) (hne : u ≠ 0) :
    Pair (W (i+1)) ⁅u,X⁆ ⁅u,Y⁆ := by
  refine ⟨g.step i hi _ hu X q.fst, g.step i hi _ hu Y q.snd, ?_⟩
  intro z hz
  apply Submodule.mem_span_pair.mp
  refine g.gen i hi _ ?_ hz
  intro v hv w hw
  obtain ⟨c,rfl⟩ := line d hu hne hv
  obtain ⟨a,b,rfl⟩ := q.repr w hw
  rw [smul_lie, lie_add, lie_smul, lie_smul, smul_add, smul_smul, smul_smul]
  exact Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩

variable [Module.Finite F L]

lemma pair_of_ne (d : Module.finrank F U ≤ 2) (hx : X ∈ U) (hy : Y ∈ U)
    (he : ⁅Y,X⁆ ≠ 0) : Pair U X Y := by
  let S := Submodule.span F ({X,Y} : Set L)
  have hle : S ≤ U := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact hy
  have hX : X ∈ S := Submodule.subset_span (by simp)
  have hY : Y ∈ S := Submodule.subset_span (by simp)
  have hX0 : X ≠ 0 := by intro e; exact he (by rw [e,lie_zero])
  have hge : U ≤ S := by
    by_contra hl
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hl)
    have h1 := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem X S).mpr hX)
    rw [finrank_span_singleton hX0] at h1
    obtain ⟨a,ha⟩ := line (show Module.finrank F S = 1 by omega) hX hX0 hY
    exact he (by rw [← ha, smul_lie, lie_self, smul_zero])
  exact ⟨hx,hy,fun z hz => Submodule.mem_span_pair.mp (hge hz)⟩

lemma Pair.second_ne (q : Pair U X Y) (d : 2 ≤ Module.finrank F U) : Y ≠ 0 := by
  intro hy
  have hle : U ≤ Submodule.span F {X} := by
    intro v hv
    obtain ⟨a,b,rfl⟩ := q.repr v hv
    rw [hy, smul_zero, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩
  have h := Submodule.finrank_mono hle
  by_cases hx : X = 0
  · rw [hx, Submodule.span_zero_singleton, finrank_bot] at h
    omega
  · rw [finrank_span_singleton hx] at h
    omega

/-- The index n is two less than the degree of the double. -/
structure Pattern (W : ℕ → Submodule F L) (n : ℕ) : Prop where
  grades : Grades W
  large : 5 ≤ n
  first : Module.finrank F (W 1) ≤ 2
  lines : ∀ i, 2 ≤ i → i ≤ n+1 → Module.finrank F (W i) = 1
  wide : 2 ≤ Module.finrank F (W (n+2))

omit [Module.Finite F L] in
lemma Pattern.pos (p : Pattern W n) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ n+2) :
    0 < Module.finrank F (W i) := by
  rcases eq_or_lt_of_le hi' with rfl | h
  · exact lt_of_lt_of_le (by decide : 0 < 2) p.wide
  · rw [p.lines i hi (by omega)]
    decide

lemma Pattern.start (p : Pattern W n) :
    ∃ X Y : L, Pair (W 1) X Y ∧ E X Y 1 ≠ 0 ∧ Quiet X Y 2 := by
  have hn := p.large
  have d2 := p.lines 2 le_rfl (by omega)
  have d3 := p.lines 3 (by omega) (by omega)
  obtain ⟨Y,hY,X,hX,hne⟩ := p.grades.exists_br 1 (by omega) (p.pos 2 le_rfl (by omega))
  have q := pair_of_ne p.first hX hY hne
  have h : ∃ x y : L, Pair (W 1) x y ∧ ⁅y,x⁆ ≠ 0 ∧ ⁅⁅y,x⁆,x⁆ ≠ 0 := by
    by_cases hx : ⁅⁅Y,X⁆,X⁆ = 0
    · have hy := p.grades.advance q.swap (by omega : 0 < 2) d2 (p.pos 3 (by omega) (by omega))
        (p.grades.step 1 (by omega) Y hY X hX) hne hx
      exact ⟨Y,X,q.swap,by rw [← lie_skew X Y]; exact neg_ne_zero.mpr hne,
        by rw [← lie_skew X Y,neg_lie]; exact neg_ne_zero.mpr hy⟩
    · exact ⟨X,Y,q,hne,hx⟩
  obtain ⟨x,y,q',he,hx⟩ := h
  have hw := p.grades.step 1 (by omega) y q'.snd x q'.fst
  obtain ⟨c,hc⟩ := line d3 (p.grades.step 2 (by omega) _ hw x q'.fst) hx
    (p.grades.step 2 (by omega) _ hw y q'.snd)
  have e : E x (y+(-c) • x) 1 = ⁅y,x⁆ := by
    change ⁅y+(-c) • x,x⁆ = _
    rw [add_lie,smul_lie,lie_self,smul_zero,add_zero]
  refine ⟨x,y+(-c) • x,(q'.swap.shear (-c)).swap,by rw [e]; exact he,?_⟩
  intro k hk
  interval_cases k
  · exact lie_self _
  · rw [e,lie_add,lie_smul,neg_smul,hc,add_neg_cancel]

structure Adapted (W : ℕ → Submodule F L) (n : ℕ) (X Y : L) : Prop where
  pattern : Pattern W n
  pair : Pair (W 1) X Y
  quiet : Quiet X Y n
  ne : ∀ k, 1 ≤ k → k ≤ n → E X Y k ≠ 0

variable {p : ℕ} [CharP F p]

lemma slope_ne (F : Type*) [Field F] {p n : ℕ} [CharP F p] (hn : 1 < n)
    (hp : n+2 < 2*p) : (((n+1)/2:ℕ):F) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt (show 0 < (n+1)/2 by omega)
    (show (n+1)/2 < p by omega) ((CharP.cast_eq_zero_iff F p _).mp h)

omit [Module.Finite F L] in
lemma Pattern.adapt (P : Pattern W n) (hp : n+2 < 2*p) (q : Pair (W 1) X Y)
    (he : E X Y 1 ≠ 0) (h2 : Quiet X Y 2) : Adapted W n X Y := by
  have h : Quiet X Y n := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk2 : k < 2
      · exact h2 k hk2
      have hq : Quiet X Y k := fun a ha => ih a ha (by omega)
      by_contra hb
      have hd := P.lines (k+2) (by omega) (by omega)
      have hmem := P.grades.step (k+1) (by omega) _ (P.grades.mem_E q k) Y q.snd
      have hy := bY hq (by omega)
      have hx := P.grades.advance q (by omega : 0 < k+2) hd
        (P.pos (k+3) (by omega) (by omega)) hmem hb hy
      obtain ⟨c,hc⟩ := line hd hmem hb (P.grades.mem_E q (k+1))
      have hm := (middle F hq hb).2
      rw [← hc, smul_lie, hy, smul_zero] at hm
      exact slope_ne F (p := p) (n := k) (by omega) (by omega)
        ((smul_eq_zero.mp hm.symm).resolve_right hx)
  refine ⟨P,q,h,?_⟩
  intro k hk hk'
  induction k, hk using Nat.le_induction with
  | base => exact he
  | succ k hk ih =>
    exact P.grades.advance q (by omega : 0 < k+1) (P.lines (k+1) (by omega) (by omega))
      (P.pos (k+2) (by omega) (by omega)) (P.grades.mem_E q k) (ih (by omega))
      (h k (by omega))

lemma Pattern.exists_adapted (P : Pattern W n) (hp : n+2 < 2*p) :
    ∃ X Y : L, Adapted W n X Y := by
  obtain ⟨X,Y,q,he,h2⟩ := P.start
  exact ⟨X,Y,P.adapt hp q he h2⟩

omit [Module.Finite F L] in
lemma Adapted.out (a : Adapted W n X Y) :
    Pair (W (n+2)) (E X Y (n+1)) ⁅E X Y n,Y⁆ := by
  have hn := a.pattern.large
  exact a.pattern.grades.next_pair a.pair (by omega : 0 < n+1)
    (a.pattern.lines _ (by omega) le_rfl) (a.pattern.grades.mem_E a.pair n)
    (a.ne n (by omega) le_rfl)

lemma Adapted.b_ne (a : Adapted W n X Y) : ⁅E X Y n,Y⁆ ≠ 0 :=
  a.out.second_ne a.pattern.wide

lemma Adapted.f_ne (a : Adapted W n X Y) (hd : Detects W (n+2)) :
    ⁅⁅E X Y n,Y⁆,X⁆ ≠ 0 := by
  have hn := a.pattern.large
  intro he
  exact a.b_ne (hd _ a.out.snd (a.pair.kill he (bY a.quiet (by omega))))

lemma Adapted.detects (a : Adapted W n X Y) (hp : n+2 < 2*p)
    (hf : ⁅⁅E X Y n,Y⁆,X⁆ ≠ 0) : Detects W (n+2) := by
  have hn := a.pattern.large
  intro u hu h
  obtain ⟨c,d,rfl⟩ := a.out.repr u hu
  have e := h Y a.pair.snd
  rw [add_lie, smul_lie, smul_lie, bY a.quiet (by omega), smul_zero, add_zero,
    (middle F a.quiet a.b_ne).2] at e
  have hc := (smul_eq_zero.mp e).resolve_right
    (smul_ne_zero (slope_ne F (by omega : 1 < n) hp) hf)
  have e' := h X a.pair.fst
  rw [hc, zero_smul, zero_add, smul_lie] at e'
  rw [hc, (smul_eq_zero.mp e').resolve_right hf, zero_smul, zero_smul, add_zero]

lemma Adapted.radical (a : Adapted W n X Y) (hp : n+2 < 2*p)
    (hd : ¬ Detects W (n+2)) {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (he : i+k = n+1)
    {u v : L} (hu : u ∈ W (i+1)) (hv : v ∈ W (k+1)) : ⁅u,v⁆ = 0 := by
  have hf := not_ne_iff.mp (mt (a.detects hp) hd)
  have h := D_second F a.quiet (show k+i = n+1 by omega)
  rw [D, (middle F a.quiet a.b_ne).2, hf, smul_zero, smul_zero, sub_zero] at h
  have hz := (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨c,rfl⟩ := line (a.pattern.lines (i+1) (by omega) (by omega))
    (a.pattern.grades.mem_E a.pair i) (a.ne i hi (by omega)) hu
  obtain ⟨d,rfl⟩ := line (a.pattern.lines (k+1) (by omega) (by omega))
    (a.pattern.grades.mem_E a.pair k) (a.ne k hk (by omega)) hv
  rw [smul_lie,lie_smul,hz,smul_zero,smul_zero]

end Kourovka1490.Diamond
