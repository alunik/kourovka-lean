import K2085.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose

/-!
# A local obstruction to primitivity of a lift

A primitive element would be a free generator in some basis for H.
The first-letter coloring in that basis pulls back to the retained
turns of the original tree. Exactly one retained turn changes color,
which is impossible by the two local hypotheses.
-/

set_option autoImplicit false
noncomputable section

/-!
We work on the Cayley tree.  A turn receives two colors, one on each of
its incident edge germs. They agree across each edge, and across each
turn except for one turn at the identity. At sufficient depth the
colors on any one direction coincide. Propagating this inward forces
a bridge in the turn graph at the identity.
-/

namespace K2085.Tree

variable {α : Type} {w : Word α}

def go (g : FreeGroup α) (d : Letter α) := g * FreeGroup.mk [d]

@[simp] theorem go_back (g : FreeGroup α) (d : Letter α) :
    go (go g d) (bar d) = g := by
  have h : FreeGroup.mk [bar d] = (FreeGroup.mk [d])⁻¹ := by
    simp [FreeGroup.inv_mk, FreeGroup.invRev, bar]
  simp only [go, h, mul_inv_cancel_right]

@[simp] theorem lhs_nxt (w : Word α) (i : Phase w) :
    lhs w (nxt w i) = bar (rhs w i) := by simp [lhs, rhs]

@[simp] theorem rhs_prev (w : Word α) (i : Phase w) :
    rhs w ((nxt w).symm i) = bar (lhs w i) := by
  simp [lhs, rhs]

theorem deeper [DecidableEq α] (g : FreeGroup α) (d : Letter α)
    (hd : g.toWord.getLast? ≠ some (bar d)) :
    FreeGroup.norm (go g d) = FreeGroup.norm g + 1 := by
  rcases d with ⟨a,b⟩
  change g.toWord.getLast? ≠ some (a,!b) at hd
  unfold FreeGroup.norm go
  rw [FreeGroup.toWord_mul_mk_eq, ite_eq_right hd]
  simp

theorem parent [DecidableEq α] (g : FreeGroup α) (hg : g ≠ 1) :
    ∃ d : Letter α, ∀ e, e ≠ d → FreeGroup.norm (go g e) = FreeGroup.norm g + 1 := by
  have hne : g.toWord ≠ [] := fun h => hg (FreeGroup.toWord_eq_nil_iff.mp h)
  refine ⟨bar (g.toWord.getLast hne), fun e he => deeper _ _ ?_⟩
  rw [List.getLast?_eq_some_getLast hne]
  intro h
  have h' := Option.some.inj h
  exact he (by rw [h', bar_bar])

def incoming (w : Word α) (C : FreeGroup α → Phase w → Bool)
    (g : FreeGroup α) (i : Phase w) : Bool :=
  C (go g (lhs w i)) ((nxt w).symm i)

def Coherent (w : Word α) (K : FreeGroup α → Phase w → Prop)
    (C : FreeGroup α → Phase w → Bool) (g : FreeGroup α) (d : Letter α) : Prop :=
  ∃ b : Bool, ∀ i, K g i →
    (lhs w i = d → incoming w C g i = b) ∧ (rhs w i = d → C g i = b)

variable {K : FreeGroup α → Phase w → Prop} {C : FreeGroup α → Phase w → Bool}

theorem prev_kept (hs : ∀ g i, K g i ↔ K (go g (rhs w i)) (nxt w i))
    (g : FreeGroup α) (i : Phase w) (hi : K g i) :
    K (go g (lhs w i)) ((nxt w).symm i) := by
  rw [hs]
  simpa only [rhs_prev, go_back, Equiv.apply_symm_apply] using hi

theorem back_edge (hs : ∀ g i, K g i ↔ K (go g (rhs w i)) (nxt w i))
    (g : FreeGroup α) (d : Letter α) (h : Coherent w K C (go g d) (bar d)) :
    Coherent w K C g d := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun i hi => ⟨?_,?_⟩⟩
  · intro hd
    subst d
    exact (hb _ (prev_kept hs g i hi)).2 (rhs_prev w i)
  · intro hd
    subst d
    have h1 := (hb _ ((hs g i).mp hi)).1 (lhs_nxt w i)
    simpa only [incoming, lhs_nxt, go_back, Equiv.symm_apply_apply] using h1

theorem pull_in (g : FreeGroup α) (d : Letter α)
    (hdiff : ∀ i, lhs w i ≠ rhs w i)
    (hc : NoCut w (K g))
    (ht : ∀ i, K g i → incoming w C g i = C g i)
    (he : ∀ e, e ≠ d → Coherent w K C g e) :
    Coherent w K C g d := by
  classical
  have hchoice : ∀ e, ∃ b : Bool, e ≠ d → ∀ i, K g i →
      (lhs w i = e → incoming w C g i = b) ∧ (rhs w i = e → C g i = b) := by
    intro e
    by_cases h : e = d
    · exact ⟨false,fun hne => (hne h).elim⟩
    obtain ⟨b,hb⟩ := he _ h
    exact ⟨b,fun _ => hb⟩
  choose c h using hchoice
  obtain ⟨b,hb⟩ := hc d c (by
    intro i hi hl hr
    exact ((h _ hl i hi).1 rfl).symm.trans ((ht i hi).trans ((h _ hr i hi).2 rfl)))
  refine ⟨b, fun i hi => ⟨?_,?_⟩⟩
  · intro hl
    have hr : rhs w i ≠ d := by
      intro hrd
      have hd : lhs w i = rhs w i := hl.trans hrd.symm
      exact hdiff i hd
    exact (ht i hi).trans (((h _ hr i hi).2 rfl).trans ((hb i hi).1 hl))
  · intro hr
    have hl : lhs w i ≠ d := fun hld => hdiff i (hld.trans hr.symm)
    exact (ht i hi).symm.trans (((h _ hl i hi).1 rfl).trans ((hb i hi).2 hr))

theorem impossible [DecidableEq α]
    (hdiff : ∀ i, lhs w i ≠ rhs w i)
    (hg : ∀ g, Good w (K g))
    (hs : ∀ g i, K g i ↔ K (go g (rhs w i)) (nxt w i))
    (ht : ∀ g, g ≠ 1 → ∀ i, K g i → incoming w C g i = C g i)
    (hroot : ∃ i, K 1 i ∧ incoming w C 1 i ≠ C 1 i ∧
      ∀ j, K 1 j → j ≠ i → incoming w C 1 j = C 1 j)
    (hfar : ∃ N : ℕ, ∀ g, N ≤ FreeGroup.norm g → ∀ d, Coherent w K C g d) :
    False := by
  classical
  obtain ⟨N,hN⟩ := hfar
  have ind : ∀ k : ℕ, ∀ g : FreeGroup α, g ≠ 1 → N ≤ FreeGroup.norm g + k →
      ∀ d, Coherent w K C g d := by
    intro k
    induction k with
    | zero =>
      intro g _ h
      exact hN g (by simpa using h)
    | succ k ih =>
      intro g hne h
      obtain ⟨d,hd⟩ := parent g hne
      have he : ∀ e, e ≠ d → Coherent w K C g e := by
        intro e hed
        have hdepth := hd e hed
        apply back_edge hs
        exact ih (go g e) (by rw [ne_eq, ← FreeGroup.norm_eq_zero, hdepth]; omega)
          (by omega) (bar e)
      intro e
      by_cases hed : e = d
      · subst e
        exact pull_in g d hdiff (hg g).2 (ht g hne) he
      exact he e hed
  have h1 : ∀ d, Coherent w K C 1 d := by
    intro d
    apply back_edge hs
    have hdepth := deeper (1 : FreeGroup α) d (by simp)
    exact ind N (go 1 d) (by rw [ne_eq, ← FreeGroup.norm_eq_zero, hdepth]; omega)
      (by omega) (bar d)
  unfold Coherent at h1
  choose c hc using h1
  have col : ∀ i, K 1 i → (c (lhs w i) = c (rhs w i) ↔ incoming w C 1 i = C 1 i) := by
    intro i hi
    rw [(hc _ i hi).1 rfl, (hc _ i hi).2 rfl]
  obtain ⟨i,hi,hi0,hi1⟩ := hroot
  obtain ⟨j,hj,hji,hne⟩ := (hg 1).1 c i hi (fun h => hi0 ((col i hi).mp h))
  exact hne ((col j hj).mpr (hi1 j hj hji))

end K2085.Tree

/-!
The cut at the negative generator edge in a free basis, pulled back
to a subgroup. Right translations change its characteristic function
only within a bounded distance of the ambient identity.
-/
namespace K2085.Tree

variable {α β : Type} [DecidableEq β]

def color (b : β) (x : FreeGroup β) : Bool :=
  decide (x.toWord.head? = some (b,false))

theorem head_stable (x : FreeGroup β) (a : Letter β)
    (hx : x ≠ 1) (hy : x * FreeGroup.mk [a] ≠ 1) :
    (x * FreeGroup.mk [a]).toWord.head? = x.toWord.head? := by
  rcases a with ⟨s,t⟩
  rw [ne_eq, ← FreeGroup.toWord_eq_nil_iff] at hx hy
  rw [FreeGroup.toWord_mul_mk_eq] at hy ⊢
  cases h : x.toWord with
  | nil => exact (hx h).elim
  | cons u us =>
    rw [h] at hy
    split <;> rename_i hh
    · rw [ite_eq_left hh] at hy
      cases us with
      | nil => exact (hy rfl).elim
      | cons v vs => rfl
    · rfl

theorem color_back (b : β) (x : FreeGroup β) :
    color b (x * (FreeGroup.of b)⁻¹) ≠ color b x ↔ x = 1 := by
  by_cases hx : x = 1
  · subst x
    simp [color, FreeGroup.invRev]
  by_cases hy : x * (FreeGroup.of b)⁻¹ = 1
  · have he : x = FreeGroup.of b := mul_inv_eq_one.mp hy
    rw [hy, he]
    simp [color]
  have he : (FreeGroup.of b)⁻¹ = FreeGroup.mk [(b,false)] := rfl
  rw [he] at hy ⊢
  unfold color
  rw [head_stable x _ hx hy]
  simp [hx]

variable [DecidableEq α] {H : Subgroup (FreeGroup α)}

theorem stable_word (e : H ≃* FreeGroup β) (b : β) (L : Word β) :
    ∃ N : ℕ, ∀ h : H, N ≤ FreeGroup.norm (h : FreeGroup α) →
      color b (e h) = color b (e h * FreeGroup.mk L) := by
  induction L with
  | nil => exact ⟨0, fun _ _ => by rw [← FreeGroup.one_eq_mk, mul_one]⟩
  | cons s L ih =>
    obtain ⟨N,hN⟩ := ih
    let d : H := e.symm (FreeGroup.mk [s])
    have hd : e d = FreeGroup.mk [s] := e.apply_symm_apply _
    refine ⟨N + FreeGroup.norm (d : FreeGroup α) + 1, ?_⟩
    intro h hh
    have hlarge := FreeGroup.norm_mul_le ((h*d : H) : FreeGroup α) (d : FreeGroup α)⁻¹
    rw [Subgroup.coe_mul, mul_inv_cancel_right, FreeGroup.norm_inv_eq] at hlarge
    have hh0 : h ≠ 1 := by
      intro he
      rw [he, Subgroup.coe_one, FreeGroup.norm_one] at hh
      omega
    have hd0 : h*d ≠ 1 := by
      intro he
      have he' : (h : FreeGroup α) * (d : FreeGroup α) = 1 :=
        congrArg (fun a : H => (a : FreeGroup α)) he
      rw [he', FreeGroup.norm_one] at hlarge
      omega
    have he0 : e h ≠ 1 := fun h0 => hh0 (e.injective (h0.trans (map_one e).symm))
    have hde0 : e h * FreeGroup.mk [s] ≠ 1 := by
      rw [← hd, ← map_mul]
      exact fun h0 => hd0 (e.injective (h0.trans (map_one e).symm))
    have hnext := hN (h*d) (by rw [Subgroup.coe_mul]; omega)
    rw [map_mul, hd] at hnext
    rw [show FreeGroup.mk (s :: L) = FreeGroup.mk [s] * FreeGroup.mk L from rfl,
      ← mul_assoc, ← hnext]
    unfold color
    rw [head_stable _ _ he0 hde0]

theorem stable_pair (e : H ≃* FreeGroup β) (b : β) (r s : FreeGroup α) :
    ∃ N : ℕ, ∀ h k : H, (h : FreeGroup α) * r = (k : FreeGroup α) * s →
      N ≤ FreeGroup.norm ((h : FreeGroup α) * r) → color b (e h) = color b (e k) := by
  by_cases hmem : r * s⁻¹ ∈ H
  · let d : H := ⟨r*s⁻¹,hmem⟩
    obtain ⟨N,hN⟩ := stable_word e b (e d).toWord
    refine ⟨N + FreeGroup.norm r, ?_⟩
    intro h k hhk hl
    have hk : h * d = k := by
      apply Subtype.ext
      change (h : FreeGroup α) * (r * s⁻¹) = (k : FreeGroup α)
      rw [← mul_assoc, hhk, mul_inv_cancel_right]
    rw [← hk, map_mul]
    have hd := hN h (by have := FreeGroup.norm_mul_le (h : FreeGroup α) r; omega)
    rw [FreeGroup.mk_toWord] at hd
    exact hd
  · refine ⟨0,?_⟩
    intro h k hhk _
    apply False.elim
    apply hmem
    have he : r * s⁻¹ = (h : FreeGroup α)⁻¹ * (k : FreeGroup α) := by
      apply mul_left_cancel (a := (h : FreeGroup α))
      rw [← mul_assoc, hhk, mul_inv_cancel_right, mul_inv_cancel_left]
    rw [he]
    exact H.mul_mem (H.inv_mem h.property) k.property

end K2085.Tree

namespace K2085.Tree

variable {α V : Type}

theorem rotate_cases {n : ℕ} (i : Fin n) :
    ((finRotate n i).val = i.val + 1 ∧ i.val + 1 < n) ∨
    ((finRotate n i).val = 0 ∧ i.val + 1 = n) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split <;> rename_i he
    · subst i
      simp
    · have h := Fin.val_lt_last he
      exact Or.inl ⟨rfl,by omega⟩

theorem distinct_turns (w : Word α) (hcy : FreeGroup.IsCyclicallyReduced w) :
    ∀ i, lhs w i ≠ rhs w i := by
  have hstep : ∀ i, bar (rhs w i) ≠ rhs w (nxt w i) := by
    intro i
    have hrel : (rhs w i).1 = (rhs w (nxt w i)).1 →
        (rhs w i).2 = (rhs w (nxt w i)).2 := by
      rcases rotate_cases i with ⟨hj,hl⟩ | ⟨hj,hl⟩
      · have hrel := (List.isChain_iff_getElem.mp hcy.1) i.val hl
        simpa only [rhs, List.get_eq_getElem, nxt, hj] using hrel
      · have hne : w ≠ [] := List.length_pos_iff.mp i.pos
        refine hcy.2 (rhs w i) ?_ (rhs w (nxt w i)) ?_
        · rw [Option.mem_def, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
          have he : w.length - 1 = i.val := by omega
          simp only [he, rhs, List.get_eq_getElem]
        · rw [Option.mem_def, List.head?_eq_some_head hne, List.head_eq_getElem]
          simp only [rhs, List.get_eq_getElem, nxt, hj]
    intro h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    change (rhs w i).1 = (rhs w (nxt w i)).1 at hfst
    change (!(rhs w i).2) = (rhs w (nxt w i)).2 at hsnd
    rw [← hrel hfst] at hsnd
    cases hbit : (rhs w i).2 <;> simp [hbit] at hsnd
  intro i
  simpa only [Equiv.apply_symm_apply, rhs_prev, bar_bar] using hstep ((nxt w).symm i)

theorem pre_step (w : Word α) (i : Phase w) :
    (pre w i * FreeGroup.mk [rhs w i] = pre w (nxt w i) ∧ (nxt w i).val ≠ 0) ∨
    (pre w i * FreeGroup.mk [rhs w i] = FreeGroup.mk w ∧ (nxt w i).val = 0) := by
  have he : pre w i * FreeGroup.mk [rhs w i] = FreeGroup.mk (w.take (i.val+1)) := by
    rw [List.take_succ_eq_append_getElem i.isLt, pre, FreeGroup.mul_mk, rhs,
      List.get_eq_getElem]
  rw [he]
  rcases rotate_cases i with ⟨hj,hl⟩ | ⟨hj,hl⟩
  · exact Or.inl ⟨by rw [pre,nxt,hj],fun hz => Nat.succ_ne_zero i.val (hj.symm.trans hz)⟩
  · right
    exact ⟨by rw [hl,List.take_length],hj⟩

def travel (w : Word α) (k : ℕ) (i : Phase w) : FreeGroup α :=
  (FreeGroup.mk w)^k * pre w i

theorem travel_step (w : Word α) (i : Phase w) (k : ℕ) :
    (go (travel w k i) (rhs w i) = travel w k (nxt w i) ∧ (nxt w i).val ≠ 0) ∨
    (go (travel w k i) (rhs w i) = travel w (k+1) (nxt w i) ∧ (nxt w i).val = 0) := by
  rcases pre_step w i with ⟨he,hne⟩ | ⟨he,hz⟩
  · exact Or.inl ⟨by rw [go, travel, mul_assoc, he, travel],hne⟩
  · right
    refine ⟨?_,hz⟩
    rw [go, travel, mul_assoc, he, travel, pow_succ]
    have hzero : pre w (nxt w i) = 1 := by
      rw [pre, hz, List.take_zero, ← FreeGroup.one_eq_mk]
    rw [hzero, mul_one]

variable {w : Word α} {p : α → Equiv.Perm V} {o : V}
    {H : Subgroup (FreeGroup α)} {n : ℕ}

def kept (w : Word α) (p : α → Equiv.Perm V) (o : V)
    (g : FreeGroup α) (i : Phase w) := Retained w p o (act p o g) i

theorem kept_iff (hh : ∀ g, g ∈ H ↔ act p o g = o)
    (hn : 0 < n) (hm : (FreeGroup.mk w)^n ∈ H) (g : FreeGroup α) (i : Phase w) :
    kept w p o g i ↔ ∃ (k : Fin n) (h : H), g = (h : FreeGroup α) * travel w k.val i := by
  constructor
  · rintro ⟨j,hj⟩
    let k : Fin n := ⟨j % n, Nat.mod_lt _ hn⟩
    have hact : act p o (travel w k.val i) = act p o g := by
      have he : (FreeGroup.mk w)^j = ((FreeGroup.mk w)^n)^(j/n) * (FreeGroup.mk w)^(j%n) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [he, mul_assoc, act_mul, (hh _).mp (H.pow_mem hm (j/n))] at hj
      exact hj
    have hmem : g * (travel w k.val i)⁻¹ ∈ H := by
      rw [hh, act_mul, ← hact, ← act_mul, mul_inv_cancel, act_one]
    refine ⟨k,⟨_,hmem⟩,?_⟩
    exact (inv_mul_cancel_right g (travel w k.val i)).symm
  · rintro ⟨k,h,rfl⟩
    refine ⟨k.val,?_⟩
    change act p o (travel w k.val i) = act p o ((h : FreeGroup α) * travel w k.val i)
    rw [act_mul p o (h : FreeGroup α), (hh _).mp h.property]

theorem travel_distinct (hmin : ∀ k : ℕ, 0 < k → k < n → (FreeGroup.mk w)^k ∉ H)
    (i : Phase w) (k l : Fin n) (h u : H)
    (he : (h : FreeGroup α) * travel w k.val i = (u : FreeGroup α) * travel w l.val i) :
    k = l ∧ h = u := by
  have hnot : ∀ (k l : Fin n) (h u : H),
      (h : FreeGroup α) * travel w k.val i = (u : FreeGroup α) * travel w l.val i →
      l.val < k.val → False := by
    intro k l h u he hlt
    have heq : (h : FreeGroup α) * (FreeGroup.mk w)^(k.val - l.val) = (u : FreeGroup α) := by
      have h1 : (h : FreeGroup α) * (FreeGroup.mk w)^k.val =
          (u : FreeGroup α) * (FreeGroup.mk w)^l.val := by
        apply mul_right_cancel (b := pre w i)
        simpa only [travel, mul_assoc] using he
      apply mul_right_cancel (b := (FreeGroup.mk w)^l.val)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact h1
    apply hmin (k.val-l.val) (by omega) (by omega)
    rw [← inv_mul_cancel_left (h : FreeGroup α) ((FreeGroup.mk w)^(k.val-l.val)), heq]
    exact H.mul_mem (H.inv_mem h.property) u.property
  have hekl : k = l := by
    have h1 := hnot k l h u he
    have h2 := hnot l k u h he.symm
    exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2))
  subst l
  exact ⟨rfl, Subtype.ext (mul_right_cancel he)⟩

end K2085.Tree

/-! Coordinates on the ordinary cycle of a word.  Taking one step
backward changes the subgroup coordinate only at the initial turn
of the initial lap. -/

namespace K2085.Tree
variable {α V : Type} {w : Word α} {p : α → Equiv.Perm V} {o : V}
    {H : Subgroup (FreeGroup α)} {n : ℕ}

theorem go_swap (g u : FreeGroup α) (d : Letter α) :
    go g d = u ↔ go u (bar d) = g := by
  constructor
  · intro h
    rw [← h, go_back]
  · intro h
    rw [← h]
    simpa only [bar_bar] using go_back u (bar d)

theorem go_mul (a g : FreeGroup α) (d : Letter α) :
    go (a*g) d = a * go g d := mul_assoc _ _ _

theorem last_step (w : Word α) (i : Phase w) (k : ℕ) :
    go (travel w k ((nxt w).symm i)) (rhs w ((nxt w).symm i)) =
    if i.val = 0 then travel w (k+1) i else travel w k i := by
  have h := travel_step w ((nxt w).symm i) k
  rw [Equiv.apply_symm_apply] at h
  rcases h with ⟨he,hne⟩ | ⟨he,hz⟩
  · rw [ite_eq_right hne, he]
  · rw [ite_eq_left hz, he]

theorem back_form (hn : 0 < n) (hm : (FreeGroup.mk w)^n ∈ H)
    (h : H) (k : Fin n) (i : Phase w) :
    ∃ l : Fin n, go ((h : FreeGroup α) * travel w k.val i) (lhs w i) =
        (((if i.val = 0 ∧ k.val = 0 then h * (⟨_,hm⟩ : H)⁻¹ else h) : H) : FreeGroup α) *
          travel w l.val ((nxt w).symm i) := by
  by_cases hi : i.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨⟨n-1,by omega⟩,?_⟩
      rw [ite_eq_left (And.intro hi hk), go_swap, ← rhs_prev, go_mul, last_step, ite_eq_left hi]
      change ((h : FreeGroup α) * ((FreeGroup.mk w)^n)⁻¹) * travel w (n-1+1) i = _
      rw [Nat.sub_add_cancel hn, hk, travel, travel, pow_zero, one_mul]
      simp only [mul_assoc, inv_mul_cancel_left]
    · refine ⟨⟨k.val-1,by omega⟩,?_⟩
      rw [ite_eq_right (fun h : i.val = 0 ∧ k.val = 0 => hk h.2), go_swap, ← rhs_prev,
        go_mul, last_step, ite_eq_left hi]
      change (h : FreeGroup α) * travel w (k.val-1+1) i = _
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k.val)]
  · refine ⟨k,?_⟩
    rw [ite_eq_right (fun h : i.val = 0 ∧ k.val = 0 => hi h.1), go_swap, ← rhs_prev,
      go_mul, last_step, ite_eq_right hi]

theorem kept_step (hh : ∀ g, g ∈ H ↔ act p o g = o)
    (hn : 0 < n) (hm : (FreeGroup.mk w)^n ∈ H) (g : FreeGroup α) (i : Phase w) :
    kept w p o g i ↔ kept w p o (go g (rhs w i)) (nxt w i) := by
  constructor
  · rintro ⟨j,hj⟩
    have hact : act p o (go (travel w j i) (rhs w i)) = act p o (go g (rhs w i)) := by
      rw [go, act_mul, show act p o (travel w j i) = act p o g from hj, go, act_mul]
    rcases travel_step w i j with ⟨he,_⟩ | ⟨he,_⟩
    · rw [he] at hact
      exact ⟨j,hact⟩
    · rw [he] at hact
      exact ⟨j+1,hact⟩
  · intro h
    obtain ⟨k,a,ha⟩ := (kept_iff hh hn hm _ _).mp h
    obtain ⟨l,hl⟩ := back_form hn hm a k (nxt w i)
    rw [← ha, lhs_nxt, go_back, Equiv.symm_apply_apply] at hl
    exact (kept_iff hh hn hm _ _).mpr ⟨l,_,hl⟩

open scoped Classical in
/-- Any subgroup coloring on the coordinate at the start of the entire
retained cycle induces a function on all turns. -/
def turnColor (w : Word α) (n : ℕ) (c : H → Bool) (g : FreeGroup α) (i : Phase w) : Bool :=
  if hc : ∃ h : H, ∃ k : Fin n, g = (h : FreeGroup α) * travel w k.val i
  then c hc.choose else false

theorem turnColor_eq (hmin : ∀ k : ℕ, 0 < k → k < n → (FreeGroup.mk w)^k ∉ H)
    (c : H → Bool) (h : H) (k : Fin n) (i : Phase w) :
    turnColor w n c ((h : FreeGroup α) * travel w k.val i) i = c h := by
  unfold turnColor
  split <;> rename_i hc
  · obtain ⟨l,hl⟩ := hc.choose_spec
    exact congrArg c (travel_distinct hmin i k l h hc.choose hl).2.symm
  · exact (hc ⟨h,k,rfl⟩).elim

theorem turn_contrast (hh : ∀ g, g ∈ H ↔ act p o g = o)
    (hn : 0 < n) (hm : (FreeGroup.mk w)^n ∈ H)
    (hmin : ∀ k : ℕ, 0 < k → k < n → (FreeGroup.mk w)^k ∉ H)
    (c : H → Bool) (hc : ∀ h : H, c (h * (⟨_,hm⟩ : H)⁻¹) ≠ c h ↔ h = 1)
    (g : FreeGroup α) (i : Phase w) (hi : kept w p o g i) :
    incoming w (turnColor w n c) g i ≠ turnColor w n c g i ↔ g = 1 ∧ i.val = 0 := by
  obtain ⟨k,h,rfl⟩ := (kept_iff hh hn hm g i).mp hi
  obtain ⟨l,hl⟩ := back_form hn hm h k i
  rw [incoming, hl, turnColor_eq hmin, turnColor_eq hmin]
  constructor
  · intro he
    split at he <;> rename_i hk
    · have heh := (hc h).mp he
      refine ⟨?_,hk.1⟩
      rw [heh, travel, hk.2, pre, hk.1, List.take_zero, ← FreeGroup.one_eq_mk]
      simp
    · exact (he rfl).elim
  · rintro ⟨he,hi⟩
    let z : Fin n := ⟨0,hn⟩
    have hes : (h : FreeGroup α) * travel w k.val i =
        ((1 : H) : FreeGroup α) * travel w z.val i := by
      rw [he, travel, pre, hi, List.take_zero, ← FreeGroup.one_eq_mk]
      simp [z]
    obtain ⟨hk,hh1⟩ := travel_distinct hmin i k z h 1 hes
    have hkz : k.val = 0 := congrArg Fin.val hk
    rw [ite_eq_left (And.intro hi hkz)]
    exact (hc h).mpr hh1

end K2085.Tree

namespace K2085.Tree

variable {α β V : Type} [DecidableEq α] [DecidableEq β]
    {w : Word α} {p : α → Equiv.Perm V} {o : V}
    {H : Subgroup (FreeGroup α)} {n : ℕ}

/-- Outside a ball, any two retained turns at the same vertex have equal
outgoing colors. There are only finitely many possible relative shifts
between their subgroup coordinates. -/
theorem far_equal (hh : ∀ g, g ∈ H ↔ act p o g = o) (hn : 0 < n)
    (hm : (FreeGroup.mk w)^n ∈ H)
    (hmin : ∀ k : ℕ, 0 < k → k < n → (FreeGroup.mk w)^k ∉ H)
    (e : H ≃* FreeGroup β) (b : β) :
    ∃ N : ℕ, ∀ g : FreeGroup α, N ≤ FreeGroup.norm g → ∀ i j,
      kept w p o g i → kept w p o g j →
      turnColor w n (fun h : H => color b (e h)) g i =
      turnColor w n (fun h : H => color b (e h)) g j := by
  classical
  let addr (u : Fin n × Phase w) := travel w u.1.val u.2
  have hb := fun (u v : Fin n × Phase w) => stable_pair e b (addr u) (addr v)
  choose R hR using hb
  let N := Finset.univ.sup (fun z : (Fin n × Phase w) × (Fin n × Phase w) => R z.1 z.2)
  refine ⟨N,?_⟩
  intro g hg i j hi hj
  obtain ⟨k,h,he⟩ := (kept_iff hh hn hm _ _).mp hi
  obtain ⟨l,u,hu⟩ := (kept_iff hh hn hm _ _).mp hj
  let c := fun h : H => color b (e h)
  have hi' : turnColor w n c g i = c h := by rw [he, turnColor_eq hmin]
  have hj' : turnColor w n c g j = c u := by rw [hu, turnColor_eq hmin]
  change turnColor w n c g i = turnColor w n c g j
  rw [hi',hj']
  have hbnd : R (k,i) (l,j) ≤ N :=
    Finset.le_sup (f := fun z : (Fin n × Phase w) × (Fin n × Phase w) => R z.1 z.2)
      (Finset.mem_univ ((k,i),(l,j)))
  apply hR (k,i) (l,j) h u (he.symm.trans hu)
  change R (k,i) (l,j) ≤ FreeGroup.norm ((h : FreeGroup α) * travel w k.val i)
  rw [← he]
  exact hbnd.trans hg

end K2085.Tree

namespace K2085

open K2085.Tree

theorem obstruction {α V : Type} [Fintype α] [Fintype V]
    (w : Word α) (hne : w ≠ []) (hcy : FreeGroup.IsCyclicallyReduced w)
    (p : α → Equiv.Perm V) (o : V) (_ht : Transit p o)
    (hg : ∀ y, Good w (Retained w p o y))
    (H : Subgroup (FreeGroup α)) (hh : ∀ g, g ∈ H ↔ act p o g = o)
    (n : ℕ) (hn : 0 < n) (hm : (FreeGroup.mk w)^n ∈ H)
    (hmin : ∀ k : ℕ, 0 < k → k < n → (FreeGroup.mk w)^k ∉ H) :
    ¬ Primitive (⟨_,hm⟩ : H) := by
  classical
  -- Only the orbit of o is needed. The proof applies to every ambient action.
  rintro ⟨β,e,b,he⟩
  let c : H → Bool := fun h => color b (e h)
  have hc : ∀ h : H, c (h * (⟨_,hm⟩ : H)⁻¹) ≠ c h ↔ h = 1 := by
    intro h
    unfold c
    rw [map_mul, map_inv, he, color_back, ← map_one e, e.injective.eq_iff]
  let C := turnColor w n c
  have hcon := turn_contrast hh hn hm hmin c hc
  have haway : ∀ g, g ≠ 1 → ∀ i, kept w p o g i → incoming w C g i = C g i := by
    intro g hg1 i hi
    by_contra h
    exact hg1 ((hcon g i hi).mp h).1
  apply Tree.impossible (K := kept w p o) (C := C) (w := w)
    (distinct_turns w hcy) (fun g => hg (act p o g)) (kept_step hh hn hm) haway
  · let z : Phase w := ⟨0, List.length_pos_iff.mpr hne⟩
    have hz : kept w p o 1 z := by
      refine ⟨0,?_⟩
      simp [pre, z, ← FreeGroup.one_eq_mk]
    refine ⟨z,hz,(hcon 1 z hz).mpr ⟨rfl,rfl⟩,?_⟩
    intro j hj hjz
    by_contra h
    exact hjz (Fin.ext ((hcon 1 j hj).mp h).2)
  · obtain ⟨N,hN⟩ := far_equal hh hn hm hmin e b
    refine ⟨N+1,?_⟩
    intro g hl d
    have hg1 : g ≠ 1 := by
      intro heq
      rw [heq, FreeGroup.norm_one] at hl
      omega
    by_cases hex : ∃ i, kept w p o g i
    · obtain ⟨i,hi⟩ := hex
      refine ⟨C g i,?_⟩
      intro j hj
      have heq : C g j = C g i := hN g (by omega) j i hj hi
      exact ⟨fun _ => (haway g hg1 j hj).trans heq, fun _ => heq⟩
    exact ⟨false,fun i hi => (hex ⟨i,hi⟩).elim⟩

end K2085
