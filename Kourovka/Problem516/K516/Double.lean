import K516.DoubleSound

/-! The double-coset test and the trivial intersection at the terminal vertex. -/
noncomputable section
namespace K516.Double

variable {P : Progressions}

theorem allowed_V {v : J P} (hv : v ∈ V P) (X : ℤ) :
    v.right = 1 ∧ ∀ p ∈ (act P (pos X 0) v.left).toWord, allowed P X p := by
  unfold V at hv
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨t,rfl⟩ := hv
    refine ⟨rfl,?_⟩
    simp [letter, allowed]
  | one =>
    exact ⟨rfl, by simp⟩
  | mul u v _ _ hu hv =>
    refine ⟨by simp [hu.1,hv.1],?_⟩
    rw [SemidirectProduct.mul_left, hu.1, map_one, MulAut.one_apply, map_mul]
    intro p hp
    have hm := (FreeGroup.toWord_mul_sublist _ _).subset hp
    exact (List.mem_append.mp hm).elim (hu.2 p) (hv.2 p)
  | inv u _ hu =>
    refine ⟨by simp [hu.1],?_⟩
    rw [SemidirectProduct.inv_left, hu.1, inv_one, map_one, MulAut.one_apply, map_inv,
      FreeGroup.toWord_inv, FreeGroup.invRev]
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    exact hu.2 q hq

theorem walk_of_normal {x z : ℤ} {v : J P} {l : List (Tile P)} (hn : normal none l)
    (hv : v ∈ V P)
    (h : embed P (word l) = b P (code x) * v * (b P (code z))⁻¹) :
    Walk P false x none z l.length := by
  have hal := allowed_V hv (code x)
  have hl : (embed P (word l)).left = act P (pos (code x) 0) v.left := by
    rw [h]
    simp [b, tr, pos]
  have hr : stop 1 l = address (code x) false z := by
    rw [read_one] at h
    have e := congrArg SemidirectProduct.right h
    apply Multiplicative.toAdd.injective
    simp [b, tr, address, pos, hal.1, sub_eq_add_neg] at e ⊢
    exact e
  have hi : address (code x) false x = 1 := by
    simp [address, pos]
  apply read_walk (X := code x) (prev := none) (s := false) (l := l) hn
  · rw [hi, ← reduced_read hn, hl]
    exact hal.2
  · rw [hi]
    exact hr

theorem intersection (P : Progressions) {v : J P} (hv : v ∈ V P)
    (h : b P (code P.τ) * v * (b P (code P.τ))⁻¹ ∈ U P) : v = 1 := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨l, hn, rfl⟩ := normalize g
  have h₀ := walk_empty P (walk_of_normal hn hv hg)
  have hl : l = [] := List.length_eq_zero_iff.mp h₀
  rw [hl, word, map_one] at hg
  have hh := mul_inv_eq_one.mp hg.symm
  exact mul_eq_left.mp hh

def related (P : Progressions) (g h : J P) : Prop :=
  ∃ u ∈ U P, ∃ v ∈ V P, g = u * h * v

theorem related.refl (P : Progressions) (a : J P) : related P a a :=
  ⟨1, (U P).one_mem, 1, (V P).one_mem, by simp⟩

theorem related.symm {a b : J P} (h : related P a b) : related P b a := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨u⁻¹, (U P).inv_mem hu, v⁻¹, (V P).inv_mem hv, by rw [e]; group⟩

theorem related.trans {a b c : J P} (h : related P a b) (k : related P b c) :
    related P a c := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  obtain ⟨s,hs,t,ht,f⟩ := k
  exact ⟨u*s, (U P).mul_mem hu hs, t*v, (V P).mul_mem ht hv, by rw [e,f]; group⟩

theorem letter_mem (P : Progressions) (t : Tag P) : letter P t ∈ V P :=
  Subgroup.subset_closure (Set.mem_range_self _)

theorem letter_comm {d : D} {t : Tag P} (h : delta P d t = 0) :
    Commute (SemidirectProduct.inr d) (letter P t) := by
  change SemidirectProduct.inr d * letter P t = letter P t * SemidirectProduct.inr d
  unfold letter
  rw [emit, act_of, h, zero_add]

theorem cross (P : Progressions) (i : I P) (k : ℤ) :
    related P (b P (code (source P i false k))) (tr P 0 (code (source P i true k))) := by
  let X := code (source P i false k)
  let Y := code (source P i true k)
  let a := letter P (i,false)
  let d := letter P (i,true)
  let r : Tile P := ⟨i,false,true,k⟩
  refine ⟨embed P r.word, ⟨r.word, rfl⟩, d * a⁻¹,
    (V P).mul_mem (letter_mem _ _) ((V P).inv_mem (letter_mem _ _)), ?_⟩
  have c₁ : Commute (b P X) a := letter_comm rfl
  have c₂ : Commute (tr P 0 Y) d := letter_comm rfl
  have e : tr P X (-Y) * tr P 0 Y = b P X := by
    rw [tr, tr, b, tr, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  have he : embed P r.word = a * tr P X (-Y) * d⁻¹ := by
    rw [Tile.embed_word, show r.move = pos X (-Y) from Tile.forward P i k]
    rfl
  change b P X = embed P r.word * tr P 0 Y * (d * a⁻¹)
  rw [he, mul_assoc (a * _) d⁻¹, ← c₂.inv_right.eq,
      ← mul_assoc (a * _) (tr P 0 Y) d⁻¹, mul_assoc a (tr P X (-Y)) (tr P 0 Y), e, ← c₁.eq]
  group

theorem related_step (P : Progressions) {x y : ℤ} (h : P.step x y) :
    related P (b P (code x)) (b P (code y)) := by
  obtain ⟨i,k,rfl,rfl⟩ := h
  exact (cross P (some i) k).trans (cross P none ((P.rule i).dst k)).symm

theorem double_iff (P : Progressions) (x : ℤ) :
    (∃ u ∈ U P, ∃ v ∈ V P, b P (code x) = u * b P (code P.τ) * v) ↔
      Relation.EqvGen P.step x P.τ := by
  constructor
  · rintro ⟨u, ⟨g, rfl⟩, v,hv,h⟩
    obtain ⟨l,hn,rfl⟩ := normalize g
    apply walk_connected (walk_of_normal (x := x) (z := P.τ) hn ((V P).inv_mem hv) ?_)
    rw [h]
    group
  · intro h
    change related P (b P (code x)) (b P (code P.τ))
    generalize P.τ = y at h ⊢
    induction h with
    | rel _ _ h => exact related_step P h
    | refl _ => exact related.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

end K516.Double
