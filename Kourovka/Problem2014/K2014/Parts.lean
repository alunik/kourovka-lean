import K2014.Data

/-!
The even and odd copies, and the assignment of their letters in an arbitrary
target. Any three vertices include two on the same side, so all triples of
assigned vertices vanish, even before imposing the crossing relations.
-/

namespace K2014

def ix (b : Bool) (n : ℕ) := 2 * n + b.toNat

def ie (b : Bool) (e : Edge) : Edge :=
  ⟨(ix b e.val.1, ix b e.val.2), by
    have lt := e.property
    dsimp [ix]
    omega⟩

theorem side_ix (b : Bool) (n : ℕ) : side (ix b n) = b := by
  cases b <;> simp [side, ix]

theorem internal (b : Bool) (e : Edge) : ¬ Cross (ie b e) := by
  simp [Cross, ie, side_ix]

private theorem ix_half (i : ℕ) : ix (side i) (i / 2) = i := by
  by_cases h : i % 2 = 1 <;> simp [ix, side, h] <;> omega

private theorem half_ix (b : Bool) (n : ℕ) : ix b n / 2 = n := by
  cases b <;> simp [ix]
  omega

theorem covers_s (i : ℕ) : ∃ b n, ix b n = i :=
  ⟨side i, i / 2, ix_half i⟩

private def halfEdge (e : Edge) (h : ¬ Cross e) : Edge :=
  ⟨(e.val.1 / 2, e.val.2 / 2), by
    have hs : side e.val.1 = side e.val.2 := not_not.mp h
    have a := ix_half e.val.1
    have b := ix_half e.val.2
    rw [hs] at a
    unfold ix at a b
    have lt := e.property
    dsimp
    omega⟩

theorem covers_u (e : Edge) (ne : ¬ Cross e) : ∃ b f, ie b f = e := by
  refine ⟨side e.val.1, halfEdge e ne, Subtype.ext ?_⟩
  apply Prod.ext
  · exact ix_half _
  · change ix (side e.val.1) (e.val.2 / 2) = e.val.2
    have h : side e.val.1 = side e.val.2 := not_not.mp ne
    rw [h, ix_half]

private theorem half_ie (j : Bool) (e : Edge) :
    halfEdge (ie j e) (internal j e) = e := by
  apply Subtype.ext
  apply Prod.ext <;> exact half_ix _ _

variable {H : Type} [Group H]

private theorem inverse_cm (x y : H) : (cm x y)⁻¹ = cm y x := by
  unfold cm
  group

private theorem pairs_side (p q r : Bool) : p = q ∨ q = r ∨ r = p := by
  cases p <;> cases q <;> cases r <;> simp

/-- Two vertices on the same side have bracket a cube, commuting with all
vertices. Rotation and interchange suffice to handle any triple. -/
private theorem vertex_triples (l : Laws H) (v : ℕ → H) (y : Edge → H)
    (vc : ∀ i, v i ^ 3 = 1)
    (ye : ∀ e : Edge, ¬ Cross e → y e ^ 3 = cm (v e.val.1) (v e.val.2))
    (i j k : ℕ) : tr (v i) (v j) (v k) = 1 := by
  have ordered (p q r : ℕ) (lt : p < q) (s : side p = side q) :
      tr (v p) (v q) (v r) = 1 := by
    let f : Edge := ⟨(p, q), lt⟩
    have hf : y f ^ 3 = cm (v p) (v q) := ye f (fun h => h s)
    rw [tr, ← hf, l.cube, ← inverse_cm (v r) (y f), inv_pow, ← l.cube, vc]
    simp [cm]
  have pair (p q r : ℕ) (s : side p = side q) :
      tr (v p) (v q) (v r) = 1 := by
    rcases lt_trichotomy p q with lt | eq | gt
    · exact ordered p q r lt s
    · subst q
      simp [tr, cm]
    · rw [l.swap, ordered q p r gt s.symm, inv_one]
  rcases pairs_side (side i) (side j) (side k) with s | s | s
  · exact pair i j k s
  · rw [← l.rot, pair j k i s]
  · rw [l.rot (v k) (v i) (v j), pair k i j s]

theorem glue (l : Laws H) (a : Bool → ℕ → H) (b : Bool → Edge → H)
    (ac : ∀ j i, a j i ^ 3 = 1)
    (be : ∀ j (e : Edge), b j e ^ 3 = cm (a j e.val.1) (a j e.val.2)) :
    ∃ (v : ℕ → H) (y : Edge → H),
      (∀ j i, v (ix j i) = a j i) ∧
      (∀ j e, y (ie j e) = b j e) ∧
      (∀ i, v i ^ 3 = 1) ∧
      (∀ e : Edge, ¬ Cross e → y e ^ 3 = cm (v e.val.1) (v e.val.2)) ∧
      (∀ e, Cross e → y e = 1) ∧
      (∀ e i, Cross e → cm (rel v y e) (v i) = 1) := by
  classical
  let v (i : ℕ) := a (side i) (i / 2)
  let y (e : Edge) := if h : Cross e then (1 : H) else b (side e.val.1) (halfEdge e h)
  have vp (j : Bool) (i : ℕ) : v (ix j i) = a j i := by
    simp only [v, side_ix, half_ix]
  have yp (j : Bool) (e : Edge) : y (ie j e) = b j e := by
    dsimp only [y]
    rw [dite_eq_right (internal j e), half_ie]
    exact congrArg (fun k => b k e) (side_ix j e.val.1)
  have vc (i : ℕ) : v i ^ 3 = 1 := ac _ _
  have ye (e : Edge) (ne : ¬ Cross e) : y e ^ 3 = cm (v e.val.1) (v e.val.2) := by
    obtain ⟨j, f, rfl⟩ := covers_u e ne
    rw [yp, be]
    simp only [ie, vp]
  have yc (e : Edge) (he : Cross e) : y e = 1 := dite_eq_left he
  refine ⟨v, y, vp, yp, vc, ye, yc, ?_⟩
  intro e i he
  rw [rel, yc e he, one_pow, one_mul, inverse_cm]
  exact vertex_triples l v y vc ye _ _ _

end K2014
