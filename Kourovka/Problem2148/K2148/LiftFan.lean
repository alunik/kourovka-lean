import K2148.LiftBoundary
import K2148.LiftRows

/-!
# Lifting triangles across the quotient

Minimize the number of conjugates of powers while allowing each of the
three outer labels to vary in its permitted set. Every integral correction
balanced on the triangles yields another such relation. The estimate with
one extra vertex therefore bounds the full sum of the absolute exponents.
-/

noncomputable section
namespace K2148.Marking
open Correction Polygon

variable {G C D I : Type} [Group G] {u x y z : G} {X Y Z : Set G}
  {n B : ℝ} {k : List ℤ}

private def Shortest (u : G) (X Y Z : Set G) (m : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ T : List (G × ℤ), holes T u * (x*y*z) = 1 → m ≤ T.length

private theorem Shortest.nonzero {T : List (G × ℤ)} (hm : Shortest u X Y Z T.length)
    (h₁ : x ∈ X) (h₂ : y ∈ Y) (h₃ : z ∈ Z) (hrel : holes T u * (x*y*z) = 1) :
    ∀ t ∈ T, t.2 ≠ 0 := by
  intro t ht ht₀
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem ht
  have hshort : holes (P ++ Q) u * (x*y*z) = 1 := by
    simpa [holes, ht₀] using hrel
  have hle := hm x h₁ y h₂ z h₃ (P ++ Q) hshort
  simp only [List.length_append, List.length_cons, Nat.add_succ] at hle
  exact Nat.not_succ_le_self _ hle

private theorem shortest_exists (h₁ : x ∈ X) (h₂ : y ∈ Y) (h₃ : z ∈ Z)
    (h : x*y*z ∈ Subgroup.normalClosure ({u} : Set G)) :
    ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, ∃ T : List (G × ℤ),
      holes T u * (a*b*c) = 1 ∧ Shortest u X Y Z T.length := by
  classical
  let P (m : ℕ) := ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, ∃ T : List (G × ℤ),
    holes T u * (a*b*c) = 1 ∧ T.length = m
  obtain ⟨S, _, hS⟩ := holes_of_normalClosure ((Subgroup.normalClosure ({u} : Set G)).inv_mem h)
  have hp : ∃ m, P m :=
    ⟨S.length, x, h₁, y, h₂, z, h₃, S, by rw [hS, inv_mul_cancel], rfl⟩
  obtain ⟨a, ha, b, hb, c, hc, T, hT, hlen⟩ := Nat.find_spec hp
  refine ⟨a, ha, b, hb, c, hc, T, hT, ?_⟩
  intro a' ha' b' hb' c' hc' S' hS'
  rw [hlen]
  exact Nat.find_min' hp ⟨a', ha', b', hb', c', hc', S', hS', rfl⟩

private theorem complete_free {J R : Type} [Fintype D] [Fintype J] [Fintype R] [Fintype I] :
    ends I (Sum.inl ∘ Sum.inl : D → (D ⊕ J) ⊕ R) +
    ends I (Sum.inl ∘ Sum.inr : J → (D ⊕ J) ⊕ R) +
    ends I (Sum.inr : R → (D ⊕ J) ⊕ R) +
    (Finset.univ : Finset I).val.map Tag.terminal = totalTags ((D ⊕ J) ⊕ R) I := by
  rw [← ends_sum (Sum.inl : D ⊕ J → (D ⊕ J) ⊕ R)]
  unfold totalTags ends
  rw [univ_map_sum (Tag.outEdge : (D ⊕ J) ⊕ R → Tag ((D ⊕ J) ⊕ R) I),
    univ_map_sum (Tag.inEdge : (D ⊕ J) ⊕ R → Tag ((D ⊕ J) ⊕ R) I)]
  ac_rfl

variable [MulAction G C] [DecidableEq C] {M : Marking G C B}
  {f : C → G} {base : C}

private theorem corrected_nonzero (he : Equivariant (MonoidHom.id G) f) (hbase : f base = u)
    (hx : M.Permitted f X) (hy : M.Permitted f Y) (hz : M.Permitted f Z)
    (h₁ : x ∈ X) (h₂ : y ∈ Y) (h₃ : z ∈ Z) (hm : Shortest u X Y Z k.length)
    (P : List (Hole G G C D (Fin k.length))) (hi : P.map Hole.index = List.ofFn id)
    {w : List (RawSide G G C D (Fin k.length))} {a : G} {F : D → ℝ} {A : Fin k.length → ℝ}
    (hw : w.map RawSide.label = [x,y,z]) (walk : Walk M (MonoidHom.id G) F A a w)
    (e : D → ℤ) (b : Fin k.length → ℤ)
    (h : corrected f e b
      (P.flatMap (Hole.sides (MonoidHom.id G) (MonoidHom.id G) base u k.get) ++ w) = 1) :
    ∀ i, k.get i + b i ≠ 0 := by
  let S := P.map (Hole.lifted (MonoidHom.id G) id f e b k.get)
  have hpow : S.map Prod.snd = List.ofFn (fun i => k.get i + b i) :=
    Hole.exponents (MonoidHom.id G) id f e b k.get P hi
  have hlen : S.length = k.length := by simpa using congrArg List.length hpow
  obtain ⟨a', ha', b', hb', c', hc', hprod⟩ :=
    outer_corrected hx hy hz h₁ h₂ h₃ hw walk e b
  rw [corrected_append, Hole.corrected_product (π := MonoidHom.id G) (σ := id)
    (u := u) (fun _ => rfl) he hbase, hprod] at h
  change holes S u * (a'*b'*c') = 1 at h
  have hm' : Shortest u X Y Z S.length := by rw [hlen]; exact hm
  intro i hzero
  have hz' : (0 : ℤ) ∈ S.map Prod.snd := by
    rw [hpow]
    exact List.mem_ofFn.mpr ⟨i, hzero⟩
  obtain ⟨t, ht, ht₀⟩ := List.mem_map.mp hz'
  exact hm'.nonzero ha' hb' hc' h t ht ht₀

private theorem shortest_bound (he : Equivariant (MonoidHom.id G) f) (hbase : f base = u)
    (hu : ∀ a : G, ∀ j : ℤ, j ≠ 0 →
      M.marks a (a * u ^ j) = [(a • base, n * (j : ℝ))])
    (hx : M.Permitted f X) (hy : M.Permitted f Y) (hz : M.Permitted f Z)
    (h₁ : x ∈ X) (h₂ : y ∈ Y) (h₃ : z ∈ Z)
    {T : List (G × ℤ)} (hrel : holes T u * (x*y*z) = 1)
    (hm : Shortest u X Y Z T.length) (hn : 0 ≤ n) :
    n * (T.length : ℝ) ≤ (3 * (T.length : ℝ) + 3) * B := by
  let k := T.map Prod.snd
  let A : Fin k.length → ℝ := fun i => n * (k.get i : ℝ)
  let p := MonoidHom.id G
  have hT := hm.nonzero h₁ h₂ h₃ hrel
  have cost : (T.length : ℝ) ≤ (k.map fun a : ℤ => |(a : ℝ)|).sum := by
    have hk : ∀ i ∈ k, i ≠ 0 := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
      exact hT t ht
    simpa only [k, List.length_map] using length_cost k hk
  have hp : (labels p u [] T).prod = holes T u := by
    rw [labels_product]
    simp [p, handles]
  let ls := labels p u [] T ++ [x,y,z]
  have prod : ls.prod = 1 := by
    unfold ls
    rw [List.prod_append, hp]
    simpa [mul_assoc] using hrel
  have close : p (1 * ls.prod) = 1 := by rw [prod, one_mul, map_one]
  obtain ⟨D₀, instD, F₀, boundary⟩ := marked_boundary p p base u [] T M hu hT
  obtain ⟨J, instJ, FJ, outer⟩ := free_walk M (holes T u) [x,y,z] A
  obtain ⟨R, instR, FR, diag⟩ := sweep_exists M p 1 ls close
  let D := (D₀ ⊕ J) ⊕ R
  let F : D → ℝ := Sum.elim (Sum.elim F₀ FJ) FR
  obtain ⟨H, P, letters, conjugates, terminals, walk, tagsB⟩ :=
    boundary D (Sum.inl ∘ Sum.inl) F (fun _ => rfl)
  have hH : H = [] := by simpa using letters
  subst H
  let wH := P.flatMap (Hole.sides p p base u k.get)
  have hwH : wH.map RawSide.label = labels p u [] T := by
    have hl := boundary_labels p p base u [] P k.get
    rw [conjugates] at hl
    exact hl
  have walkH : Walk M p F A 1 wH := walk
  obtain ⟨wO, extra, hwO, walkO, hO⟩ := outer D (Sum.inl ∘ Sum.inr) F (fun _ => rfl)
  let w := wH ++ wO
  have hw : w.map RawSide.label = ls := by
    unfold w ls
    rw [List.map_append, hwH, hwO]
  have walk' : Walk M p F A (p 1) w := by
    rw [map_one]
    exact walkH.join (by rw [hwH, hp, one_mul]; exact walkO)
  obtain ⟨r, rows, sw, cover⟩ := diag D (Fin k.length) Sum.inr F A (fun _ => rfl) w hw walk'
  have hr : r = [] := by
    have h := sw.forward
    rw [map_one, M.self] at h
    simpa [signed, outgoing] using h
  subst r
  have hcov : extra + rowTags rows = totalTags D (Fin k.length) := by
    have hH : boundaryTags wH = ends (Fin k.length) (Sum.inl ∘ Sum.inl : D₀ → D) +
        (Finset.univ : Finset (Fin k.length)).val.map Tag.terminal := tagsB
    rw [show tags (incoming ([] : List (C × D))) = (0 : Multiset (Tag D (Fin k.length)))
      from rfl, add_zero] at cover
    rw [cover, show w = wH ++ wO from rfl, boundary_append, hH,
      ← complete_free (D := D₀) (J := J) (R := R), ← hO]
    ac_rfl
  have hsize : (rows.length : ℝ) = 3 * (T.length : ℝ) + 3 := by
    rw [sw.size, ← List.length_map (f := RawSide.label) (as := w), hw]
    simp [ls, labels_length]
  refine (mul_le_mul_of_nonneg_left cost hn).trans ?_
  rw [← hsize]
  refine rows_bound (k := k) F rows extra hcov sw.area ?_ hn
  intro e b hb
  have hm' : Shortest u X Y Z k.length := by simpa only [k, List.length_map] using hm
  refine corrected_nonzero (k := k) he hbase hx hy hz h₁ h₂ h₃ hm' P terminals hwO walkO e b ?_
  have horig : original e b w = 1 := by
    rw [original, List.map_map]
    change (w.map RawSide.label).prod = 1
    rw [hw, prod]
  exact ((sw.fan_of_totals e b hb).preserved he).trans horig

/-- A triangle closing modulo the normal closure has a closing choice of
the three permitted labels in the original group. -/
theorem lift_triangle (M : Marking G C B) (base : C) (f : C → G)
    (he : Equivariant (MonoidHom.id G) f) (hbase : f base = u)
    (hu : ∀ a : G, ∀ j : ℤ, j ≠ 0 →
      M.marks a (a * u ^ j) = [(a • base, n * (j : ℝ))])
    (hB : 0 ≤ B) (hn : 6 * B < n) {X Y Z : Set G}
    (hx : M.Permitted f X) (hy : M.Permitted f Y) (hz : M.Permitted f Z)
    {x y z : G} (h₁ : x ∈ X) (h₂ : y ∈ Y) (h₃ : z ∈ Z)
    (h : x*y*z ∈ Subgroup.normalClosure ({u} : Set G)) :
    ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, a*b*c = 1 := by
  obtain ⟨a, ha, b, hb, c, hc, T, hrel, hm⟩ := shortest_exists h₁ h₂ h₃ h
  have hl := shortest_bound he hbase hu hx hy hz ha hb hc hrel hm (by linarith)
  have hnil : T = [] := by
    by_contra hne
    have hpos : 1 ≤ (T.length : ℝ) := by
      exact_mod_cast (show 1 ≤ T.length from List.length_pos_of_ne_nil hne)
    have hd := mul_lt_mul_of_pos_right hn (show 0 < (T.length : ℝ) by linarith)
    nlinarith only [hl, hd, mul_le_mul_of_nonneg_left hpos hB]
  subst T
  exact ⟨a, ha, b, hb, c, hc, by simpa [holes] using hrel⟩

end K2148.Marking
