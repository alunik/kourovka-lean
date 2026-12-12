import K2148.Radial
import K2148.MarkedBoundary

/-! Construction of the static polygon certificate from a marking on ordered pairs. -/

noncomputable section
namespace K2148.Marking
open Correction Polygon List

variable {E Q G C D I : Type} {n B : ℝ} {k : List ℤ} {g : ℕ}

private theorem indices {α : Type} (l : List α) {m : ℕ} (h : l.length = m) :
    ∃ a : Fin m → α, List.ofFn a = l := by
  subst m
  exact ⟨l.get, List.ofFn_get l⟩

private theorem complete_tags {R : Type} [Fintype D] [Fintype R] [Fintype I] :
    ends I (Sum.inl : D → D ⊕ R) + (Finset.univ : Finset I).val.map Tag.terminal +
      ends I (Sum.inr : R → D ⊕ R) = totalTags (D ⊕ R) I := by
  unfold totalTags ends
  rw [univ_map_sum (Tag.outEdge : D ⊕ R → Tag (D ⊕ R) I),
    univ_map_sum (Tag.inEdge : D ⊕ R → Tag (D ⊕ R) I)]
  ac_rfl

section Network
variable [Group Q] [Group G] [MulAction G C] [DecidableEq C] [Fintype D]
  {M : Marking G C B} {p : Q →* G} {F : D → ℝ}
  {w : List (RawSide Q G C D (Fin k.length))}
  {rows : List (List (C × Tag D (Fin k.length)))}

/-- Index one row per side, partition occurrences into triangle-coset
nodes, and read their multisets back as incidence data. -/
theorem Sweep.network (sw : Sweep M p F (fun i => n * (k.get i : ℝ)) 1 [] w rows)
    (hw : w.length = 4*g + 3*k.length) (hc : rowTags rows = totalTags D (Fin k.length)) :
    ∃ net : WeightedFan C D k n B g, Incidence net.network p M.d M.δ w := by
  obtain ⟨fr, hfr⟩ := indices rows (sw.size.trans hw)
  have htags : allTags (k := k) (g := g) fr = totalTags D (Fin k.length) := by
    rw [← hc, ← hfr, rowTags, List.map_ofFn, List.sum_ofFn]
    rfl
  have ht := sw.area
  rw [← hfr] at ht
  obtain ⟨net, he⟩ := network_of_rows (n := n) (B := B) (k := k) (g := g) fr F htags
    (fun i => ht (fr i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  refine ⟨net, sw.strip net ?_⟩
  intro l hl
  rw [← hfr, List.mem_ofFn] at hl
  obtain ⟨i, rfl⟩ := hl
  rw [← congrFun he i]
  exact net.localIncidence i

end Network

section Labels
variable [Group E] [Group Q]

private def handleBlock (π : E →* Q) (a : E × E) : List Q :=
  [π a.1, π a.2, (π a.1)⁻¹, (π a.2)⁻¹]

private def holeBlock (π : E →* Q) (u : E) (t : E × ℤ) : List Q :=
  [π t.1, π u ^ t.2, (π t.1)⁻¹]

/-- The projected sides depend on the original letters, independently
of the type used to name the internal edges. -/
def labels (π : E →* Q) (u : E) (L : List (E × E)) (T : List (E × ℤ)) : List Q :=
  L.flatMap (handleBlock π) ++ T.flatMap (holeBlock π u)

theorem labels_length (π : E →* Q) (u : E) (L : List (E × E)) (T : List (E × ℤ)) :
    (labels π u L T).length = 4 * L.length + 3 * T.length := by
  have hl : (L.flatMap (handleBlock π)).length = 4 * L.length := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [flatMap_cons, length_append, ih, length_cons, Nat.mul_succ]
      simp [handleBlock, Nat.add_comm]
  have ht : (T.flatMap (holeBlock π u)).length = 3 * T.length := by
    induction T with
    | nil => simp
    | cons x xs ih =>
      rw [flatMap_cons, length_append, ih, length_cons, Nat.mul_succ]
      simp [holeBlock, Nat.add_comm]
  rw [labels, length_append, hl, ht]

theorem labels_product (π : E →* Q) (u : E) (L : List (E × E)) (T : List (E × ℤ)) :
    (labels π u L T).prod = π (handles L * holes T u) := by
  have hl : (L.flatMap (handleBlock π)).prod = π (handles L) := by
    induction L with
    | nil => simp [handles]
    | cons x xs ih =>
      rw [flatMap_cons, prod_append, ih]
      simp [handleBlock, handles, mul_assoc]
  have ht : (T.flatMap (holeBlock π u)).prod = π (holes T u) := by
    induction T with
    | nil => simp [holes]
    | cons x xs ih =>
      rw [flatMap_cons, prod_append, ih]
      simp [holeBlock, holes, mul_assoc]
  rw [labels, prod_append, hl, ht, map_mul]

variable [Group G] [MulAction G C]

theorem boundary_labels (π : E →* Q) (p : Q →* G) (base : C) (u : E)
    (H : List (Handle E G C D)) (P : List (Hole E G C D I)) (a : I → ℤ) :
    (H.flatMap (Handle.sides I π p) ++ P.flatMap (Hole.sides π p base u a)).map RawSide.label =
      labels π u (H.map Handle.letters) (P.map (Hole.pairData a)) := by
  rw [labels, List.map_append]
  congr 1
  · induction H with
    | nil => rfl
    | cons x xs ih =>
      rw [flatMap_cons, map_append, ih, map_cons, flatMap_cons]
      rfl
  · induction P with
    | nil => rfl
    | cons x xs ih =>
      rw [flatMap_cons, map_append, ih, map_cons, flatMap_cons]
      rfl
end Labels

variable [Group E] [Group Q] [Group G] [MulAction G C] [DecidableEq C]
  {N : Subgroup E} {z u : E} {r : ℤ} {L : List (E × E)} {T : List (E × ℤ)}

/-- Build the entire marked polygon from the ordered weighted lists on
pairs of vertices. Neither the network nor its estimate is a hypothesis. -/
theorem polygon (M : Marking G C B) (π : E →* Q) (p : Q →* G) (base : C) (f : C → Q)
    (onto : Function.Surjective π) (ker : ∀ x, x ∈ N ↔ π x = 1)
    (hz : p (π z) = 1) (he : Equivariant p f) (hbase : f base = π u)
    (hu : ∀ a : G, ∀ j : ℤ, j ≠ 0 →
      M.marks a (a * p (π u ^ j)) = [(a • base, n * (j : ℝ))])
    (hT : ∀ t ∈ T, t.2 ≠ 0) (hrel : (handles L * holes T u)⁻¹ * z ^ r ∈ N) :
    MarkedPolygon N z u r L T n B := by
  let k := T.map Prod.snd
  let A : Fin k.length → ℝ := fun i => n * (k.get i : ℝ)
  have close : p (1 * (labels π u L T).prod) = 1 := by
    have h := (ker _).mp hrel
    rw [map_mul, map_inv, inv_mul_eq_one] at h
    rw [one_mul, labels_product, h, map_zpow, map_zpow, hz, one_zpow]
  obtain ⟨D₀, instD, F₀, boundary⟩ := marked_boundary π p base u L T M hu hT
  obtain ⟨R, instR, FR, diag⟩ := sweep_exists M p 1 (labels π u L T) close
  let D := D₀ ⊕ R
  let F : D → ℝ := Sum.elim F₀ FR
  obtain ⟨H, P, letters, conjugates, terminals, walk, tagsB⟩ :=
    boundary D Sum.inl F (fun _ => rfl)
  let w := H.flatMap (Handle.sides (Fin k.length) π p) ++
    P.flatMap (Hole.sides π p base u k.get)
  have hw : w.map RawSide.label = labels π u L T := by
    unfold w
    rw [boundary_labels, letters, conjugates]
  have hsize : w.length = 4 * L.length + 3 * k.length := by
    have h := congrArg List.length hw
    rw [List.length_map, labels_length] at h
    simpa only [k, List.length_map] using h
  have walk' : Walk M p F A (p 1) w := by rw [map_one]; exact walk
  obtain ⟨r₀, rows, sw, cover⟩ :=
    diag D (Fin k.length) Sum.inr F A (fun _ => rfl) w hw walk'
  have hr : r₀ = [] := by
    have h := sw.forward
    rw [map_one, M.self] at h
    simpa [signed, outgoing] using h
  subst r₀
  have hcover : rowTags rows = totalTags D (Fin k.length) := by
    have hb : boundaryTags w = ends (Fin k.length) (Sum.inl : D₀ → D) +
        (Finset.univ : Finset (Fin k.length)).val.map Tag.terminal := tagsB
    rw [show tags (incoming ([] : List (C × D))) = (0 : Multiset (Tag D (Fin k.length)))
      from rfl, add_zero, hb] at cover
    exact cover.trans complete_tags
  obtain ⟨network, incidence⟩ := Sweep.network (n := n) (k := k) (g := L.length) sw hsize hcover
  exact ⟨{
    Q := Q
    G := G
    C := C
    π := π
    onto := onto
    kernel := ker
    relation := hrel
    p := p
    d := M.d
    δ := M.δ
    base := base
    f := f
    equiv := he
    power := hbase
    net := network.network
    H := H
    P := P
    letters := letters
    conjugates := conjugates
    terminals := terminals
    incidence := incidence }⟩

end K2148.Marking
