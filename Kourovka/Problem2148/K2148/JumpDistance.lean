import K2148.SeparatorMetric
import K2148.JumpPattern

/-!
# Distances along long jumps interleaved with double-coset representatives

At the end of every block the current vertex is a nearest point of its
coset from the identity. A large next jump forces traversal of that
coset on the way to every point of the following coset.
-/
namespace K2148.Cay.Jumps

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ} {b c : G}

/-- A shortest representative of a nonidentity double coset. -/
structure Shortest (Y : Cay G) (H : Subgroup G) (c : G) : Prop where
  pos : 0 < Y.d 1 c
  least : ∀ l ∈ H, ∀ r ∈ H, Y.d 1 c ≤ Y.d 1 (l * c * r)

theorem shortest_rep (Y : Cay G) (hb : b ∉ H) :
    ∃ l ∈ H, ∃ r ∈ H, ∃ c, b = l * c * r ∧ Shortest Y H c := by
  let S : Set ℕ := {n | ∃ l ∈ H, ∃ r ∈ H, Y.d 1 (l * b * r) = n}
  have hS : S.Nonempty := ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Nat.sInf_mem hS
  let c := x * b * y
  have he : b = x⁻¹ * c * y⁻¹ := by unfold c; group
  refine ⟨x⁻¹, H.inv_mem hx, y⁻¹, H.inv_mem hy, c, he, ?_, ?_⟩
  · by_contra! h
    have hc : 1 = c := Y.sep (Nat.eq_zero_of_le_zero h)
    apply hb
    rw [he, ← hc]
    exact H.mul_mem (H.mul_mem (H.inv_mem hx) H.one_mem) (H.inv_mem hy)
  · intro l hl r hr
    change Y.d 1 (x * b * y) ≤ _
    rw [hxy]
    exact Nat.sInf_le (s := S) ⟨l*x, H.mul_mem hl hx, y*r, H.mul_mem hy hr,
      by simp [c, mul_assoc]⟩

/-- Every connection between the two translated cosets is at least
as long as the shortest representative. -/
theorem Shortest.between (h : Shortest Y H c) (s : G) {x y : G}
    (hx : At (QuotientGroup.mk s : G ⧸ H) x)
    (hy : At (QuotientGroup.mk (s*c) : G ⧸ H) y) :
    Y.d 1 c ≤ Y.d x y := by
  have h₁ : x⁻¹ * s ∈ H := QuotientGroup.eq.mp hx
  have h₂ : (s*c)⁻¹ * y ∈ H := QuotientGroup.eq.mp hy.symm
  have hle := h.least _ h₁ _ h₂
  rw [show x⁻¹*s*c*((s*c)⁻¹*y) = x⁻¹*y by group] at hle
  simpa only [mul_inv_cancel, mul_one, mul_inv_cancel_left]
    using hle.trans_eq ((Y.left x 1 (x⁻¹*y)).symm)

theorem Shortest.dist_lower (h : Shortest Y H c) (s : G) {y : G}
    (hy : At (QuotientGroup.mk (s*c) : G ⧸ H) y) :
    Y.d 1 c ≤ Y.dist y (QuotientGroup.mk s : G ⧸ H) := by
  obtain ⟨x, hx, he⟩ := Y.nearest y (QuotientGroup.mk s : G ⧸ H)
  rw [← he, Y.symm y x]
  exact h.between s hx hy

theorem Shortest.nearest (h : Shortest Y H c) (s : G) :
    Y.Nearest (s*c) (QuotientGroup.mk s : G ⧸ H) s := by
  refine ⟨rfl, le_antisymm ?_ (Y.dist_le _ rfl)⟩
  rw [Y.symm]
  have hdist : Y.d s (s*c) = Y.d 1 c := by simpa using Y.left s 1 c
  rw [hdist]
  exact h.dist_lower s rfl

/-- The exit of the jump is uniformly close in the original metric to
all projections from the next coset. Otherwise the forced crossing would
require more than one step between two vertices of that coset. -/
theorem Shortest.bound (h : Shortest Y H c) (hs : X.Shortcuts Y H)
    (hf : X.Forced Y H K) (s : G) {x y : G}
    (hy : At (QuotientGroup.mk (s*c) : G ⧸ H) y)
    (hx : Y.Nearest y (QuotientGroup.mk s : G ⧸ H) x) :
    X.d s x ≤ K := by
  by_contra! he
  have hh := (hf _ _ _ _ _ (h.nearest s) hx he).1
  unfold Cross at hh
  have := hs.same (a := s*c) rfl hy
  have := h.dist_lower s hy
  have := h.pos
  omega

/-- An entire block adds exactly one jump and a shortest connection.
Its last vertex is again nearest to the identity in its coset. -/
theorem Shortest.next (h : Shortest Y H c) (hs : X.Shortcuts Y H)
    (hf : X.Forced Y H K) {s u : G} (hu : u ∈ H) (hbig : 2*K < X.d 1 u)
    (hp : Y.Nearest 1 (QuotientGroup.mk s : G ⧸ H) s) :
    Y.d 1 (s*u*c) = Y.d 1 s + (1 + Y.d 1 c) ∧
    Y.Nearest 1 (QuotientGroup.mk (s*u*c) : G ⧸ H) (s*u*c) := by
  let V : G ⧸ H := QuotientGroup.mk (s*u*c)
  have he : (QuotientGroup.mk s : G ⧸ H) = QuotientGroup.mk (s*u) :=
    QuotientGroup.eq.mpr (by simpa)
  rw [he] at hp
  have lower : Y.d 1 s + (1 + Y.d 1 c) ≤ Y.dist 1 V := by
    obtain ⟨y, hy, hdy⟩ := Y.nearest 1 V
    obtain ⟨x, hx⟩ := Y.nearest y (QuotientGroup.mk (s*u) : G ⧸ H)
    have hbound := h.bound hs hf (s*u) hy hx
    have hlarge : K < X.d s x := by
      have := X.tri s x (s*u)
      have := X.symm x (s*u)
      have : X.d s (s*u) = X.d 1 u := by simpa using X.left s 1 u
      omega
    have hc := (hf _ _ _ _ _ hp hx hlarge).1
    unfold Cross at hc
    have := hp.2
    have := h.dist_lower (s*u) hy
    omega
  have upper : Y.d 1 (s*u*c) ≤ Y.d 1 s + (1 + Y.d 1 c) := by
    have := hs.same (a := s) (b := s*u) he rfl
    have := Y.tri 1 s (s*u*c)
    have := Y.tri s (s*u) (s*u*c)
    have : Y.d (s*u) (s*u*c) = Y.d 1 c := by simpa using Y.left (s*u) 1 c
    omega
  have hdist : Y.dist 1 V ≤ Y.d 1 (s*u*c) := Y.dist_le _ rfl
  exact ⟨by omega, rfl, show Y.d 1 (s*u*c) = Y.dist 1 V by omega⟩

end K2148.Cay.Jumps
