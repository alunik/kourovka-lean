import K2148.Transport

/-!
# Incidence estimate for a polygon with free sides

Send the unused ends of all free sides to one extra vertex.  This vertex
has no balance requirement.  A terminal linked to it could be eliminated
by transporting its exponent to that vertex.  Consequently the potential
on the entire component of that vertex can be set to zero.
-/

noncomputable section
namespace K2148
variable {k : List ℤ} {n B : ℝ} {g : ℕ}

def Network.BalancedAway (net : Network k n B g) (s : net.Node)
    (f : net.Edge → ℤ) (a : Fin k.length → ℤ) : Prop :=
  ∀ v, v ≠ s → diagramDiv net.src net.dst f v +
    (∑ i, diagramMass (net.terminal i) (a i) v) = 0

private theorem Diagram.estimateOff (d : Diagram k n B g) (s : d.Node)
    (hoff : ∀ i, ¬d.Linked (d.terminal i) s) (hn : 0 ≤ n) :
    n * (k.map fun a : ℤ => |(a : ℝ)|).sum ≤
    ∑ v, if v = s then 0 else
      |diagramDiv d.src d.dst d.weight v + diagramTerm k n d.terminal v| := by
  classical
  let p : d.Node → ℝ := fun v => if d.Linked v s then 0 else d.potential v
  have equal {x y : d.Node} (h : d.Linked x y) : p x = p y := by
    have h' : d.Linked x s ↔ d.Linked y s :=
      ⟨fun hxs => d.linked_trans (d.linked_symm h) hxs, fun hys => d.linked_trans h hys⟩
    simp only [p, h', d.potential_equal h]
  have bound (v : d.Node) (r : ℝ) : p v * r ≤ if v = s then 0 else |r| := by
    by_cases hv : v = s
    · subst v
      simp [p, d.linked_refl]
    rw [ite_eq_right hv]
    by_cases h : d.Linked v s
    · simp [p, h, abs_nonneg]
    simpa only [p, ite_eq_right h] using d.potential_le v r
  have mass (x : d.Node) (a : ℝ) :
      ∑ v, p v * diagramMass x a v = p x * a := by
    simp [diagramMass, mul_ite]
  have cancel : ∑ v, p v * diagramDiv d.src d.dst d.weight v = 0 := by
    simp_rw [diagramDiv, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, mass, mass, equal (d.linked_edge e), sub_self]
  have terminals : ∑ v, p v * diagramTerm k n d.terminal v =
      n * (k.map fun a : ℤ => |(a : ℝ)|).sum := by
    simp_rw [diagramTerm, Finset.mul_sum]
    rw [Finset.sum_comm, ← Fin.sum_univ_fun_getElem k (fun a : ℤ => |(a : ℝ)|),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : p (d.terminal i) = d.potential (d.terminal i) := ite_eq_right (hoff i)
    rw [mass, hi, d.terminal_sign, abs_mul, abs_of_nonneg hn]
    rfl
  calc
    _ = ∑ v, p v * (diagramDiv d.src d.dst d.weight v + diagramTerm k n d.terminal v) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, cancel, zero_add, terminals]
    _ ≤ _ := Finset.sum_le_sum fun v _ => bound v _

theorem Network.estimate_away (net : Network k n B g) (s : net.Node)
    (hm : ∀ f a, net.BalancedAway s f a → ∀ i, k.get i + a i ≠ 0) (hn : 0 ≤ n) :
    n * (k.map fun a : ℤ => |(a : ℝ)|).sum ≤
    ∑ v, if v = s then 0 else
      |diagramDiv net.src net.dst net.weight v + diagramTerm k n net.terminal v| := by
  let d : Diagram k n B g := ⟨net, by
    rintro i j hij ⟨f, hf⟩
    have hbal := net.balanced_transfer (i := i) (j := j) hf
    exact hm f _ (fun v _ => hbal v) i (by simp [transfer, Ne.symm hij])⟩
  apply d.estimateOff s _ hn
  intro i hi
  obtain ⟨f, hf⟩ := hi (k.get i)
  let a (t : Fin k.length) := if i = t then -k.get i else 0
  have hbal : net.BalancedAway s f a := by
    intro v hv
    change diagramDiv d.src d.dst f v + (∑ t, diagramMass (d.terminal t) (a t) v) = 0
    rw [hf, Finset.sum_eq_single i]
    · by_cases h : d.terminal i = v <;> simp [diagramMass, Ne.symm hv, h, a]
    · intro t _ h
      simp [a, diagramMass, Ne.symm h]
    · simp
  exact hm f a hbal i (by simp [a])

end K2148
