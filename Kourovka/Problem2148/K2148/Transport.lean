import K2148.Graph
import K2148.Normal

/-!
# From the polygon correction rule to the numerical estimate

A transfer through a network is a balanced integer flow with a correction at
each terminal.  The correction rule realizes every such transfer by new handle
and conjugator letters, leaving the boundary value unchanged modulo the kernel.
-/

namespace K2148

namespace Network
variable {k : List ℤ} {n B : ℝ} {g : ℕ} (net : Network k n B g)

/-- Internal and terminal corrections sum to zero at each node. -/
def Balanced (f : net.Edge → ℤ) (a : Fin k.length → ℤ) : Prop :=
  ∀ v, diagramDiv net.src net.dst f v +
    (∑ i, diagramMass (net.terminal i) (a i) v) = 0

/-- Move the entire exponent at terminal i to terminal j. -/
def transfer (k : List ℤ) (i j t : Fin k.length) : ℤ :=
  (if i = t then -k.get i else 0) + (if j = t then k.get i else 0)

theorem balanced_transfer {i j : Fin k.length} {f : net.Edge → ℤ}
    (hf : ∀ v, diagramDiv net.src net.dst f v =
      diagramMass (net.terminal i) (k.get i) v - diagramMass (net.terminal j) (k.get i) v) :
    net.Balanced f (transfer k i j) := by
  intro v
  have addMass (x : net.Node) (a b : ℤ) :
      diagramMass x (a + b) v = diagramMass x a v + diagramMass x b v := by
    by_cases h : x = v <;> simp [diagramMass, h]
  have negMass (x : net.Node) (a : ℤ) : diagramMass x (-a) v = -diagramMass x a v := by
    by_cases h : x = v <;> simp [diagramMass, h]
  have single (w : Fin k.length) (a : ℤ) :
      (∑ t, diagramMass (net.terminal t) (if w = t then a else 0) v) =
        diagramMass (net.terminal w) a v := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro t _ h
      simp [diagramMass, Ne.symm h]
    · simp
  simp_rw [transfer, addMass]
  rw [hf, Finset.sum_add_distrib, single, single, negMass, neg_add_eq_sub,
    sub_add_sub_cancel, sub_self]

end Network

variable {E : Type} [Group E]

/-- The correction rule for a marked polygon.  The handle count and the
number of conjugates stay fixed until zero exponents are deleted. -/
def Realizable (N : Subgroup E) (z u : E) (r : ℤ) (L : List (E × E))
    (T : List (E × ℤ)) (n B : ℝ) : Prop :=
  ∃ net : Network (T.map Prod.snd) n B L.length,
    ∀ (f : net.Edge → ℤ) (a : Fin (T.map Prod.snd).length → ℤ), net.Balanced f a →
      ∃ (A : List (E × E)) (S : List (E × ℤ)), A.length = L.length ∧ S.length = T.length ∧
        (handles A * holes S u)⁻¹ * z ^ r ∈ N ∧
        S.map Prod.snd = List.ofFn (fun i => (T.map Prod.snd).get i + a i)

/-- A transfer between distinct terminals would give a zero exponent in a
competing relation of minimal length.  Deletion contradicts minimality. -/
theorem Realizable.estimate {N : Subgroup E} {z u : E} {r : ℤ}
    {L : List (E × E)} {T : List (E × ℤ)} {n B : ℝ}
    (h : Realizable N z u r L T n B) (hm : MinimalHoles N u z r L.length T.length)
    (hn : 0 ≤ n) :
    n * ((T.map Prod.snd).map fun a : ℤ => |(a : ℝ)|).sum ≤
      B * (4 * (L.length : ℝ) + 3 * (T.length : ℝ)) := by
  obtain ⟨net, correct⟩ := h
  let d : Diagram (T.map Prod.snd) n B L.length := ⟨net, by
    intro i j hij flow
    obtain ⟨f, hf⟩ := flow
    obtain ⟨A, S, hA, hS, hrel, hpow⟩ :=
      correct f _ (net.balanced_transfer (i := i) (j := j) hf)
    have hm' : MinimalHoles N u z r A.length S.length := by
      rw [hA, hS]
      exact hm
    have hz : (0 : ℤ) ∈ S.map Prod.snd := by
      rw [hpow]
      apply List.mem_ofFn.mpr
      exact ⟨i, by simp [Network.transfer, Ne.symm hij]⟩
    obtain ⟨w, hw, hw0⟩ := List.mem_map.mp hz
    exact hm'.nonzero hrel w hw hw0⟩
  simpa only [List.length_map] using d.estimate hn

end K2148
