import K1252.HollandEscapeBall
import K1252.Approx
import K1252.Descent

/-!
A finite test which passes on all triangular integer models cannot fail at
free points escaping to time zero or to infinity. This supplies the compact
rectangle for the first-crossing argument.
-/

set_option autoImplicit false
noncomputable section
namespace K1252.Path
open Filter Set Topology

private theorem escaping_sequence {Z : Type} {S : Set ((ℝ × ℝ) × Z)}
    (h : ¬ ∃ δ M : ℝ, 0 < δ ∧ ∀ q ∈ S, δ ≤ q.1.1 ∧ q.1.2 ∈ Icc (-M) M) :
    ∃ q : ℕ → (ℝ × ℝ) × Z, (∀ n, q n ∈ S) ∧
      Escaping (fun n => (q n).1.1) (fun n => (q n).1.2) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hc : ∀ n : ℕ, ∃ q ∈ S, q.1.1 < ε n ∨ (n:ℝ) < |q.1.2| := by
    intro n
    by_contra hn
    refine h ⟨ε n,n,by unfold ε; positivity, fun q hq => ?_⟩
    exact ⟨le_of_not_gt fun h' => hn ⟨q,hq,.inl h'⟩,
      abs_le.mp (le_of_not_gt fun h' => hn ⟨q,hq,.inr h'⟩)⟩
  choose q hq he using hc
  refine ⟨q,hq,fun δ hδ R => ?_⟩
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hε.eventually (gt_mem_nhds hδ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)] with n hn hn'
  exact (he n).imp (fun e => lt_trans e hn) (fun e => lt_of_le_of_lt hn' e)

variable {κ : Type} [Finite κ] {L : ℕ} {P : PointTest κ} {d : κ → ℝ → ℝ}

theorem Escaping.passes {t p : ℕ → ℝ} (hs : Escaping t p)
    (hd : ∀ i, Controlled (d i)) (hl : LocalAt L P) (hw : PassTowers P)
    (ht : ∀ n, t n ∈ Ioc (0:ℝ) 1) (hf : ∀ n, FreePoint (path hd (t n)) (p n)) :
    ∃ n, signAt (path hd (t n)) (p n) ∉ failures L P := by
  obtain ⟨φ,ord,hφ,hx⟩ := ordered_subsequence (Diagram.trace (L := L) hd t p)
    (Diagram.injective hd hf)
  have hr := Diagram.ratio (L := L) hd (t := t ∘ φ) (p := p ∘ φ)
    (fun n => ht (φ n)) (fun n => hf (φ n)) (hs.comp hφ)
  obtain ⟨k,f,Y,hf',hy,he⟩ := Approx.realize Diagram.edge
    (fun n => Diagram.trace hd t p (φ n)) hx Diagram.unique hr
  let b := Diagram.base κ L
  refine ⟨φ 0,fun h => ?_⟩
  have hc : ∀ w, wlen w ≤ L → (signAt (path hd (t (φ 0))) (p (φ 0)) w = true ↔
      f b < walk Y (f b) w) := by
    intro w hlen
    let v : Ball κ L := ⟨w,hlen⟩
    have ew : walk Y (f b) w = f v := Diagram.read Y f he v
    have eb : Diagram.trace hd t p (φ 0) b = p (φ 0) := (path_action hd _).one _
    rw [ew,hf'.lt_iff_lt,← (hx 0).lt_iff_lt,eb]
    rw [signAt,decide_eq_true_eq]
    rfl
  exact (mem_failures_iff hl Y (f b) hc).mp h (hw k Y hy (f b))

theorem escape_bound (hd : ∀ i, Controlled (d i)) (hl : LocalAt L P) (hw : PassTowers P) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ q ∈ failed (tagged (path hd)) (failures L P),
      δ ≤ q.1.1 ∧ q.1.2 ∈ Icc (-M) M := by
  by_contra hn
  obtain ⟨q,hq,hs⟩ := escaping_sequence hn
  obtain ⟨n,hpass⟩ := hs.passes hd hl hw (fun n => ⟨(hq n).1,(hq n).2.1⟩)
    (fun n => (hq n).2.2.1.1)
  apply hpass
  rw [(hq n).2.2.1.2]
  exact (hq n).2.2.2

end K1252.Path

#print axioms K1252.Path.escape_bound
