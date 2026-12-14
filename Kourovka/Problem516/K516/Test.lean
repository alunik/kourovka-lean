import K516.Chain
import K516.Orbit
import K516.Vertices

noncomputable section
namespace K516

theorem WordSequence.pow {G : Type} [Group G] (g : G) {f : ℕ → ℕ}
    (hf : Computable f) : WordSequence fun n => g ^ f n := by
  let c := ((0 : Fin 1),true)
  let r : ℕ → List (Fin 1 × Bool) := fun m => (List.cons c)^[m] []
  have hr : Primrec r :=
    Primrec.nat_iterate (h := fun _ => List.cons c) Primrec.id (Primrec.const [])
      ((Primrec.list_cons.comp (Primrec.const c) Primrec.snd).to₂)
  refine ⟨1,fun _ => g,fun n => r (f n), hr.to_comp.comp hf, fun n => ?_⟩
  dsimp only
  generalize f n = m
  induction m with
  | zero => simp [r]
  | succ m ih =>
    have e : r (m+1) = c :: r m := Function.iterate_succ_apply' _ _ _
    rw [e, pow_succ', List.map_cons,List.prod_cons,← ih]
    rfl

namespace Double
variable (P : Progressions)

abbrev Test := CP (Ambient P) Orbit.Z2

include P in
theorem pair_linear : ComplexLinear Orbit.Z2 := by
  let u : Orbit.Z2 →* D :=
    { toFun := fun z => Multiplicative.ofAdd (z.1.toAdd,z.2.toAdd)
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hu : Function.Injective u := by
    intro a b e
    exact Prod.ext (congrArg (fun d : D => Multiplicative.ofAdd d.toAdd.1) e)
      (congrArg (fun d : D => Multiplicative.ofAdd d.toAdd.2) e)
  let i : Orbit.Z2 →* Ambient P :=
    (Orbit.base (V P)).comp ((SemidirectProduct.inr (φ := act P)).comp u)
  obtain ⟨n,ρ,hρ⟩ := linear_ambient P
  exact ⟨n,ρ.comp i,hρ.comp (SemidirectProduct.inr_injective.comp
    (SemidirectProduct.inr_injective.comp hu))⟩

theorem test_linear : ComplexLinear (Test P) := by
  let _ := countable_ambient P
  exact (linear_ambient P).cp (pair_linear P)

theorem test_fp : Group.IsFinitelyPresented (Test P) := by
  let _ := fp_ambient P
  let _ : Group.IsFinitelyPresented Orbit.Z2 := fp_prod _ _
  infer_instance

theorem test_countable : Countable (Test P) := by
  let _ := countable_ambient P
  infer_instance

abbrev Args := Option (Option (Option (Tag P)))
def test (n : ℕ) : Args P → Test P :=
  Orbit.tuple (V P) (gen P) (b P (code P.τ)) (b P (code (P.N n)))

private def seq (n : ℕ) : ℕ := 2 * P.N n + 1

private theorem seq_comp : Computable (seq P) :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    P.computable) (Computable.const 1)

private theorem power_eq (n : ℕ) : b P (code (P.N n)) = tr P 1 0 ^ seq P n := by
  have h := axes P (code (P.N n)) 0
  rw [zpow_zero,mul_one] at h
  unfold b
  rw [← h, show code (P.N n) = (seq P n : ℤ) by simp [code,seq], zpow_natCast]

private theorem stable_words (w : Ambient P) :
    WordSequence fun n => Orbit.base (V P) (b P (code (P.N n))) * w *
      (Orbit.base (V P) (b P (code (P.N n))))⁻¹ := by
  let t := Orbit.base (V P) (tr P 1 0)
  simp only [power_eq,map_pow,← inv_pow]
  exact ((WordSequence.pow t (seq_comp P)).mul (.const w)).mul
    (WordSequence.pow t⁻¹ (seq_comp P))

theorem test_words (i : Args P) : WordSequence fun n => test P n i := by
  cases i with
  | some i =>
    cases i
    · exact .const (test P 0 (some none))
    · rename_i j
      exact .const (test P 0 (some (some j)))
  | none =>
    let r := CP.right (Ambient P) Orbit.Z2 Orbit.s
    let f := CP.left (Ambient P) Orbit.Z2
    have h (n) : Orbit.e (V P) (b P (code (P.N n))) =
        Orbit.base (V P) (b P (code (P.N n))) * Orbit.e (V P) 1 *
          (Orbit.base (V P) (b P (code (P.N n))))⁻¹ := by
      simpa using Orbit.e_mul (V P) (b P (code (P.N n))) 1
    change WordSequence (fun n => f (Orbit.e _ (b P (code (P.N n)))) * r *
      (f (Orbit.e _ (b P (code (P.N n)))))⁻¹)
    have inv_conj (a b : Ambient P) : (a*b*a⁻¹)⁻¹ = a*b⁻¹*a⁻¹ := by group
    simp only [← map_inv f,h,inv_conj]
    have he := stable_words P (Orbit.e (V P) 1)
    have he' := stable_words P (Orbit.e (V P) 1)⁻¹
    exact ((he.map f).mul (.const r)).mul (he'.map f)
end Double
end K516
