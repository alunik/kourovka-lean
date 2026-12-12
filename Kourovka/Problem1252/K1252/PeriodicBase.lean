import K1252.Perm
import K1252.Real

/-!
Section 2, the periodic label argument. The condition P is imposed only on the
tuple at which the reverse equation is wanted. No closure assumption on P is needed.
This allows iteration on subfamilies of chain permutations.
-/

set_option autoImplicit false
noncomputable section
namespace K1252
open Filter

def ReverseOn {G : Type} [Group G] [Lattice G] (P : G → Prop) : Prop :=
  ∀ {ι : Type} [Finite ι] {T S : ι → Term ι}, Split T S →
    ∀ y : ι → G, (∀ i, P (y i)) → run T (run S y) = y

namespace Periodic
variable {ι κ G : Type}

/-- An increasing bijection of the integers takes consecutive points to
consecutive points. -/
theorem act_succ (x : ℤ) (g : Perm ℤ) : act (x + 1) g = act x g + 1 := by
  have h : act x g < act (x + 1) g := act_lt.mpr (by omega)
  let z := act (act x g + 1) g⁻¹
  have hz : act z g = act x g + 1 := act_cancel' _ _
  have hz' : x < z := (act_lt (g := g)).mp (by rw [hz]; omega)
  have hle : act (x + 1) g ≤ act z g := act_le.mpr (by omega)
  rw [hz] at hle
  omega

theorem act_add (x : ℤ) (g : Perm ℤ) : act x g = x + act 0 g := by
  induction x using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [act_succ, ih]
    omega
  | pred n ih =>
    have he := act_succ (-(n : ℤ) - 1) g
    rw [sub_add_cancel, ih] at he
    omega

def shift (g : Perm ℤ) : Multiplicative ℤ := Multiplicative.ofAdd (act 0 g)

theorem shift_injective : Function.Injective shift := by
  intro g h he
  have he' : act 0 g = act 0 h := congrArg Multiplicative.toAdd he
  exact perm_ext fun z => by rw [act_add z g, act_add z h, he']

theorem shift_mul (g h : Perm ℤ) : shift (g * h) = shift g * shift h := by
  apply Multiplicative.toAdd.injective
  change act (act 0 g) h = act 0 g + act 0 h
  exact act_add _ _

def shiftHom : Perm ℤ →* Multiplicative ℤ where
  toFun := shift
  map_one' := rfl
  map_mul' := shift_mul

theorem shift_eval (x : ι → Perm ℤ) (t : Term ι) :
    shift (t.eval x) = t.eval (shift ∘ x) := by
  induction t with
  | var | one => rfl
  | mul a b ha hb => rw [Term.eval, shift_mul, ha, hb, Term.eval]
  | inv a ha =>
    have he (g : Perm ℤ) : shift g⁻¹ = (shift g)⁻¹ := map_inv shiftHom g
    rw [Term.eval, he, ha, Term.eval]
  | sup a b ha hb =>
    rw [Term.eval, Term.eval, ← ha, ← hb]
    rfl
  | inf a b ha hb =>
    rw [Term.eval, Term.eval, ← ha, ← hb]
    rfl

theorem shift_run (x : ι → Perm ℤ) (T : κ → Term ι) :
    shift ∘ run T x = run T (shift ∘ x) :=
  funext fun i => shift_eval x (T i)

theorem base_reverse [Finite ι] {T S : ι → Term ι} (h : Split T S) (Y : ι → Perm ℤ) :
    run T (run S Y) = Y := by
  have he : shift ∘ run T (run S Y) = shift ∘ Y := by
    rw [shift_run, shift_run, h.int]
  exact funext fun i => shift_injective (congrFun he i)

/- The centred period of radius N has representatives -N,...,N. -/
abbrev Window (N : ℕ) := Fin (2 * N + 1)

def index (N : ℕ) (z : ℤ) : Window N :=
  ⟨((z + N) % (2 * (N : ℤ) + 1)).toNat, by
    have ht : 0 < 2 * (N : ℤ) + 1 := by omega
    have h₁ := Int.emod_nonneg (z + (N : ℤ)) ht.ne'
    have h₂ := Int.emod_lt_of_pos (z + (N : ℤ)) ht
    omega⟩

def centre (N : ℕ) (r : Window N) : ℤ := (r.val : ℤ) - N

theorem index_centre (N : ℕ) (r : Window N) : index N (centre N r) = r := by
  apply Fin.ext
  change (((r.val : ℤ) - N + N) % (2 * (N : ℤ) + 1)).toNat = r.val
  have hr := r.isLt
  rw [sub_add_cancel, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem centre_index (N : ℕ) (z : ℤ) (hz : z.natAbs ≤ N) : centre N (index N z) = z := by
  change ((((z + (N : ℤ)) % (2 * (N : ℤ) + 1)).toNat : ℤ) - N) = z
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem index_add (N : ℕ) {x y : ℤ} (h : index N x = index N y) (z : ℤ) :
    index N (x + z) = index N (y + z) := by
  have hm : 0 < 2 * (N : ℤ) + 1 := by omega
  have hx := Int.emod_nonneg (x + (N : ℤ)) hm.ne'
  have hy := Int.emod_nonneg (y + (N : ℤ)) hm.ne'
  have hh := congrArg Fin.val h
  change ((x + (N : ℤ)) % (2 * (N : ℤ) + 1)).toNat =
    ((y + (N : ℤ)) % (2 * (N : ℤ) + 1)).toNat at hh
  have he : (x + (N : ℤ)) % (2 * (N : ℤ) + 1) = (y + (N : ℤ)) % (2 * (N : ℤ) + 1) :=
    by omega
  apply Fin.ext
  change ((x + z + (N : ℤ)) % (2 * (N : ℤ) + 1)).toNat =
    ((y + z + (N : ℤ)) % (2 * (N : ℤ) + 1)).toNat
  rw [add_right_comm x z, add_right_comm y z, Int.add_emod, he, ← Int.add_emod]

theorem index_act (N : ℕ) {x y : ℤ} (h : index N x = index N y) (g : Perm ℤ) :
    index N (act x g) = index N (act y g) := by
  rw [act_add x g, act_add y g]
  exact index_add N h _

def project (N : ℕ) (e : ℤ × ι) : Window N × ι := (index N e.1, e.2)

def expand (N : ℕ) (a : Window N × ι → G) : ℤ × ι → G := a ∘ project N

def restrict (N : ℕ) (a : ℤ × ι → G) : Window N × ι → G :=
  fun e => a (centre N e.1, e.2)

theorem restrict_expand (N : ℕ) (a : Window N × ι → G) :
    restrict N (expand N a) = a := by
  funext e
  simp only [restrict, expand, Function.comp_apply, project, index_centre]

theorem expand_injective (N : ℕ) : Function.Injective (expand (ι := ι) (G := G) N) :=
  (show Function.LeftInverse (restrict N) (expand (ι := ι) (G := G) N)
    from restrict_expand N).injective

theorem agree_eventually (a : ℤ × ι → G) (e : ℤ × ι) :
    ∀ᶠ N : ℕ in atTop, expand N (restrict N a) e = a e := by
  filter_upwards [eventually_ge_atTop e.1.natAbs] with N hN
  simp only [expand, restrict, Function.comp_apply, project, centre_index N e.1 hN]

/-- Replace an edge index by its residue in the finite window. -/
def reindex (p : ι → κ) : Term ι → Term κ
  | .var i => .var (p i)
  | .one => .one
  | .mul s t => .mul (reindex p s) (reindex p t)
  | .inv s => .inv (reindex p s)
  | .sup s t => .sup (reindex p s) (reindex p t)
  | .inf s t => .inf (reindex p s) (reindex p t)

variable [Group G] [Lattice G]

theorem eval_reindex (p : ι → κ) (t : Term ι) (a : κ → G) :
    (reindex p t).eval a = t.eval (a ∘ p) := by
  induction t <;> simp_all only [reindex, Term.eval, Function.comp_apply]

/-- Each term reads finitely many coordinates. The tail bound may depend on the term. -/
theorem eval_eventually (a : ℕ → ι → G) (b : ι → G)
    (ha : ∀ i, ∀ᶠ N in atTop, a N i = b i) (t : Term ι) :
    ∀ᶠ N in atTop, t.eval (a N) = t.eval b := by
  induction t with
  | var i => exact ha i
  | one => exact Eventually.of_forall fun _ => rfl
  | mul s t hs ht =>
    filter_upwards [hs, ht] with N h₁ h₂
    simp only [Term.eval, h₁, h₂]
  | inv s hs =>
    filter_upwards [hs] with N h₁
    simp only [Term.eval, h₁]
  | sup s t hs ht =>
    filter_upwards [hs, ht] with N h₁ h₂
    simp only [Term.eval, h₁, h₂]
  | inf s t hs ht =>
    filter_upwards [hs, ht] with N h₁ h₂
    simp only [Term.eval, h₁, h₂]

theorem run_eventually (T : κ → Term ι) (a : ℕ → ι → G) (b : ι → G)
    (ha : ∀ i, ∀ᶠ N in atTop, a N i = b i) (j : κ) :
    ∀ᶠ N in atTop, run T (a N) j = run T b j :=
  eval_eventually a b ha (T j)

end Periodic

open Periodic

/-- Allow different finite index types with a common rank. -/
theorem ReverseOn.of_equiv {G ι κ : Type} [Group G] [Lattice G] [Finite ι]
    {P : G → Prop} (hP : ReverseOn P) {T : κ → Term ι} {S : ι → Term κ}
    (h : Split T S) (he : Nonempty (ι ≃ κ)) (y : κ → G) (hy : ∀ i, P (y i)) :
    run T (run S y) = y := by
  obtain ⟨e⟩ := he
  let U := T ∘ e
  let V := fun i => reindex (⇑e.symm) (S i)
  have hv {L : Type} [Group L] [Lattice L] (x : κ → L) :
      run V (x ∘ e) = run S x := by
    funext i
    change (reindex (⇑e.symm) (S i)).eval (x ∘ e) = (S i).eval x
    rw [eval_reindex]
    have eq : (x ∘ e) ∘ e.symm = x := by funext j; simp
    rw [eq]
  have hs : Split U V := by
    intro L _ _ _ _ x
    change run V (run T x ∘ e) = x
    rw [hv, h x]
  have ha := hP hs (y ∘ e) (fun i => hy (e i))
  rw [hv] at ha
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact congrFun ha i

theorem ReverseOn.ints : ReverseOn (fun _ : Multiplicative ℤ => True) := by
  intro ι _ T S h y _
  exact h.int y

theorem ReverseOn.real : ReverseOn (fun _ : Multiplicative ℝ => True) := by
  intro ι _ T S h y _
  exact h.real y

end K1252

