import K345.Limit
import K345.Spread

namespace K345
noncomputable section

def sz : ℕ → ℕ
  | 0 => 2
  | i+1 => sz i + sz i

theorem sz_gt (i : ℕ) : i < sz i := by
  induction i with
  | zero => simp [sz]
  | succ i ih => rw [sz]; omega

abbrev Stage (i : ℕ) := ↥(ut (sz i))

def diagStep (i : ℕ) : Stage i →* Stage (i+1) :=
  ((twice (sz i)).comp (ut (sz i)).subtype).codRestrict (ut (sz (i+1)))
    (fun a => twice_ut a.property)

theorem diagStep_inj (i : ℕ) : Function.Injective (diagStep i) :=
  fun _ _ h => Subtype.ext (twice_inj (sz i) (congrArg Subtype.val h))

abbrev G := UnionG diagStep
abbrev put := incl diagStep
abbrev liftTo := ascend diagStep

theorem advance {i j : ℕ} (h : i ≤ j) {x : Stage i}
    (p : ∀ n, MU n → Prop)
    (hstep : ∀ {n} (y : MU n), p n y → p (n+n) (twice n y)) (hx : p (sz i) x) :
    p (sz j) (liftTo i j h x) := by
  induction j, h using Nat.le_induction with
  | base => simpa [liftTo] using hx
  | succ j hj ih =>
    rw [show liftTo i (j+1) _ x = diagStep j (liftTo i j hj x) from ascend_step diagStep hj x]
    exact hstep _ ih

theorem advance_even {i j : ℕ} (h : i ≤ j) (x : Stage i) :
    EvenM (liftTo i j h x).val ↔ EvenM x.val := by
  induction j, h using Nat.le_induction with
  | base => simp [liftTo]
  | succ j hj ih =>
    rw [show liftTo i (j+1) _ x = diagStep j (liftTo i j hj x) from ascend_step diagStep hj x]
    exact twice_even.trans ih

def isEven (x : G) : Prop := ∃ i, ∃ a : Stage i, EvenM a.val ∧ put i a = x

theorem even_put {i : ℕ} (x : Stage i) : isEven (put i x) ↔ EvenM x.val := by
  refine ⟨?_, fun h => ⟨i,x,h,rfl⟩⟩
  rintro ⟨j,y,hy,he⟩
  let k := max i j
  have hi : i ≤ k := le_max_left _ _
  have hj : j ≤ k := le_max_right _ _
  have heq : liftTo j k hj y = liftTo i k hi x := by
    apply incl_inj diagStep diagStep_inj k
    rw [incl_ascend, incl_ascend]
    exact he
  rw [← advance_even hi x, ← heq, advance_even]
  exact hy

def N : Subgroup G where
  carrier := {x | isEven x}
  one_mem' := ⟨0,1,by simp [EvenM],map_one _⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,a,b,rfl,rfl⟩ := repr_two diagStep x y
    have ha : a.val ∈ ev _ := ⟨a.property,(even_put a).mp hx⟩
    have hb : b.val ∈ ev _ := ⟨b.property,(even_put b).mp hy⟩
    exact ⟨i,a*b,ev_even ((ev _).mul_mem ha hb),map_mul _ _ _⟩
  inv_mem' := by
    rintro _ ⟨i,a,ha,rfl⟩
    have h : a.val ∈ ev _ := ⟨a.property,ha⟩
    exact ⟨i,a⁻¹,ev_even ((ev _).inv_mem h),map_inv _ _⟩

theorem mem_N {i : ℕ} (x : Stage i) : put i x ∈ N ↔ EvenM x.val := even_put x

instance N_normal : N.Normal where
  conj_mem := by
    intro y hy x
    obtain ⟨i,a,b,rfl,rfl⟩ := repr_two diagStep x y
    have hb : b.val ∈ ev _ := ⟨b.property,(mem_N b).mp hy⟩
    exact ⟨i,a*b*a⁻¹,ev_even (ev_conj a.property hb),by simp [put]⟩

end
end K345
