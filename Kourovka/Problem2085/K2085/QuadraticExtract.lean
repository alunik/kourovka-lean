import K2085.QuadraticAut

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Quadratic
open FreeGroup hiding map_inv map_mul map_one
variable {α : Type}

def Twice (p w : Word α) : Prop := ∀ a, cnt p a + cnt w a = 2

theorem sq_mk (a : α) :
    mk (blockWord (Sum.inl a)) = of a * of a := rfl

theorem comm_mk (a b : α) :
    mk (blockWord (Sum.inr (a,b))) = of a * of b * (of a)⁻¹ * (of b)⁻¹ := rfl

theorem cnt_sq (x : Letter α) (a : α) :
    cnt (blockWord (Sum.inl x.1)) a = cnt [x] a + cnt [x] a := by
  simp [blockWord,cnt_cons]

theorem cnt_comm (x y : Letter α) (a : α) :
    cnt (blockWord (Sum.inr (x.1,y.1))) a = cnt [x] a + cnt [y] a + cnt [x] a + cnt [y] a := by
  simp only [blockWord,cnt_cons,cnt_nil]
  omega

/-- Move a same-sign pair into a new square, leaving the old blocks fixed. -/
theorem square_extract (p u : Word α) (x : Letter α) (v d : Word α)
    (h : Twice p (u ++ [x] ++ v ++ [x] ++ d)) :
    ∃ e : FreeGroup α ≃* FreeGroup α,
      e (mk p * mk (u ++ [x] ++ v ++ [x] ++ d)) =
        mk (p ++ blockWord (Sum.inl x.1)) * mk (u ++ invRev v ++ d) ∧
      Twice (p ++ blockWord (Sum.inl x.1)) (u ++ invRev v ++ d) := by
  have hz := h x.1
  simp only [cnt_app,cnt_self] at hz
  have hp : cnt p x.1 = 0 := by omega
  have hu : cnt u x.1 = 0 := by omega
  have hv : cnt v x.1 = 0 := by omega
  have hd : cnt d x.1 = 0 := by omega
  obtain ⟨e,he,hfix⟩ := substitute x (invRev u) (u ++ invRev v)
    (by rw [cnt_inv,hu]) (by simp only [cnt_app,cnt_inv,hu,hv,Nat.add_zero])
  refine ⟨e,?_,?_⟩
  · simp only [append_mk,sq_mk,map_mul,he,hfix p hp,hfix u hu,hfix v hv,hfix d hd,inverse_mk]
    group
  intro a
  specialize h a
  simp only [cnt_app,cnt_inv,cnt_sq] at h ⊢
  omega

/-- Two crossing inverse pairs give a commutator. There is no gap between
the first two letters when the first repeated name is used. -/
theorem crossing_extract (p u : Word α) (x y : Letter α) (b c d : Word α)
    (hxy : x.1 ≠ y.1)
    (h : Twice p (u ++ [x] ++ [y] ++ b ++ [bar x] ++ c ++ [bar y] ++ d)) :
    ∃ e : FreeGroup α ≃* FreeGroup α,
      e (mk p * mk (u ++ [x] ++ [y] ++ b ++ [bar x] ++ c ++ [bar y] ++ d)) =
        mk (p ++ blockWord (Sum.inr (x.1,y.1))) * mk (u ++ c ++ b ++ d) ∧
      Twice (p ++ blockWord (Sum.inr (x.1,y.1))) (u ++ c ++ b ++ d) := by
  have hx := h x.1
  have hy := h y.1
  simp only [cnt_app,cnt_bar,cnt_self] at hx hy
  have hp : cnt p x.1 = 0 ∧ cnt p y.1 = 0 := by omega
  have hu : cnt u x.1 = 0 ∧ cnt u y.1 = 0 := by omega
  have hb : cnt b x.1 = 0 ∧ cnt b y.1 = 0 := by omega
  have hc : cnt c x.1 = 0 ∧ cnt c y.1 = 0 := by omega
  have hd : cnt d x.1 = 0 ∧ cnt d y.1 = 0 := by omega
  obtain ⟨e,he,efix⟩ := substitute x (invRev u) (u ++ c ++ b)
    (by rw [cnt_inv,hu.1]) (by simp only [cnt_app,hu.1,hc.1,hb.1,Nat.add_zero])
  obtain ⟨f,hf,ffix⟩ := substitute y (invRev (u ++ c ++ b)) (u ++ c)
    (by simp only [cnt_inv,cnt_app,hu.2,hc.2,hb.2,Nat.add_zero])
    (by simp only [cnt_app,hu.2,hc.2,Nat.add_zero])
  let E := e.trans f
  have fix (w : Word α) (hw : cnt w x.1 = 0 ∧ cnt w y.1 = 0) : E (mk w) = mk w := by
    change f (e (mk w)) = _
    rw [efix _ hw.1,ffix _ hw.2]
  have fix_x : f (of x.1) = of x.1 :=
    ffix [(x.1,true)] (by simp [cnt_one,hxy])
  have ex : E (mk [x]) = mk (invRev u) * of x.1 * mk (u ++ c ++ b) := by
    change f (e (mk [x])) = _
    rw [he,map_mul,map_mul,ffix (invRev u) (by rw [cnt_inv,hu.2]),fix_x,
      ffix (u ++ c ++ b) (by simp only [cnt_app,hu.2,hc.2,hb.2,Nat.add_zero])]
  have ey : E (mk [y]) = mk (invRev (u ++ c ++ b)) * of y.1 * mk (u ++ c) := by
    change f (e (mk [y])) = _
    rw [efix [y] (by simp [cnt_one,hxy.symm]),hf]
  refine ⟨E,?_,?_⟩
  · simp only [append_mk,comm_mk,bar_mk,map_mul,map_inv,ex,ey,fix p hp,fix u hu,fix b hb,
      fix c hc,fix d hd,inverse_mk]
    group
  intro a
  specialize h a
  simp only [cnt_app,cnt_bar,cnt_comm] at h ⊢
  omega

end K2085.Quadratic
