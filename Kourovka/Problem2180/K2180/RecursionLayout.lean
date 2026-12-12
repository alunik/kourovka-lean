import K2180.RecursionStack

/-! Concrete realization by increasing and reflected real charts.
The internal action is transported through each chart, so a decreasing
choice of coordinates causes no change of sign in the group equation. -/
namespace K2180.Recursion
open Set
noncomputable section
variable {α β : Type*}

namespace Chart

/-- Increasing chart onto any prescribed bounded open interval. -/
def interval (a b : ℝ) (h : a < b) : Chart where
  fn x := (a + b + (b-a) * (orderIsoIooNegOneOne ℝ x : ℝ)) / 2
  sign := .inl (by
    intro x y hxy
    have h₁ : (orderIsoIooNegOneOne ℝ x : ℝ) < (orderIsoIooNegOneOne ℝ y : ℝ) :=
      (orderIsoIooNegOneOne ℝ).strictMono hxy
    exact div_lt_div_of_pos_right (add_lt_add_right
      (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)) _) (by norm_num))
  cont := by
    have h₁ : Continuous (fun x => (orderIsoIooNegOneOne ℝ x : ℝ)) :=
      continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).continuous
    fun_prop

theorem interval_mem (a b : ℝ) (h : a < b) (x : ℝ) :
    interval a b h x ∈ Ioo a b := by
  let y := orderIsoIooNegOneOne ℝ x
  change (a+b+(b-a)*(y:ℝ))/2 ∈ Ioo a b
  have hl := mul_lt_mul_of_pos_left y.property.1 (sub_pos.mpr h)
  have hu := mul_lt_mul_of_pos_left y.property.2 (sub_pos.mpr h)
  constructor <;> linarith

theorem interval_range (a b : ℝ) (h : a < b) :
    range (interval a b h) = Ioo a b := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact interval_mem a b h y
  · rintro ⟨hx,hy⟩
    have hh : 0 < b-a := sub_pos.mpr h
    have hz : (2*x-(a+b))/(b-a) ∈ Ioo (-1:ℝ) 1 :=
      ⟨(lt_div_iff₀ hh).mpr (by linarith),(div_lt_iff₀ hh).mpr (by linarith)⟩
    let z : Ioo (-1:ℝ) 1 := ⟨_,hz⟩
    refine ⟨(orderIsoIooNegOneOne ℝ).symm z,?_⟩
    change (a+b+(b-a)*(orderIsoIooNegOneOne ℝ
      ((orderIsoIooNegOneOne ℝ).symm z) : ℝ))/2 = x
    rw [OrderIso.apply_symm_apply]
    change (a+b+(b-a)*((2*x-(a+b))/(b-a)))/2 = x
    rw [mul_div_cancel₀ _ hh.ne']
    ring

def flip (e : Chart) : Chart := e.comp
  ⟨fun x => -x, .inr (fun _ _ h => neg_lt_neg h), continuous_id.neg⟩

@[simp] theorem flip_apply (e : Chart) (x : ℝ) : e.flip x = e (-x) := rfl

def put (e : Chart) (p : Line) : Line :=
  paste (e := fun _ : Unit => e) (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => p)

@[simp] theorem put_on (e : Chart) (p : Line) (x : ℝ) :
    e.put p (e x) = e (p x) :=
  paste_on (e := fun _ : Unit => e) (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ => p) () x

theorem put_off (e : Chart) (p : Line) {x : ℝ} (hx : x ∉ range e) :
    e.put p x = x := by
  unfold put
  apply paste_off
  rintro ⟨_,a,rfl⟩
  exact hx ⟨a,rfl⟩

end Chart

def layer (S : Line) (b : Chart) (n : ℕ) := (Chart.whole (S ^ n)).comp b

def copies (S : Line) (b : Chart) (c : α → Chart) (a : ℕ × α) :=
  (layer S b a.1).comp (c a.2)

@[simp] theorem layer_zero (S : Line) (b : Chart) (x : ℝ) :
    layer S b 0 x = b x := by simp [layer]

theorem layer_step (S : Line) (b : Chart) (n : ℕ) (x : ℝ) :
    S (layer S b n x) = layer S b (n+1) x := by
  simp only [layer,Chart.comp_apply,Chart.whole_apply,pow_succ']
  rfl

theorem copy_setup {c : α → Chart} {t : β → Chart} {S : Line} {b : Chart}
    (hc : Separated c) (ht : Separated t) (hw : Separated (layer S b))
    (hS : ∀ j x, S (t j x) = t j x) :
    Tower (copies S b c) t S where
  calls := by
    rintro ⟨n,i⟩ ⟨m,j⟩ x y h
    change layer S b n (c i x) = layer S b m (c j y) at h
    have hn := hw h
    subst m
    rw [hc ((layer S b n).inj h)]
  terminals := ht
  apart := by
    rintro ⟨n,i⟩ j x y h
    change layer S b n (c i x) = t j y at h
    have hh := layer_step S b n (c i x)
    rw [h,hS] at hh
    exact Nat.succ_ne_self n (hw (hh.symm.trans h.symm))
  step := fun n i x => layer_step S b n (c i x)
  quiet := hS

/-- The copy in the first strip is exactly the correction on the target
in the prescribed chart. -/
theorem entry_eq {c : α → Chart} {t : β → Chart} {S : Line} {b : Chart}
    (hc : Separated c) (h : Tower (copies S b c) t S) (q : Line) :
    h.entry q = b.put (paste hc (fun _ => q)) := by
  have e₀ (i : α) (x : ℝ) : copies S b c (0,i) x = b (c i x) := by
    exact layer_zero _ _ _
  ext x
  by_cases hx : x ∈ range b
  · obtain ⟨y,rfl⟩ := hx
    rw [Chart.put_on]
    by_cases hy : Hit c y
    · obtain ⟨i,z,rfl⟩ := hy
      rw [paste_on, ← e₀,h.entry_on,e₀]
    rw [paste_off hc _ hy]
    apply h.entry_off
    rintro ⟨i,z,hz⟩
    rw [e₀] at hz
    exact hy ⟨i,z,b.inj hz⟩
  rw [Chart.put_off _ _ hx]
  apply h.entry_off
  rintro ⟨i,z,hz⟩
  exact hx ⟨c i z,(e₀ i z).symm.trans hz⟩

/-- Shift confined to a given box in the parameter interval. -/
def right : Line := OrderIso.addRight (1 : ℝ)

def small : Chart := Chart.interval 0 1 (by norm_num)

def shift (D : Chart) := D.put right

theorem shifted (D : Chart) (n : ℕ) (x : ℝ) :
    layer (shift D) (D.comp small) n x = D (small x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← layer_step, ih, shift, Chart.put_on]
    change D (small x + n + 1) = _
    rw [Nat.cast_succ,add_assoc]

theorem shift_separated (D : Chart) : Separated (layer (shift D) (D.comp small)) := by
  intro n m x y h
  rw [shifted,shifted] at h
  have he := D.inj h
  have hx : 0 < small x ∧ small x < 1 := Chart.interval_mem _ _ _ x
  have hy : 0 < small y ∧ small y < 1 := Chart.interval_mem _ _ _ y
  rcases lt_trichotomy n m with l | eq | g
  · have hn : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    linarith
  · exact eq
  · have hm : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith

theorem make_tower {c : α → Chart} {t : β → Chart} (D : Chart)
    (hc : Separated c) (ht : Separated t) (hd : ∀ j x, t j x ∉ range D) :
    Tower (copies (shift D) (D.comp small) c) t (shift D) :=
  copy_setup hc ht (shift_separated D) (fun j x => D.put_off _ (hd j x))

theorem real_storage {c : α → Chart} {t : β → Chart} (D : Chart)
    (hc : Separated c) (ht : Separated t) (hd : ∀ j x, t j x ∉ range D)
    (p : β → Line) :
    ∃ q : Line, Stored (copies (shift D) (D.comp small) c) t (shift D) p q
      ((D.comp small).put (paste hc (fun _ => q))) := by
  let h := make_tower D hc ht hd
  exact ⟨solve h.toSetup p, by rw [← entry_eq hc h]; exact h.store p⟩

end
end K2180.Recursion
