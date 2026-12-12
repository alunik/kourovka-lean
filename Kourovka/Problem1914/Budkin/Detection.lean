import Budkin.Families
import Budkin.Cycle

namespace Budkin.K

variable {n m : ℕ}

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

@[simp] theorem shift_zero (i : J n) : shift 0 i = i := by simp [shift]
@[simp] theorem weight_zero (c : C) : weight (0 : J n → F) c = 0 := by simp [weight]

def letter (i : J n) : K n := ⟨0,fun r => if r = i then 1 else 0,0,0⟩
def lamp (c : C) : K n := ⟨fun d => if d = c then 1 else 0,0,0,0⟩
def spin (c : C) : K n := ⟨0,0,0,c⟩

theorem wt_letter (i : J n) (c : C) :
    weight (letter i).x c = if i.1 = c then 1 else 0 := by
  rcases i with ⟨a,b⟩
  by_cases h : a = c
  · subst a; simp [weight,letter]
  · simp [weight,letter,h,Ne.symm h]

theorem lamp_pow (c : C) (k : ℕ) :
    (lamp c : K n)^k = ⟨fun d => if d = c then (k : E) else 0,0,0,0⟩ := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ,ih]
    apply K.ext
    · funext d; by_cases h : d = c <;> simp [lamp,h]
    · funext; simp [lamp]
    · funext i j; simp [lamp]
    · simp [lamp]

theorem lamp_pow_eleven (c : C) : (lamp c : K n)^11 = 1 := by
  rw [lamp_pow]
  apply K.ext <;> simp [show (11 : E) = 0 by decide,funext_iff]

theorem lamp_ne (c : C) : (lamp c : K n) ≠ 1 := by
  intro h
  apply (show (1 : E) ≠ 0 by decide)
  have H := congrArg (fun x : K n => x.v c) h
  rw [one_v] at H
  change (if c = c then (1 : E) else 0) = 0 at H
  simp only [↓reduceIte] at H
  exact H

theorem spin_lamp (c : C) : (spin c : K n) * lamp 0 = lamp c * spin c := by
  apply K.ext
  · funext i; simp [spin,lamp,sub_eq_zero]
  · funext; simp [spin,lamp]
  · funext i j; simp [spin,lamp]
  · simp [spin,lamp]

theorem letter_lamp (i : J n) (c : C) :
    letter i * lamp c = (lamp c)^(if i.1 = c then 3 else 1 : ℕ) * letter i := by
  rw [lamp_pow]
  apply K.ext
  · funext d
    rw [mul_v,wt_letter]
    by_cases h : d = c
    · subst d; by_cases h' : i.1 = c <;> simp [letter,lamp,h']
    · simp [letter,lamp,h]
  · funext; simp [letter,lamp]
  · funext r s; simp [letter,lamp]
  · simp [letter,lamp]

theorem letter_comm (i j : J n) (h : adj i j) : letter i * letter j = letter j * letter i := by
  have hr : adj j i := h.symm
  apply K.ext
  · funext; simp [letter]
  · funext; simp [letter,add_comm]
  · funext r s
    by_cases a : r = i <;> by_cases b : s = j <;> by_cases c : r = j <;> by_cases d : s = i <;>
      simp_all [letter]
  · simp [letter]

theorem t_pow (a : K n) (k : ℕ) : (a^k).t = (k : C)*a.t := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ,ih,add_mul]

theorem h_pow (a : K n) (ha : a.t = 0) (k : ℕ) (i j : J n) :
    (pack i j (a^k)).h 0 = ((pack i j a).h 0)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pack_mul,G.mul_h]
    have ht : (pack i j a).t = 0 := ha
    rw [ht,sub_zero,ih,pow_succ']

theorem v_pow (a : K n) (ha : a.t = 0) (hx : a.x = 0) (k : ℕ) (c : C) :
    (a^k).v c = (k : E)*a.v c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_v]; simp [ha,hx,ih,add_mul,add_comm]

theorem letter_pow (i : J n) : letter i ^ 5 = 1 := by
  let a := letter i
  have hc : (a^5).t = 0 := by simp [t_pow,a,letter]
  have hv (k : ℕ) (c : C) : (a^k).v c = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_v,show a.t = 0 from rfl,sub_zero,ih,mul_zero,add_zero]; rfl
  have hh (r s : J n) : (pack r s (a^5)).h 0 = 1 := by
    rw [h_pow a rfl,hpow]
  change a ^ 5 = 1
  apply K.ext
  · funext; exact hv _ _
  · funext r; simpa [pack] using congrArg H.x (hh r r)
  · funext r s; simpa [pack] using congrArg H.z (hh r s)
  · exact hc

theorem lamp_coords (a : K m) (h : a^11 = 1) (hn : a ≠ 1) :
    a.t = 0 ∧ a.x = 0 ∧ ∃ d, a.v d ≠ 0 := by
  have ht : a.t = 0 := by
    have ht' := congrArg K.t h
    rw [t_pow,one_t] at ht'
    exact (mul_eq_zero.mp ht').resolve_left (by decide)
  have hh (r s : J m) : (pack r s a).h 0 = 1 := by
    let y := (pack r s a).h 0
    have h1 : y ^ 11 = 1 := by rw [← h_pow a ht,h]; simp
    rw [show (11:ℕ) = 5 + 5 + 1 by decide,pow_add,pow_add,hpow,one_mul,one_mul,pow_one] at h1
    exact h1
  have hx : a.x = 0 := by
    funext r; simpa [pack] using congrArg H.x (hh r r)
  refine ⟨ht,hx,?_⟩
  by_contra! h0
  apply hn
  apply K.ext
  · exact funext h0
  · exact hx
  · funext r s; simpa [pack] using congrArg H.z (hh r s)
  · exact ht

theorem detected (f : K n →* K m) (hf : f (lamp 0) ≠ 1) : m ≤ n := by
  have ht (i : J n) : (f (letter i)).t = 0 := by
    have h := congrArg K.t (show (f (letter i)) ^ 5 = 1 by rw [← map_pow,letter_pow,map_one])
    rw [t_pow,one_t] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  have hc (c : C) : (f (lamp c)).t = 0 ∧ (f (lamp c)).x = 0 ∧
      ∃ d, (f (lamp c)).v d ≠ 0 := by
    apply lamp_coords
    · rw [← map_pow,lamp_pow_eleven,map_one]
    · intro he
      have hw := congrArg f (spin_lamp (n := n) c)
      rw [map_mul,map_mul,he,one_mul] at hw
      exact hf (mul_left_cancel (hw.trans (mul_one _).symm))
  choose σ hσ using fun c => (hc c).2.2
  apply cycle (fun i => (f (letter i)).x) σ
  · intro i c
    have hh := congrArg (fun a : K m => a.v (σ c)) (congrArg f (letter_lamp i c))
    simp only [map_mul,map_pow,mul_v,t_pow,ht,(hc c).1,sub_zero,mul_zero,
      v_pow _ (hc c).1 (hc c).2.1] at hh
    have hx : ∀ k : ℕ, (f (lamp c) ^ k).x = 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => funext j; simp [pow_succ',ih,(hc c).2.1]
    rw [hx,weight_zero,alpha_zero,one_mul,add_comm _ ((f (letter i)).v (σ c))] at hh
    have hα := mul_right_cancel₀ (hσ c) (add_left_cancel hh)
    apply alpha_inj
    by_cases e : i.1 = c <;> simpa [e,weight] using hα
  · intro i j hij r s hne
    have h := congrArg (fun a : K m => a.z r s) (congrArg f (letter_comm i j hij))
    simp only [map_mul,mul_z,ht,neg_zero,shift_zero,hne,↓reduceIte] at h
    rw [add_comm (f (letter i) |>.z r s) (f (letter j) |>.z r s)] at h
    exact add_left_cancel h

end Budkin.K
