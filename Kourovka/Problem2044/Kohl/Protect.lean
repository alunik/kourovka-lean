import Kohl.Val

namespace Kohl
open Tag

/- The protected sets need only be closed under each rule in both directions.
   We do not need to prove that a protected set is connected. -/
namespace Protect

def bit (n : ℕ) : Bool := decide (n % 2 = 1)

private theorem bit_succ (n : ℕ) : bit (n+1) = !bit n := by
  by_cases h : n % 2 = 1
  · have h' : (n+1) % 2 ≠ 1 := by omega
    simp [bit,h,h']
  · have h' : (n+1) % 2 = 1 := by omega
    simp [bit,h,h']

def Label (d k : ℕ) (e : Bool) : Prop :=
  ∃ j : ℕ, k = 2^j * d ∧ e = bit j

private theorem exp_pos {d : ℕ} (hd : ¬ 2 ∣ d) (j : ℕ) : 0 < 2^j*d := by
  have : 0 < d := by omega
  exact Nat.mul_pos (Nat.two_pow_pos _) this

private theorem twice {d : ℕ} (hd : ¬ 2 ∣ d) (a : ℕ) (e : Bool) :
    Label d a e ↔ Label d (2*a) (!e) := by
  constructor
  · rintro ⟨j,rfl,rfl⟩
    refine ⟨j+1,?_,(bit_succ j).symm⟩
    rw [pow_succ]
    ring
  · rintro ⟨j,hj,he⟩
    cases j with
    | zero =>
      rw [pow_zero,one_mul] at hj
      omega
    | succ j =>
      rw [pow_succ',mul_assoc] at hj
      exact ⟨j, by omega, by simpa [bit_succ] using he⟩

def Safe (d : ℕ) : Node → Prop
  | (A e,x) => ∃ a b : ℕ, x = 3^a * 5^b ∧ Label d (a+b) e
  | (C e,x) => ∃ a b : ℕ, x = 3^a * 5^b ∧ Label d (2*a+b) e
  | (B f,y) => ∃ j h : ℕ, 2^h * y = 5^h * (5^(2^j*d) - 1) ∧ f = bit (j+h)
  | (S,_) => False

private theorem pow5_ne3 (b : ℕ) : ¬ 3 ∣ (5:ℤ)^b := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ]; omega

private theorem pow3_ne5 (a : ℕ) : ¬ 5 ∣ (3:ℤ)^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

private theorem pow5_dvd {k : ℕ} (hk : 0 < k) : 5 ∣ (5:ℤ)^k := by
  cases k with
  | zero => omega
  | succ k => exact ⟨5^k, pow_succ' _ _⟩

private theorem mul5_odd {u : ℤ} (hu : ¬ 2 ∣ u) (h : ℕ) : ¬ 2 ∣ (5:ℤ)^h * u := by
  induction h with
  | zero => simpa using hu
  | succ h ih => rw [pow_succ',mul_assoc]; omega

private theorem mul2_ne5 {u : ℤ} (hu : ¬ 5 ∣ u) (h : ℕ) : ¬ 5 ∣ (2:ℤ)^h * u := by
  induction h with
  | zero => simpa using hu
  | succ h ih => rw [pow_succ',mul_assoc]; omega

private theorem strip3 {u : ℤ} {a b : ℕ} (hx : 3*u = 3^a * 5^b) :
    ∃ c : ℕ, a = c+1 ∧ u = 3^c * 5^b := by
  cases a with
  | zero =>
    rw [pow_zero,one_mul] at hx
    exact (pow5_ne3 b ⟨u,hx.symm⟩).elim
  | succ a =>
    rw [pow_succ',mul_assoc] at hx
    exact ⟨a,rfl,by omega⟩

private theorem strip5 {u : ℤ} {a b : ℕ} (hx : 5*u = 3^a * 5^b) :
    ∃ c : ℕ, b = c+1 ∧ u = 3^a * 5^c := by
  cases b with
  | zero =>
    rw [pow_zero,mul_one] at hx
    exact (pow3_ne5 a ⟨u,hx.symm⟩).elim
  | succ b =>
    rw [pow_succ',mul_left_comm] at hx
    exact ⟨b,rfl,by omega⟩

private theorem free3 {x : ℤ} {a b : ℕ} (hn : ¬ 3 ∣ x) (hx : x = 3^a * 5^b) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a =>
    rw [pow_succ',mul_assoc] at hx
    exact (hn ⟨_,hx⟩).elim

private theorem free5 {x : ℤ} {a b : ℕ} (hn : ¬ 5 ∣ x) (hx : x = 3^a * 5^b) : b = 0 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [pow_succ',mul_left_comm] at hx
    exact (hn ⟨_,hx⟩).elim


private theorem active_pow {d : ℕ} (hd : ¬ 2 ∣ d) (j : ℕ) : Active (5^(2^j*d)) := by
  refine ⟨?_,pow5_dvd (exp_pos hd _),pow5_ne3 _⟩
  simpa using mul5_odd (u := 1) (by decide) (2^j*d)

private theorem atA {d : ℕ} {e : Bool} {x : ℤ} (hn : ¬ 3 ∣ x)
    (hp : Safe d (A e,x)) : ∃ j : ℕ, x = 5^(2^j*d) ∧ e = bit j := by
  obtain ⟨a,b,hx,j,hk,he⟩ := hp
  obtain rfl := free3 hn hx
  rw [zero_add] at hk
  exact ⟨j, by simpa [hk] using hx,he⟩

private theorem atB {d : ℕ} {e : Bool} {y : ℤ} (hn : ¬ 5 ∣ y)
    (hp : Safe d (B e,y)) : ∃ j : ℕ, y = 5^(2^j*d)-1 ∧ e = bit j := by
  obtain ⟨j,h,hy,he⟩ := hp
  cases h with
  | zero => exact ⟨j,by simpa using hy,he⟩
  | succ h =>
    rw [pow_succ' (5:ℤ), mul_assoc] at hy
    exact (mul2_ne5 hn _ ⟨_,hy⟩).elim

private theorem oddB {d : ℕ} (hd : ¬ 2 ∣ d) {y : ℤ} (ho : ¬ 2 ∣ y)
    (hp : Safe d (B true,y)) : False := by
  obtain ⟨j,h,hy,he⟩ := hp
  have h5 := pow5_dvd (exp_pos hd j)
  obtain ⟨u,hu,hu'⟩ := decomp ((5:ℤ)^(2^j*d)-1) (by omega)
  rw [lte d j hd] at hu'
  have hv : h = j + 2 := by
    calc
      h = vtwo (5^h * (5^(2^j*d) - 1)) := (vtwo_eq _ y h ho hy.symm).symm
      _ = j + 2 := vtwo_eq _ _ _ (mul5_odd hu h) (by rw [hu']; ring)
  have h0 : (j+h) % 2 ≠ 1 := by omega
  simp [bit,h0] at he

private theorem bmove {d : ℕ} (hd : ¬ 2 ∣ d) (e : Bool) (u : ℤ) :
    Safe d (B e,2*u) ↔ Safe d (B (!e),5*u) := by
  constructor
  · rintro ⟨j,h,hy,he⟩
    refine ⟨j,h+1,?_,?_⟩
    · calc
        2^(h+1)*(5*u) = 5*(2^h*(2*u)) := by rw [pow_succ]; ring
        _ = _ := by rw [hy,pow_succ' (5:ℤ) h,mul_assoc]
    · rw [← Nat.add_assoc, bit_succ, he]
  · rintro ⟨j,h,hy,he⟩
    cases h with
    | zero =>
      simp only [pow_zero,one_mul] at hy
      have := pow5_dvd (exp_pos hd j)
      omega
    | succ h =>
      refine ⟨j,h,?_,?_⟩
      · apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
        calc
          5*(2^h*(2*u)) = 2^(h+1)*(5*u) := by rw [pow_succ]; ring
          _ = _ := by rw [hy,pow_succ' (5:ℤ) h,mul_assoc]
      · rw [← Nat.add_assoc,bit_succ] at he
        simpa using he

private theorem amove (d : ℕ) (e : Bool) (u : ℤ) :
    Safe d (A e,5*u) ↔ Safe d (A e,3*u) := by
  constructor
  · rintro ⟨a,b,hx,hl⟩
    obtain ⟨c,rfl,rfl⟩ := strip5 hx
    exact ⟨a+1,c,by rw [pow_succ',mul_assoc], by rwa [show a+1+c = a+(c+1) by omega]⟩
  · rintro ⟨a,b,hx,hl⟩
    obtain ⟨c,rfl,rfl⟩ := strip3 hx
    exact ⟨c,b+1,by rw [pow_succ',mul_left_comm], by rwa [show c+(b+1) = c+1+b by omega]⟩

private theorem cmove (d : ℕ) (e : Bool) (u : ℤ) :
    Safe d (C e,3*u) ↔ Safe d (C e,25*u) := by
  constructor
  · rintro ⟨a,b,hx,hl⟩
    obtain ⟨c,rfl,rfl⟩ := strip3 hx
    exact ⟨c,b+2, by rw [pow_add]; ring, by rwa [show 2*c+(b+2) = 2*(c+1)+b by omega]⟩
  · rintro ⟨a,b,hx,hl⟩
    rw [show 25*u = 5*(5*u) by ring] at hx
    obtain ⟨c,rfl,hx'⟩ := strip5 hx
    obtain ⟨k,rfl,rfl⟩ := strip5 hx'
    exact ⟨a+1,k,by rw [pow_succ',mul_assoc],by rwa [show 2*(a+1)+k = 2*a+(k+1+1) by omega]⟩

private theorem stable {d : ℕ} (hd : ¬ 2 ∣ d) {p q : Node} (edge : Edge p q) :
    Safe d p ↔ Safe d q := by
  cases edge with
  | sink0 _ | sink1 _ => exact Iff.rfl
  | am e u => exact amove d e u
  | cm e u => exact cmove d e u
  | bm e u => exact bmove hd e u
  | ca e x hn =>
    constructor
    · rintro ⟨a,b,hx,hl⟩
      obtain rfl := free3 hn hx
      exact ⟨0,b,hx,by simpa using hl⟩
    · rintro ⟨a,b,hx,hl⟩
      obtain rfl := free3 hn hx
      exact ⟨0,b,hx,by simpa using hl⟩
  | ac e x hn =>
    constructor
    · rintro ⟨a,b,hx,hl⟩
      obtain rfl := free5 hn hx
      exact ⟨a,0,hx,(twice hd a e).mp hl⟩
    · rintro ⟨a,b,hx,hl⟩
      obtain rfl := free5 hn hx
      exact ⟨a,0,hx,(twice hd a e).mpr hl⟩
  | badA e x hn ha =>
    refine ⟨fun hp => ?_,False.elim⟩
    obtain ⟨j,rfl,_⟩ := atA hn hp
    exact ha (active_pow hd j)
  | test e x ha =>
    constructor
    · intro hp
      obtain ⟨j,rfl,he⟩ := atA ha.2.2 hp
      exact ⟨j,0,by simp,he⟩
    · intro hp
      have hn : ¬ 5 ∣ x-1 := by have := ha.2.1; omega
      obtain ⟨j,hx,he⟩ := atB hn hp
      exact ⟨0,2^j*d,by rw [pow_zero,one_mul]; omega,j,zero_add _,he⟩
  | oddB y ho => exact ⟨oddB hd ho,False.elim⟩
  | badB e y hn ha =>
    refine ⟨fun hp => ?_,False.elim⟩
    obtain ⟨j,rfl,_⟩ := atB hn hp
    exact ha (by rw [sub_add_cancel]; exact active_pow hd j)

theorem invariant {d : ℕ} (hd : ¬ 2 ∣ d) {p q : Node} (h : Conn p q) :
    Safe d p ↔ Safe d q := by
  induction h with
  | rel _ _ h => exact stable hd h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem initial (d : ℕ) : Safe d (A false,5^d) :=
  ⟨0,d,by simp,0,by simp,rfl⟩

theorem unique {d k : ℕ} (hk : ¬ 2 ∣ k) (hp : Safe d (A false,5^k)) : d = k := by
  obtain ⟨j,hx,_⟩ := atA (pow5_ne3 k) hp
  have he : k = 2^j*d := (pow_right_strictMono₀ (by decide : (1:ℤ) < 5)).injective hx
  cases j with
  | zero => simpa using he.symm
  | succ j =>
    rw [pow_succ',mul_assoc] at he
    exact (hk ⟨_,he⟩).elim

end Protect

theorem separate (i j : ℕ)
    (h : Conn (A false, (5:ℤ)^(2*i+1)) (A false, (5:ℤ)^(2*j+1))) : i = j := by
  have hs := (Protect.invariant (d := 2*i+1) (by omega) h).mp (Protect.initial _)
  have he := Protect.unique (by omega) hs
  omega

end Kohl
