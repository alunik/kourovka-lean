import Roman.MarkerTail

/-!
Move powers through a word by giving it an input height and an output height.
The tracked element is the word with the two endpoint powers cancelled.
The odd sites record the marks made by the shifted letter.
-/

open scoped Pointwise

namespace Roman

namespace Marker

variable {G : Type*} [Group G]

def step (t : G) (M : ℕ) := t ^ (2*M)
def mark (a t : G) (M : ℕ) := t ^ M * a * (t ^ M)⁻¹

def Reads (a t : G) (M : ℕ) (x : G) (p q L : ℤ) (c : ℤ → ℤ) : Prop :=
  Track a t M ((step t M)^p * x * ((step t M)^q)⁻¹) L c

variable {a t x y : G} {M : ℕ} {p q r L D : ℤ} {c d : ℤ → ℤ}

theorem step_pow (t : G) (M : ℕ) (p : ℤ) :
    (step t M)^p = t^((M : ℤ)*(2*p)) := by
  unfold step
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

theorem Reads.move (a t : G) (M : ℕ) (p i : ℤ) :
    Reads a t M ((step t M)^i) p (p+i) 0 (fun _ => 0) := by
  unfold Reads
  rw [← zpow_add, mul_inv_cancel]
  exact Track.one a t M

theorem Reads.moveNat (a t : G) (M : ℕ) (p : ℤ) (i : ℕ) :
    Reads a t M ((step t M)^i) p (p+(i:ℤ)) 0 (fun _ => 0) := by
  simpa only [zpow_natCast] using Reads.move a t M p (i : ℤ)

theorem Reads.even (a t : G) (M : ℕ) (p : ℤ) :
    Reads a t M a p p 1 (point (2*p)) := by
  unfold Reads
  rw [step_pow]
  exact Track.site a t M (2*p)

theorem Reads.odd (a t : G) (M : ℕ) (p : ℤ) :
    Reads a t M (mark a t M) p p 1 (point (2*p+1)) := by
  unfold Reads
  have e : mark a t M = shift t M a := by
    unfold shift
    rw [zpow_natCast]
    rfl
  rw [step_pow, e]
  change Track a t M (shift t (M * (2*p)) (shift t M a)) 1 _
  rw [shift_shift, show (M : ℤ) * (2*p) + M = M * (2*p + 1) by ring]
  exact Track.site a t M (2*p+1)

variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]

theorem Reads.append (hx : Reads a t M x p q L c) (ha : a ∈ A)
    (hy : Reads a t M y q r D d) : Reads a t M (x*y) p r (L+D) (fun i => c i+d i) := by
  unfold Reads at *
  simpa only [mul_assoc, inv_mul_cancel_left] using hx.mul ha hy

theorem Reads.flip (hx : Reads a t M x p q L c) (ha : a ∈ A) :
    Reads a t M x⁻¹ q p L (fun i => -c i) := by
  unfold Reads at *
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using hx.inv ha

theorem read_walk (ha : a ∈ A) (hx : x ∈ walk (step t M) a) (p : ℤ) :
    ∃ k c, Reads a t M x p k 4 c ∧ ∀ j : ℤ, c (2*j+1) = 0 := by
  simp only [walk, Set.mem_mul, Set.mem_range, Set.mem_singleton_iff] at hx
  obtain ⟨_,hx,_,⟨v,rfl⟩,rfl⟩ := hx
  obtain ⟨_,hx,z,hz,rfl⟩ := hx
  subst z
  obtain ⟨_,hx,_,⟨s,rfl⟩,rfl⟩ := hx
  obtain ⟨_,hx,z,hz,rfl⟩ := hx
  subst z
  obtain ⟨_,hx,_,⟨r,rfl⟩,rfl⟩ := hx
  obtain ⟨_,hx,z,hz,rfl⟩ := hx
  subst z
  obtain ⟨_,hx,_,⟨q,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨i,rfl⟩,z,hz,rfl⟩ := hx
  subst z
  have e₁ := (Reads.move a t M p i).append ha (Reads.even a t M (p+i))
  have e₂ := (e₁.append ha (Reads.move a t M _ q)).append ha (Reads.even a t M _)
  have e₃ := (e₂.append ha (Reads.move a t M _ r)).append ha ((Reads.even a t M _).flip ha)
  have e₄ := (e₃.append ha (Reads.move a t M _ s)).append ha ((Reads.even a t M _).flip ha)
  refine ⟨_, _, e₄.append ha (Reads.move a t M _ v), ?_⟩
  intro j
  have he (k : ℤ) : point (2*k) (2*j+1) = 0 := ite_eq_right (by omega)
  simp [he]

/-- At an odd site at or below the input height, only the first mark can occur.
The parameter L bounds the number of letters. -/
def Marks (a t : G) (M : ℕ) (S : Set G) (L b : ℤ) : Prop :=
  ∀ x ∈ S, ∃ l : ℤ, ∀ p : ℤ, ∃ c, Reads a t M x p (p+l) L c ∧
    ∀ j : ℤ, j ≤ p → c (2*j+1) = if j = p then b else 0

theorem left_marks (ha : a ∈ A) (t : G) (M : ℕ) :
    Marks a t M (leftWord (step t M) (mark a t M)) 3 1 := by
  intro x hx
  simp only [leftWord, Set.mem_mul, Set.mem_range, Set.mem_singleton_iff] at hx
  obtain ⟨_,hx,z,hz,rfl⟩ := hx
  subst z
  obtain ⟨_,hx,_,⟨s,rfl⟩,rfl⟩ := hx
  obtain ⟨_,hx,z,hz,rfl⟩ := hx
  subst z
  obtain ⟨_,rfl,_,⟨r,rfl⟩,rfl⟩ := hx
  refine ⟨((r+1 : ℕ) : ℤ) + ((s+1 : ℕ) : ℤ), ?_⟩
  intro p
  rw [← add_assoc]
  have e₁ := (Reads.odd a t M p).append ha (Reads.moveNat a t M _ (r+1))
  have e₂ := (e₁.append ha ((Reads.odd a t M _).flip ha)).append ha
    (Reads.moveNat a t M _ (s+1))
  refine ⟨_, e₂.append ha (Reads.odd a t M _), ?_⟩
  intro j hj
  have hc (k : ℤ) (h : j < k) : point (2*k+1) (2*j+1) = 0 := ite_eq_right (by omega)
  have h₁ := hc (p+((r+1 : ℕ) : ℤ)) (by omega)
  have h₂ := hc (p+((r+1 : ℕ) : ℤ)+((s+1 : ℕ) : ℤ)) (by omega)
  simp only [h₁, h₂, neg_zero, add_zero]
  unfold point
  simp only [show (2*j+1 = 2*p+1) ↔ j = p by omega]

theorem right_marks (ha : a ∈ A) (t : G) (M : ℕ) :
    Marks a t M (rightWord (step t M) (mark a t M)) 1 0 := by
  intro x hx
  simp only [rightWord, Set.mem_mul, Set.mem_range, Set.mem_singleton_iff] at hx
  obtain ⟨_,⟨r,rfl⟩,_,rfl,rfl⟩ := hx
  refine ⟨((r+1 : ℕ) : ℤ), ?_⟩
  intro p
  refine ⟨_, (Reads.moveNat a t M p (r+1)).append ha (Reads.odd a t M _), ?_⟩
  intro j hj
  have e : 2*j+1 ≠ 2*(p+((r+1 : ℕ) : ℤ))+1 := by omega
  simp only [point, ite_eq_right e, zero_add]
  simp

theorem Marks.read_side {S : Set G} {b : ℤ} (hS : Marks a t M S L b)
    (ha : a ∈ A) (hx : x ∈ S * walk (step t M) a * S⁻¹) :
    ∃ k c, Reads a t M x 0 k (L+4+L) c ∧
      ∀ j : ℤ, j ≤ 0 → j ≤ k →
        c (2*j+1) = (if j = 0 then b else 0) + -(if j = k then b else 0) := by
  obtain ⟨_,hxy,z,hz,rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨y,hy,w,hw,rfl⟩ := Set.mem_mul.mp hxy
  obtain ⟨l,hl⟩ := hS y hy
  obtain ⟨r,hr⟩ := hS z⁻¹ (Set.mem_inv.mp hz)
  obtain ⟨c,hc,hco⟩ := hl 0
  obtain ⟨k,d,hd,hdo⟩ := read_walk ha hw (0+l)
  obtain ⟨e,he,heo⟩ := hr (k-r)
  rw [sub_add_cancel] at he
  have hflip := he.flip ha
  rw [inv_inv] at hflip
  refine ⟨k-r, _, (hc.append ha hd).append ha hflip, ?_⟩
  intro j hj hj'
  simp only [hco j hj, hdo j, heo j hj', add_zero]

theorem Reads.same_height (hx : Reads a t M x 0 q L c)
    (hy : Reads a t M x 0 r D d) (ha : a ∈ A)
    (hp : a ∉ Positive a t) (hM : 0 < M) : q = r := by
  unfold Reads at hx hy
  have h : (step t M)^(q-r) ∈ A := by
    rw [zpow_sub]
    simpa only [zpow_zero, one_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      using A.mul_mem (A.inv_mem (hx.mem ha)) (hy.mem ha)
  rw [step_pow] at h
  have he := height_zero ha hp h
  have hn : (M : ℤ) ≠ 0 := by omega
  have hv := (mul_eq_zero.mp he).resolve_left hn
  omega

theorem compare_sites (hx : Reads a t M x 0 q (3+4+3) c)
    (hy : Reads a t M x 0 q (1+4+1) d)
    (ha : a ∈ A) (hp : a ∉ Positive a t) (hM : Spaced a t M)
    (hc : ∀ j : ℤ, j ≤ 0 → j ≤ q →
        c (2*j+1) = (if j = 0 then 1 else 0) + -(if j = q then 1 else 0))
    (hd : ∀ j : ℤ, j ≤ 0 → j ≤ q →
        d (2*j+1) = (if j = 0 then 0 else 0) + -(if j = q then 0 else 0)) :
    q = 0 := by
  unfold Reads at hx hy
  have e := hx.mul ha (hy.inv ha)
  rw [mul_inv_cancel] at e
  rcases lt_trichotomy q 0 with h|h|h
  · have hne := (e.separate (by omega) hM hp (2*q+1)).2
    exact (hne (by simp only [hc q h.le le_rfl, hd q h.le le_rfl]; simp [h.ne])).elim
  · exact h
  · have hne := (e.separate (by omega) hM hp (2*0+1)).1
    exact (hne (by simp only [hc 0 le_rfl h.le, hd 0 le_rfl h.le]; simp [h.ne])).elim

end Marker

open Marker in
theorem marker {G : Type*} [Group G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (a t : G) (ha : a ∈ A)
    (hp : a ∉ Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ t^n * a * (t^n)⁻¹ = x}) :
    ∃ M : ℕ, 0 < M ∧ test (t^(2*M)) a (t^M * a * (t^M)⁻¹) ⊆ (A : Set G) := by
  obtain ⟨M, hM, hsp⟩ := exists_spacing a t
  refine ⟨M, hM, ?_⟩
  rintro x ⟨hl,hr⟩
  obtain ⟨q,c,hx,hc⟩ := (left_marks ha t M).read_side ha hl
  obtain ⟨r,d,hy,hd⟩ := (right_marks ha t M).read_side ha hr
  have he := hx.same_height hy ha hp hM
  subst r
  have hq := compare_sites hx hy ha hp hsp hc hd
  subst q
  unfold Reads at hx
  change x ∈ A
  simpa only [zpow_zero, one_mul, inv_one, mul_one] using hx.mem ha

end Roman
