import K1012.Base
import K1012.Sections

noncomputable section
open scoped Classical Pointwise

namespace K1012

/- A unary code is convenient for the bounded digits and for the two
   pieces of an unbounded coordinate. Each use consumes its own delimiter. -/
private def unary : ℕ → List Bool
  | 0 => [false]
  | n + 1 => true :: unary n

private theorem unary_length (n : ℕ) : (unary n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary, ih]

private theorem unary_cancel (x y : ℕ) (a b : List Bool)
    (h : unary x ++ a = unary y ++ b) : x = y ∧ a = b := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => simpa [unary] using h
    | succ y => simp [unary] at h
  | succ x ih =>
    cases y with
    | zero => simp [unary] at h
    | succ y =>
      simp only [unary, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg Nat.succ (ih y h).1, (ih y h).2⟩

private theorem digit_cancel {n : ℕ} [NeZero n] (x y : ZMod n) (a b : List Bool)
    (h : unary x.val ++ a = unary y.val ++ b) : x = y ∧ a = b := by
  obtain ⟨hx, ht⟩ := unary_cancel _ _ _ _ h
  exact ⟨ZMod.val_injective _ hx, ht⟩

/-- Concatenate the children's codes in a fixed order, charging a constant
    for each child. The retained suffix makes concatenation unambiguous. -/
private theorem childCode (A : Tower) (i : ℕ) (p' : Price) (k : ℕ)
    (hc : Compress A (i+1) p' k)
    (child : Word A i → Dig A.s i → Word A (i+1)) (s : Finset (Dig A.s i)) :
    ∃ (C : ℕ) (code : Word A i → List Bool),
      (∀ w, k * (code w).length ≤ 2 * (∑ j ∈ s, cost p' (child w j)) + C) ∧
      ∀ w v a b, code w ++ a = code v ++ b →
        (∀ j ∈ s, eval (child w j) = eval (child v j)) ∧ a = b := by
  obtain ⟨B, enc, hb, he⟩ := hc
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => [], ?_, ?_⟩
    · simp
    · simp
  | @insert j s hj ih =>
    obtain ⟨C, code, hb', he'⟩ := ih
    refine ⟨B+C, fun w => enc (child w j) ++ code w, ?_, ?_⟩
    · intro w
      rw [List.length_append, Nat.mul_add, Finset.sum_insert hj, Nat.mul_add]
      have h1 := hb (child w j)
      have h2 := hb' w
      omega
    · intro w v a b h
      simp only [List.append_assoc] at h
      obtain ⟨hj', hrest⟩ := he _ _ _ _ h
      obtain ⟨hs, ht⟩ := he' _ _ _ _ hrest
      refine ⟨?_, ht⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hj'
      · exact hs l hl

theorem push (A : Tower) (i : ℕ) (p p' : Price) (k : ℕ)
    (hd : Decomp A i p p') (hc : Compress A (i+1) p' k) :
    Compress A i p k := by
  obtain ⟨root, child, hcost, hdeterm⟩ := hd
  obtain ⟨C, code, hb, he⟩ := childCode A i p' k hc child Finset.univ
  refine ⟨k * (A.s i + 2) + C + 2, fun w => unary (root w).val ++ code w, ?_, ?_⟩
  · intro w
    rw [List.length_append, unary_length, Nat.mul_add]
    have hdigit := Nat.mul_le_mul_left k (Nat.succ_le_of_lt (ZMod.val_lt (root w)))
    simp only [Nat.succ_eq_add_one] at hdigit
    have hw := hcost w
    have hbw := hb w
    omega
  · intro w v a b h
    simp only [List.append_assoc] at h
    obtain ⟨hr, hrest⟩ := digit_cancel (root w) (root v) _ _ h
    obtain ⟨hj, ht⟩ := he _ _ _ _ hrest
    exact ⟨hdeterm w v hr (fun j => hj j (Finset.mem_univ _)), ht⟩

private def coord (k x : ℕ) : List Bool :=
  unary (x/k) ++ unary (x%k)

private theorem coord_cancel (k x y : ℕ) (a b : List Bool)
    (h : coord k x ++ a = coord k y ++ b) : x = y ∧ a = b := by
  simp only [coord, List.append_assoc] at h
  obtain ⟨hq, hrest⟩ := unary_cancel _ _ _ _ h
  obtain ⟨hr, ht⟩ := unary_cancel _ _ _ _ hrest
  refine ⟨?_, ht⟩
  calc
    x = k * (x/k) + x%k := (Nat.div_add_mod x k).symm
    _ = k * (y/k) + y%k := by rw [hq, hr]
    _ = y := Nat.div_add_mod y k

private theorem coord_bound (k x : ℕ) (hk : 0 < k) :
    k * (coord k x).length ≤ x + k * (k+2) := by
  simp only [coord, List.length_append, unary_length]
  rw [show x/k + 1 + (x%k + 1) = x/k + (x%k + 2) by omega, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_div_le x k)
    (Nat.mul_le_mul_left k (by have := Nat.mod_lt x hk; omega))

variable {A : Tower} {i : ℕ}

private def tokBits (k : ℕ) : Tok A i → List Bool
  | .rot a => false :: unary a.val
  | .dir x y e => true :: (unary e.val ++ coord k x ++ coord k y)

private theorem tok_cancel (k : ℕ) (t u : Tok A i) (a b : List Bool)
    (h : tokBits k t ++ a = tokBits k u ++ b) : t = u ∧ a = b := by
  cases t with
  | rot r =>
    cases u with
    | rot s =>
      simp only [tokBits, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hr, ha⟩ := digit_cancel r s _ _ h
      exact ⟨by rw [hr], ha⟩
    | dir => simp [tokBits] at h
  | dir x y e =>
    cases u with
    | rot => simp [tokBits] at h
    | dir v w f =>
      simp only [tokBits, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨he, hx⟩ := digit_cancel e f _ _ h
      obtain ⟨hx, hy⟩ := coord_cancel k x v _ _ hx
      obtain ⟨hy, ha⟩ := coord_cancel k y w _ _ hy
      exact ⟨by rw [he, hx, hy], ha⟩

private def wordBits (k : ℕ) : Word A i → List Bool
  | [] => [false]
  | t :: w => true :: (tokBits k t ++ wordBits k w)

private theorem word_cancel (k : ℕ) (w v : Word A i) (a b : List Bool)
    (h : wordBits k w ++ a = wordBits k v ++ b) : w = v ∧ a = b := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simpa [wordBits] using h
    | cons => simp [wordBits] at h
  | cons t w ih =>
    cases v with
    | nil => simp [wordBits] at h
    | cons u v =>
      simp only [wordBits, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨ht, hw⟩ := tok_cancel k t u _ _ h
      obtain ⟨hw, ha⟩ := ih v hw
      exact ⟨by rw [ht, hw], ha⟩


/- The two tags and one bounded digit need at most four bits per token.
   The quotients account for its mass, and the rest costs a fixed overhead. -/
private def overhead (k : ℕ) := 2 * (k * (k+2)) + 4*k

private theorem tok_bound (p : Price) (k : ℕ) (hk : 0 < k)
    (hs : A.s i = 0) (hm : ∀ x y, x+y ≤ p x y) (t : Tok A i) :
    k * ((tokBits k t).length + 1) ≤ price p t + overhead k := by
  cases t with
  | rot r =>
    have hr : r.val < 2 := by
      have h := ZMod.val_lt r
      omega
    have hb := Nat.mul_le_mul_left k (show r.val + 1 + 1 + 1 ≤ 4 by omega)
    rw [Nat.mul_comm k 4] at hb
    simp only [tokBits, List.length_cons, unary_length, price, overhead]
    omega
  | dir x y e =>
    have he := Nat.mul_le_mul_left k (show e.val + 1 ≤ 2 from ZMod.val_lt e)
    rw [Nat.mul_comm k 2] at he
    have hx := coord_bound k x hk
    have hy := coord_bound k y hk
    have hxy := hm x y
    simp only [tokBits, List.length_cons, List.length_append, unary_length, price,
      Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_one] at he
    unfold overhead
    omega

private theorem word_bound (p : Price) (k : ℕ) (hk : 0 < k)
    (hs : A.s i = 0) (hm : ∀ x y, x+y ≤ p x y) (w : Word A i) :
    k * (wordBits k w).length ≤ cost p w + overhead k * w.length + k := by
  induction w with
  | nil => simp [wordBits, cost]
  | cons t w ih =>
    have ht := tok_bound p k hk hs hm t
    rw [Nat.mul_add, Nat.mul_one] at ht
    have hw : cost p (t :: w) = price p t + cost p w := by simp [cost]
    simp only [wordBits, List.length_cons, List.length_append, Nat.mul_add,
      Nat.mul_one, hw]
    omega

private theorem dir_bound (p : Price) (T : ℕ) (hT : ∀ x y, T ≤ p x y) (w : Word A i) :
    T * (w.filter (fun t => match t with
      | .dir _ _ _ => true | .rot _ => false)).length ≤ cost p w := by
  induction w with
  | nil => simp [cost]
  | cons t w ih =>
    have hw : cost p (t :: w) = price p t + cost p w := by simp [cost]
    rw [hw]
    cases t with
    | rot r =>
      simp only [List.filter_cons, Bool.false_eq_true, ite_false, price]
      omega
    | dir x y e =>
      have hd := hT x y
      simp only [List.filter_cons, ite_true, List.length_cons, Nat.mul_add, Nat.mul_one, price]
      omega

theorem terminal (k : ℕ) (hk : 0 < k) :
    ∃ T : ℕ, ∀ (A : Tower) (i : ℕ) (p : Price), A.s i = 0 → SubPrice p →
      (∀ x y, x+y ≤ p x y) → (∀ x y, T ≤ p x y) → Compress A i p k := by
  refine ⟨2 * overhead k, ?_⟩
  intro A i p hs hp hm hT
  choose rep he hc hl using normal A i p hp
  refine ⟨overhead k + k, fun w => wordBits k (rep w), ?_, ?_⟩
  · intro w
    have hw := word_bound p k hk hs hm (rep w)
    have hcost := hc w
    have hd := dir_bound p _ hT (rep w)
    have hlen := Nat.mul_le_mul_left (overhead k) (hl w)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (overhead k) 2] at hlen
    have hcharged := hlen.trans (Nat.add_le_add_right hd (overhead k))
    change k * (wordBits k (rep w)).length ≤ 2 * cost p w + (overhead k + k)
    omega
  · intro w v a b h
    obtain ⟨hr, hab⟩ := word_cancel _ _ _ _ _ h
    exact ⟨(he w).symm.trans ((congrArg eval hr).trans (he v)), hab⟩

end K1012
