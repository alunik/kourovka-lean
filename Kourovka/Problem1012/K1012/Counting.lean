import K1012.Schedule

/-! Turning variable-length, self-delimiting descriptions into ball bounds. -/
noncomputable section
open scoped Classical Pointwise
namespace K1012

private theorem single_word (A : Tower) (g : Perm) (hg : g ∈ alphabet A) :
    ∃ w : Word A 0, eval w = g ∧ cost (floorCost 1) w ≤ 1 := by
  simp only [alphabet, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], by simp [eval,cost]⟩
  · exact ⟨[.rot 1], by simp [eval,letter,cost,price]⟩
  · exact ⟨[.dir 1 0 0], by simp [eval,letter,cost,price,floorCost]⟩
  · exact ⟨[.dir 0 1 0], by simp [eval,letter,cost,price,floorCost]⟩
  · exact ⟨[.dir 0 0 1], by simp [eval,letter,cost,price,floorCost]⟩

private theorem ball_word (A : Tower) (n : ℕ) (g : Perm) (hg : g ∈ alphabet A ^ n) :
    ∃ w : Word A 0, eval w = g ∧ cost (floorCost 1) w ≤ n := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hg
    exact ⟨[], by simp [eval,cost,hg]⟩
  | succ n ih =>
    rw [pow_succ,Finset.mem_mul] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    obtain ⟨w,hw,hc⟩ := ih x hx
    obtain ⟨v,hv,hd⟩ := single_word A y hy
    refine ⟨w ++ v, ?_, ?_⟩
    · simp [eval] at hw hv ⊢
      rw [hw,hv]
    · simpa [cost] using Nat.add_le_add hc hd

theorem upper_of_code (A : Tower) (k : ℕ) (hk : 0 < k)
    (hc : Compress A 0 (floorCost 1) k) :
    ∃ C : ℕ, ∀ n : ℕ, (alphabet A ^ n).card ^ k ≤ 2 ^ (2*n+C) := by
  obtain ⟨C,code,bound,decode⟩ := hc
  refine ⟨C,fun n => ?_⟩
  let B := alphabet A ^ n
  let m := (2*n+C)/k
  choose w hw hw' using (fun g : ↥B => ball_word A n g.val g.property)
  have size (g : ↥B) : (code (w g)).length ≤ m := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.mul_comm]
    exact (bound _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hw' g)) _)
  let pad (g : ↥B) := List.replicate (m - (code (w g)).length) false
  let f (g : ↥B) : List.Vector Bool m := ⟨code (w g) ++ pad g, by
    simp only [pad, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (size g)⟩
  have inj : Function.Injective f := by
    intro a b h
    have d := (decode (w a) (w b) (pad a) (pad b) (congrArg List.Vector.toList h)).1
    exact Subtype.ext ((hw a).symm.trans (d.trans (hw b)))
  have card := Fintype.card_le_of_injective
    ((Equiv.vectorEquivFin Bool m) ∘ f) ((Equiv.vectorEquivFin Bool m).injective.comp inj)
  have hcard : B.card ≤ 2 ^ m := by simpa [Fintype.card_fun] using card
  calc
    _ ≤ (2 ^ m)^k := Nat.pow_le_pow_left hcard k
    _ = 2 ^ (m*k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (2*n+C) := Nat.pow_le_pow_right (by decide)
      (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _)

end K1012
