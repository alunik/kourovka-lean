import K544.Equations

/-! A marker in one side of a pair fixes the span from the other side.
This is first checked on the generating groups, then transferred as word equalities. -/
namespace K544

variable {H : Type} [Group H] {i j : ℕ} {x : Word}

theorem span_silent (hH : Allowed H) (hs : Silent H j)
    (f : Word →* (wreath H).G) (hx : x ∈ spanAt j) : f x = 1 := by
  suffices h : spanAt j ≤ f.ker from h hx
  apply (Subgroup.closure_le _).2
  rintro _ ⟨a,w,hw,rfl⟩
  have ha : (wreath H).p (f (a^16)) = 1 := by rw [map_pow, map_pow, hH.exp]
  have hw' : (wreath H).p (f w) = 1 := hs _ ((hw.map f).map _)
  change f (cmt (a^16) w) = 1
  rw [map_cmt, cmt, (wreath H).comm _ _ ha hw', mul_assoc (f w), mul_inv_cancel,
    mul_one, mul_inv_cancel]

theorem span_fixed (n : ℕ) {U : Set Word} (hU : parcel ⊆ U)
    (hx : x ∈ spanAt (2*n+2)) (hb : InBase x)
    {G : Type} [Group G] (hm : Models U G) (f : Word →* G)
    (v : Word) (hv : Hit (2*n+1) v) : f v * f x = f x * f v := by
  rw [← map_mul, ← map_mul]
  refine transfer hU ?_ hm f
  intro H _ hH g
  rw [map_mul, map_mul]
  rcases hH.pair n with h | h
  · exact (wreath H).comm _ _ (h _ ((hv.map g).map _)) (hb H hH g)
  · rw [span_silent hH h g hx, mul_one, one_mul]

theorem base_cube {U : Set Word} (hU : parcel ⊆ U) (hb : InBase x)
    {G : Type} [Group G] (hm : Models U G) (f : Word →* G) : (f x)^3 = 1 := by
  have hw : x^3 ∈ parcel := by
    intro H _ hH g
    rw [map_pow]
    exact (wreath H).cube _ (hb H hH g)
  rw [← map_pow]
  exact hm _ (hU hw) f

variable {G : Type} [Group G] (f : Word →* G)

theorem sweep_eq {a b : Word} (e : f a = f b) (l : List Word) :
    f (sweep l a) = f (sweep l b) := by
  induction l generalizing a b with
  | nil => exact e
  | cons v vs ih =>
    apply ih (a := avg v a) (b := avg v b)
    simp only [avg, map_mul, e]

theorem sweep_fixed (l : List Word) (a : Word) (hc : (f a)^3 = 1)
    (hv : ∀ v ∈ l, f v * f a = f a * f v)
    (hz : f (sweep l a) = 1) : f a = 1 := by
  induction l generalizing a with
  | nil => exact hz
  | cons v vs ih =>
    have he : f (avg v a) = (f a)^2 := by
      rw [avg, map_mul, map_mul, map_mul, map_inv, hv v (by simp),
        mul_assoc (f a) (f v), mul_inv_cancel, mul_one, pow_two]
    have hi : f (avg v a) = 1 := by
      refine ih _ ?_ ?_ hz
      · rw [he, ← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
      · intro w hw
        rw [he]
        exact (Commute.pow_right (show Commute (f w) (f a) from
          hv w (List.mem_cons_of_mem _ hw)) 2)
    rw [he] at hi
    rwa [show 3 = 2 + 1 by rfl, pow_succ, hi, one_mul] at hc

end K544
