import K228.FinalChain

namespace K228.Final
universe u

theorem oneN {G : Type u} [Group G] {x : G} (hx : N 1 x) : x = 1 := by
  induction hx with
  | conj g => simp
  | mul _ _ he hf => rw [he, hf, one_mul]

namespace Chain
variable (S : Chain.{u})

/-- Both the element and its entire conjugate-product certificate descend. -/
def Represent (a x : S.Out) : Prop :=
  ∃ (i : ℕ) (b v : S.T i), S.incl i b = a ∧ S.incl i v = x ∧ N b v

theorem pair {a x y : S.Out} (hx : S.Represent a x) (hy : S.Represent a y) :
    ∃ (k : ℕ) (b v w : S.T k), S.incl k b = a ∧ S.incl k v = x ∧
      S.incl k w = y ∧ N b v ∧ N b w := by
  obtain ⟨i, c, r, hc, hr, hcr⟩ := hx
  obtain ⟨j, d, s, hd, hs, hds⟩ := hy
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  have eq : S.link i k hi c = S.link j k hj d := by
    apply S.inj k
    rw [S.incl_link, S.incl_link, hc, hd]
  refine ⟨k, S.link i k hi c, S.link i k hi r, S.link j k hj s,
    (S.incl_link hi c).trans hc, (S.incl_link hi r).trans hr,
    (S.incl_link hj s).trans hs, mapN _ hcr, ?_⟩
  rw [eq]
  exact mapN _ hds

theorem descend {a x : S.Out} (hx : N a x) : S.Represent a x := by
  induction hx with
  | conj g =>
    obtain ⟨i, b, r, hb, hr⟩ := S.joint a g
    exact ⟨i, b, r * b * r⁻¹, hb, by rw [map_mul, map_mul, map_inv, hb, hr], .conj r⟩
  | mul _ _ ihx ihy =>
    obtain ⟨k, b, v, w, hb, hv, hw, hv', hw'⟩ := S.pair ihx ihy
    exact ⟨k, b, v * w, hb, by rw [map_mul, hv, hw], .mul hv' hw'⟩

theorem solve_all (i : ℕ) (a x y : S.T i) (hx : N a x) (hy : N a y) :
    Meets (S.step i x) (S.step i y) := by
  rcases lt_trichotomy 1 a with h | h | h
  · exact S.solve i a x y h hx hy
  · subst a
    rw [oneN hx, oneN hy]
    exact ⟨_, selfN _, selfN _⟩
  · have hi : 1 < a⁻¹ := by simpa using mul_lt_mul_right h a⁻¹
    obtain ⟨z, hu, hv⟩ := S.solve i _ _ _ hi (invN hx) (invN hy)
    exact ⟨z⁻¹, by simpa using invN hu, by simpa using invN hv⟩

theorem intersection (a x y : S.Out) (hx : N a x) (hy : N a y) : Meets x y := by
  obtain ⟨k, b, v, w, _, rfl, rfl, hv, hw⟩ := S.pair (S.descend hx) (S.descend hy)
  obtain ⟨z, hu, ht⟩ := S.solve_all k b v w hv hw
  exact ⟨S.incl (k + 1) z, by simpa only [incl_step] using mapN (S.incl (k+1)) hu,
    by simpa only [incl_step] using mapN (S.incl (k+1)) ht⟩

theorem ownsAnswer : Answer (S.T 0) := by
  let _ := S.order
  let left : MulLeftMono S.Out := ⟨fun g {x y} h => (invRel S.good x y g h).1⟩
  let right : MulRightMono S.Out := ⟨fun g {x y} h => (invRel S.good x y g h).2⟩
  exact ⟨S.Out, inferInstance, S.order, left, right, S.incl 0,
    S.inj 0, S.incl_mono 0, extend S.intersection⟩

end Chain
end K228.Final
