import Kourovka1019.Joins

/-! The equivalence in the unrestricted problem. -/
set_option autoImplicit false
universe u
namespace Levchuk
variable {R : Type u} [NonUnitalRing R]

theorem principalOf (h : Radical R) (e : Agreement R) : Principal R := by
  intro x
  exact Set.Subset.antisymm
    (cLeast h ((e _).mpr (dLie x)) (memD x))
    (dLeast ((e _).mp (cNormal x)) (memC x))

theorem mixedOf (e : Agreement R) : Mixed R := by
  intro x y
  have l := plusLie (dLie x) (dLie y)
  have n := (e _).mpr l
  have t := n.2.1 x ⟨x, memD x, 0, (D y).zero_mem, by simp⟩
    y ⟨0, (D x).zero_mem, y, memD y, by simp⟩
  have k := l.2.2.1 _ t _ (l.2.1 _ ⟨x, memD x, y, memD y, rfl⟩)
  rw [show circ x y + -(x+y) = x*y by unfold circ; abel] at k
  exact k

theorem liftOfProduct (h : Radical R) (p : Principal R) {x y : R}
    (m : x + y ∈ prodSet (D y : Set R) (D x : Set R)) :
    ∃ u ∈ D x, ∃ v ∈ D y, x + y = u + (x + y) * u + v := by
  obtain ⟨v, hv, t, ht, hvt⟩ := m
  obtain ⟨w, hw, _⟩ := h t
  have n : CircleNormal (D x : Set R) := p x ▸ cNormal x
  have k : circ (x+y) w = v := by rw [hvt, ca, hw, circ_zero]
  refine ⟨-w, (D x).neg_mem (n.2.2.1 _ ht _ hw), v, hv, ?_⟩
  rw [← k, mul_neg]
  unfold circ
  abel

theorem liftOf (h : Radical R) (e : Agreement R) : LiftTest R := by
  intro x y
  have n := prodNormal h ((e _).mpr (dLie y)) ((e _).mpr (dLie x))
  apply liftOfProduct h (principalOf h e)
  exact ((e _).mp n).2.2.1 x ⟨0, (D y).zero_mem, x, memD x, by simp⟩
    y ⟨y, memD y, 0, (D x).zero_mem, by simp⟩

theorem lieToNormal (p : Principal R) (b : Mixed R) {I : Set R}
    (l : LieSet I) : CircleNormal I := by
  have sub : ∀ x ∈ I, C x ⊆ I := by
    intro x hx
    rw [p x]
    exact dLeast l hx
  refine ⟨l.1, ?_, fun x hx y he => sub _ hx ((cNormal x).2.2.1 x (memC x) y he),
    fun x hx r s e => sub _ hx ((cNormal x).2.2.2 x (memC x) r s e)⟩
  intro x hx y hy
  obtain ⟨u, hu, v, hv, he⟩ := b x y
  unfold circ
  rw [he]
  exact l.2.2.1 _ (l.2.2.1 _ hx _ hy) _ (l.2.2.1 _ (dLeast l hx hu) _ (dLeast l hy hv))

theorem normalToLie (h : Radical R) (p : Principal R) (c : LiftTest R)
    {N : Set R} (n : CircleNormal N) : LieSet N := by
  have sub : ∀ x ∈ N, (D x : Set R) ⊆ N := by
    intro x hx
    rw [← p x]
    exact cLeast h n hx
  refine ⟨n.1, fun x hx => sub _ hx ((D x).neg_mem (memD x)), ?_,
    fun x hx r => sub _ hx ((dLie x).2.2.2 _ (memD x) r)⟩
  intro x hx y hy
  obtain ⟨u, hu, v, hv, he⟩ := c x y
  have eq : circ (x+y) (-u) = v := by
    unfold circ
    rw [mul_neg]
    calc
      _ = x + y - (u + (x + y) * u) := by abel
      _ = v := by rw [sub_eq_iff_eq_add, add_comm v]; exact he
  obtain ⟨w, hw, _⟩ := h (-u)
  have hwN := n.2.2.1 _ (sub _ hx ((D x).neg_mem hu)) w hw
  have k := n.2.1 _ (sub _ hy hv) w hwN
  rwa [← eq, ca, hw, circ_zero] at k

theorem criterion (h : Radical R) :
    Agreement R ↔ Principal R ∧ Mixed R ∧ LiftTest R := by
  constructor
  · exact fun e => ⟨principalOf h e, mixedOf e, liftOf h e⟩
  · rintro ⟨p, b, c⟩ S
    exact ⟨normalToLie h p c, lieToNormal p b⟩

end Levchuk
