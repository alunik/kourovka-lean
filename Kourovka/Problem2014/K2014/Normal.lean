import K2014.Tag

namespace K2014
variable {F : Type} [Group F] {s : ℕ → F} {u : Edge → F}

private theorem inv_cm (x y : F) : cm y x = (cm x y)⁻¹ := by unfold cm; group

private theorem cubeR (l : Laws F) (x y : F) : cm x (y ^ 3) = cm x y ^ 3 := by
  rw [inv_cm, l.cube, inv_cm y x, inv_pow]

private theorem comm_of_cm {x y : F} (h : cm x y = 1) : Commute x y := by
  have h' := congrArg (fun t => t * (y * x)) h
  dsimp [cm] at h'
  change x * y = y * x
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] using h'

private theorem cc (l : Laws F) (x y : F) : Commute (x ^ 3) (y ^ 3) := by
  apply comm_of_cm
  rw [l.cube, cubeR l, ← pow_mul]
  exact l.ninth _

private theorem cq (l : Laws F) (x y z : F) : Commute (cm x y) (z ^ 3) := by
  apply comm_of_cm
  rw [cubeR l]
  exact l.exp _ _ _

private theorem relcomm (h : Raw s u) (e f : Edge) : Commute (rel s u e) (rel s u f) := by
  unfold rel
  exact ((cc h.laws _ _).mul_right (cq h.laws _ _ _).symm.inv_right).mul_left
    (((cq h.laws _ _ _).mul_right (h.laws.met _ _ _ _).inv_right).inv_left)

private theorem relcube (h : Raw s u) (e : Edge) : rel s u e ^ 3 = 1 := by
  unfold rel
  rw [((cq h.laws _ _ _).symm.inv_right).mul_pow, inv_pow, ← h.laws.cube, h.cube,
    ← pow_mul, show 3 * 3 = (9 : ℕ) by rfl, h.laws.ninth]
  simp [cm]

private theorem cmprod (x y z : F) (hc : Commute (cm y z) x) :
    cm (x * y) z = cm y z * cm x z := by
  calc
    _ = x * cm y z * x⁻¹ * cm x z := by unfold cm; group
    _ = _ := by rw [← hc.eq, mul_inv_cancel_right]

private theorem cminv (x y : F) (hc : Commute (cm x y) x⁻¹) :
    cm x⁻¹ y = (cm x y)⁻¹ := by
  have p := cmprod x⁻¹ x y hc
  simp only [inv_mul_cancel, show cm (1 : F) y = 1 by simp [cm]] at p
  exact eq_inv_of_mul_eq_one_right p.symm

private theorem cmrel (h : Raw s u) (e : Edge) (x : F) :
    cm (rel s u e) x = (tr (s e.val.1) (s e.val.2) x)⁻¹ * cm (u e) x ^ 3 := by
  unfold rel
  rw [cmprod, h.laws.cube, cminv _ _ (h.laws.cent _ _ _ _)]
  · rfl
  · rw [cminv _ _ (h.laws.cent _ _ _ _)]
    exact (h.laws.cent _ _ _ _).inv_left

private theorem central (h : Raw s u) (e : Edge) (x y : F) :
    Commute (cm (rel s u e) x) y := by
  rw [cmrel h]
  exact (h.laws.cent _ _ _ _).inv_left.mul_left (h.laws.cubeCent _ _ _)

private theorem c_cube (h : Raw s u) (e : Edge) (x : F) :
    (cm (rel s u e) x)^3 = 1 := by
  rw [← h.laws.cube, relcube h]; simp [cm]

theorem term_comm (h : Raw s u) (i j : Tag) : Commute (term s u i) (term s u j) := by
  cases i with
  | r e =>
    cases j with
    | r f => exact relcomm h e f
    | v f k => exact (central h f (s k) _).symm
    | a f g => exact (central h f (u g) _).symm
  | v e k => exact central h e (s k) _
  | a e f => exact central h e (u f) _

theorem term_cube (h : Raw s u) (i : Tag) : term s u i ^ 3 = 1 := by
  cases i with
  | r e => exact relcube h e
  | v e k => exact c_cube h e (s k)
  | a e f => exact c_cube h e (u f)

/-- The normal closure has an abelian generating set consisting of the relators
and their commutators with individual letters. -/
theorem span_rel (h : Raw s u) : Subgroup.normalClosure (Set.range (rel s u)) ≤
    Subgroup.closure (Set.range (term s u)) := by
  let K := Subgroup.closure (Set.range (term s u))
  have mem (i : Tag) : term s u i ∈ K := Subgroup.subset_closure (Set.mem_range_self i)
  have allcm (e : Edge) (g : F) : cm (rel s u e) g ∈ K := by
    have hg : g ∈ Subgroup.closure (Set.range s ∪ Set.range u) := by rw [h.gen]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with (⟨i,rfl⟩ | ⟨f,rfl⟩)
      · exact mem (.v e i)
      · exact mem (.a e f)
    | one => simp [cm]
    | mul a b _ _ ha hb =>
      rw [inv_cm, cmprod a b _ (by rw [inv_cm]; exact (central h e b a).inv_left)]
      exact K.inv_mem (K.mul_mem (by rw [inv_cm]; exact K.inv_mem hb)
        (by rw [inv_cm]; exact K.inv_mem ha))
    | inv a _ ha =>
      rw [inv_cm, cminv a _ (by rw [inv_cm]; exact (central h e a a⁻¹).inv_left), inv_inv,
        inv_cm]
      exact K.inv_mem ha
  have hn : K.Normal := by
    constructor
    intro n hn g
    change n ∈ Subgroup.closure (Set.range (term s u)) at hn
    induction hn using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      cases i with
      | r e =>
        change g * rel s u e * g⁻¹ ∈ K
        rw [show g * rel s u e * g⁻¹ = (cm (rel s u e) g)⁻¹ * rel s u e by unfold cm; group]
        exact K.mul_mem (K.inv_mem (allcm e g)) (mem (.r e))
      | v e i =>
        rw [term, (central h e (s i) g).symm.mul_inv_cancel]
        exact mem (.v e i)
      | a e f =>
        rw [term, (central h e (u f) g).symm.mul_inv_cancel]
        exact mem (.a e f)
    | one => simp
    | mul a b _ _ ha hb =>
      rw [show g * (a * b) * g⁻¹ = g * a * g⁻¹ * (g * b * g⁻¹) by group]
      exact K.mul_mem ha hb
    | inv a _ ha =>
      rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
      exact K.inv_mem ha
  change _ ≤ K
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨e,rfl⟩
  exact mem (.r e)
end K2014
