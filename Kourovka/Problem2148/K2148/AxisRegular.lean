import K2148.AxisLine

/-! Repeated conjugates and short forward displacements produce a regular orbit. -/
namespace K2148.Cay.AxisMetric

variable {G : Type} [Group G] {X : Cay G} {D : ℕ}

theorem unbounded_powers (hp : X.Proper) {a : G} (ha : ∀ i : ℤ, a^i = 1 → i = 0)
    (r : ℕ) : ∃ m : ℤ, r < X.d 1 (a^m) := by
  by_contra! h
  let S := {y : G | X.d 1 y ≤ r}
  have : Finite S := (hp 1 r).to_subtype
  let f : ℤ → S := fun i => ⟨a^i, h i⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : a^i = a^j := congrArg Subtype.val he
  exact hij (sub_eq_zero.mp (ha (i-j) (by rw [zpow_sub, heq, mul_inv_cancel])))

theorem moving (ht : X.Thin D) {a y x : G} (hc : Commute a y) (h : X.Between 1 y x) :
    X.d x (a*x) ≤ 3 * X.d 1 a + 2*D := by
  have h₁ := X.tri 1 a (a*x)
  have h₂ := X.tri a 1 (a*x)
  have h₃ := X.tri y (a*y) (a*x)
  have hl : X.d y (a*y) = X.d 1 a := by rw [hc.eq, ← X.left y 1 a, mul_one]
  have hd : X.d a (a*x) = X.d 1 x := by simpa only [mul_one] using X.left a 1 x
  rw [hd] at h₁
  rw [hd, X.symm a 1] at h₂
  rw [hl, X.left] at h₃
  have he := excess_eq X (a*x) 1 y
  rw [X.symm (a*x) 1, X.symm (a*x) y] at he
  have := compare_between ht h (a*x) (r := X.d 1 a) (by omega) (by omega)
  unfold Between at h
  rw [X.symm x y] at h
  omega

theorem colors (hp : X.Proper) (ht : X.Thin D) {a : G}
    (ha : ∀ i : ℤ, a^i = 1 → i = 0) (K : ℕ) :
    ∃ (x y u v : G), x⁻¹*a*x = y⁻¹*a*y ∧ x⁻¹*u = y⁻¹*v ∧ K ≤ X.d x y ∧
      X.d x u = K ∧ X.Between x y u ∧ X.d y v = K ∧ X.Between x v y := by
  classical
  let S := {y : G | X.d 1 y ≤ 3 * X.d 1 a + 2*D}
  let T := {y : G | X.d 1 y ≤ K}
  let : Fintype S := (hp 1 (3 * X.d 1 a + 2*D)).fintype
  let : Fintype T := (hp 1 K).fintype
  let N := Fintype.card (S × T) + 1
  obtain ⟨m,hm⟩ := unbounded_powers hp ha (N*K)
  obtain ⟨p,hp,hp0,hpn⟩ := X.geodesic 1 (a^m)
  have bound (i : Fin N) : i.val*K + K ≤ X.d 1 (a^m) := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right K i.isLt).trans hm.le
  have inS (i : Fin N) : (p (i.val*K))⁻¹ * a * p (i.val*K) ∈ S := by
    have h := hp.between (show i.val*K ≤ X.d 1 (a^m) by have := bound i; omega)
    rw [hp0, hpn] at h
    change X.d 1 _ ≤ _
    rw [← X.left (p (i.val*K)) 1 _, mul_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    exact moving ht ((Commute.refl a).zpow_right m) h
  have inT (i : Fin N) : (p (i.val*K))⁻¹ * p (i.val*K+K) ∈ T := by
    change X.d 1 _ ≤ _
    rw [← X.left (p (i.val*K)) 1 _, mul_one, mul_inv_cancel_left, hp.dist (by omega) (bound i)]
    omega
  let f : Fin N → S × T := fun i => (⟨_,inS i⟩,⟨_,inT i⟩)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨i,j,hij,he⟩ : ∃ i j : Fin N, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  have hij' : i.val*K+K ≤ j.val*K := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right K hij
  have bj := bound j
  have bi := bound i
  have bj' : j.val*K ≤ X.d 1 (a^m) := by omega
  refine ⟨p (i.val*K),p (j.val*K),p (i.val*K+K),p (j.val*K+K),
    congrArg (fun z : S × T => z.1.val) he, congrArg (fun z : S × T => z.2.val) he,
    ?_,?_,?_,?_,?_⟩
  · rw [hp.dist (by omega) bj']; omega
  · rw [hp.dist (by omega) bi]; omega
  · unfold Between
    rw [hp.dist (by omega) bi, hp.dist hij' bj', hp.dist (by omega) bj']; omega
  · rw [hp.dist (by omega) bj]; omega
  · unfold Between
    rw [hp.dist (by omega) bj', hp.dist (by omega) bj, hp.dist (by omega) bj]; omega

theorem excess_left (X : Cay G) (u x a b : G) :
    excess X (u*x) (u*a) (u*b) = excess X x a b := by
  unfold excess
  rw [X.left, X.left, X.left]

theorem period {x t : G} (hl : 4 * err D < X.d x (t*x))
    (he : excess X (t*x) x (t*(t*x)) ≤ err D) :
    Line X D (X.d x (t*x)) (fun i : ℤ => t^i*x) := by
  refine ⟨hl, fun i => ?_, fun i => ?_⟩
  · rw [zpow_add_one, mul_assoc, X.left]
  · have h₁ : t^i * x = t^(i-1) * (t*x) := by
      rw [← mul_assoc, ← zpow_add_one, sub_add_cancel]
    have h₂ : t^(i+1) * x = t^(i-1) * (t*(t*x)) := by
      rw [← mul_assoc, ← zpow_add_one, sub_add_cancel, ← mul_assoc, ← zpow_add_one]
    rw [h₁, h₂, excess_left]
    exact he

theorem regular (hp : X.Proper) (ht : X.Thin D) {a : G}
    (ha : ∀ i : ℤ, a^i = 1 → i = 0) :
    ∃ (t x : G) (L : ℕ), Commute a t ∧ Line X D L (fun i : ℤ => t^i*x) := by
  let K := 4 * err D + 1
  obtain ⟨x,y,u,v,hc,hd,hl,hxu,hxy,hyv,hxv⟩ := colors hp ht ha K
  let t := y * x⁻¹
  have htx : t*x = y := by simp [t]
  have htu : t*u = v := by
    unfold t
    rw [mul_assoc, hd, mul_inv_cancel_left]
  have hat : Commute a t := by
    change a * (y*x⁻¹) = y*x⁻¹*a
    calc
      a * (y*x⁻¹) = y * (y⁻¹*a*y) * x⁻¹ := by group
      _ = y*x⁻¹*a := by rw [← hc]; group
  refine ⟨t,x,_,hat,period ?_ ?_⟩
  · rw [htx]
    exact hl
  rw [htx]
  have h₁ := X.left t u y
  rw [htu] at h₁
  have h₂ := X.left t x y
  rw [htx] at h₂
  have h₃ := excess_eq X y x v
  have h₄ := excess_eq X y (t*y) v
  rw [X.symm y x] at h₃
  rw [X.symm (t*y) v] at h₄
  unfold Between at hxy hxv
  have := product ht y x v (t*y)
  unfold K at *
  omega

end K2148.Cay.AxisMetric
