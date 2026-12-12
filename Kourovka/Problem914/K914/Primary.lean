import K914.Local

/-! # Primary projections for finite-order elements

The π-component is defined in the ambient group as a power of the element.
Its uniqueness makes it compatible with arbitrary homomorphisms. -/

set_option autoImplicit false

namespace K914
universe u v

variable {G : Type u} [Group G] {F : Type v} [Group F]
variable {π σ : Set ℕ} {x y : G} {A : Subgroup G}

theorem PiElem.mono (h : PiElem π x) (hsub : π ⊆ σ) : PiElem σ x :=
  ⟨h.1, fun p hp hd => hsub (h.2 p hp hd)⟩

theorem PiElem.inv (h : PiElem π x) : PiElem π x⁻¹ :=
  ⟨h.1.inv, fun p hp hd => h.2 p hp (by rwa [orderOf_inv] at hd)⟩

theorem PiElem.mul (hx : PiElem π x) (hy : PiElem π y) (hc : Commute x y) :
    PiElem π (x * y) := by
  refine ⟨hc.isOfFinOrder_mul hx.1 hy.1, ?_⟩
  intro p hp hd
  exact (hp.dvd_mul.mp (hd.trans hc.orderOf_mul_dvd_mul_orderOf)).elim
    (hx.2 p hp) (hy.2 p hp)

theorem PiElem.pow (hx : PiElem π x) (n : ℕ) : PiElem π (x ^ n) := by
  have hd : orderOf (x ^ n) ∣ orderOf x := orderOf_pow_dvd _
  exact ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hx.1.orderOf_pos),
    fun p hp h => hx.2 p hp (h.trans hd)⟩

theorem PiElem.coprime {z : F} (hx : PiElem π x) (hz : PiElem σ z)
    (hd : Disjoint π σ) : Nat.Coprime (orderOf x) (orderOf z) := by
  apply Nat.coprime_of_dvd
  intro p hp hx' hz'
  exact Set.disjoint_left.mp hd (hx.2 p hp hx') (hz.2 p hp hz')

theorem PiElem.eq_one_of_disjoint (hx : PiElem π x) (hy : PiElem σ x)
    (hd : Disjoint π σ) : x = 1 := by
  apply orderOf_eq_one_iff.mp
  by_contra hne
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd hne
  exact Set.disjoint_left.mp hd (hx.2 p hp hdiv) (hy.2 p hp hdiv)

theorem piElem_singleton_iff (p : ℕ) [hp : Fact p.Prime] (x : G) :
    PiElem {p} x ↔ ∃ k : ℕ, orderOf x = p ^ k := by
  constructor
  · intro h
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd h.1.orderOf_pos.ne'
      (fun {q} hq hdiv => h.2 q hq hdiv)⟩
  · rintro ⟨k, he⟩
    refine ⟨orderOf_pos_iff.mp (he.symm ▸ pow_pos hp.out.pos k), ?_⟩
    intro q hq hdiv
    rw [he] at hdiv
    exact (Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow hdiv)

theorem localPi_singleton_iff (p : ℕ) [Fact p.Prime] (H : Subgroup G) :
    LocalPi {p} H ↔ ∀ s : Set G, s.Finite → s ⊆ H →
      Finite (Subgroup.closure s) ∧ IsPGroup p (Subgroup.closure s) := by
  constructor
  · intro h s hs hsub
    obtain ⟨hfin, he⟩ := h s hs hsub
    refine ⟨hfin, IsPGroup.iff_orderOf.mpr (fun a => ?_)⟩
    exact (piElem_singleton_iff p a).mp
      (PiElem.of_map (Subgroup.closure s).subtype (Subgroup.closure s).subtype_injective
        (he a a.property))
  · intro h s hs hsub
    obtain ⟨hfin, he⟩ := h s hs hsub
    refine ⟨hfin, fun a ha => ?_⟩
    exact ((piElem_singleton_iff p (⟨a, ha⟩ : Subgroup.closure s)).mpr
      (IsPGroup.iff_orderOf.mp he _)).map (Subgroup.closure s).subtype

theorem LocalPi.not_dvd_card (h : LocalPi π A) [Finite A]
    {p : ℕ} (hp : p.Prime) (hnot : p ∉ π) : ¬ p ∣ Nat.card A := by
  intro hd
  obtain ⟨a, he⟩ := exists_prime_orderOf_dvd_card' p (hp := ⟨hp⟩) hd
  exact hnot ((h.top.elem (Subgroup.mem_top a)).2 p hp (he.symm ▸ dvd_refl _))

/-- The subgroup of π-elements in an abelian subgroup of a possibly nonabelian group. -/
def parts (A : Subgroup G) (π : Set ℕ) (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y) :
    Subgroup G where
  carrier := {x | x ∈ A ∧ PiElem π x}
  one_mem' := ⟨A.one_mem, piElem_one π G⟩
  inv_mem' := fun hx => ⟨A.inv_mem hx.1, hx.2.inv⟩
  mul_mem' := fun hx hy => ⟨A.mul_mem hx.1 hy.1, hx.2.mul hy.2 (hA _ hx.1 _ hy.1)⟩

@[simp] theorem mem_parts {hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y} :
    x ∈ parts A π hA ↔ x ∈ A ∧ PiElem π x := Iff.rfl

theorem parts_le (A : Subgroup G) (π : Set ℕ) (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y) :
    parts A π hA ≤ A := fun _ hx => hx.1

instance parts_isMulCommutative (A : Subgroup G) (π : Set ℕ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y) : IsMulCommutative (parts A π hA) :=
  IsMulCommutative.of_setLike_mul_comm fun _ hx _ hy => (hA _ hx.1 _ hy.1).eq

theorem localPi_parts (A : Subgroup G) (π : Set ℕ) (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y) :
    LocalPi π (parts A π hA) :=
  localPi_of_isMulCommutative _ fun _ hx => hx.2

private def Supported (π : Set ℕ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π

private theorem supported_one (π : Set ℕ) : Supported π 1 :=
  fun _ hp hd => (hp.ne_one (Nat.dvd_one.mp hd)).elim

private theorem Supported.mul {m n : ℕ} (hm : Supported π m) (hn : Supported π n) :
    Supported π (m * n) :=
  fun p hp hd => (hp.dvd_mul.mp hd).elim (hm p hp) (hn p hp)

private theorem split_nat (π : Set ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℕ, a * b = n ∧ Supported π a ∧ Supported πᶜ b := by
  induction n using Nat.recOnMul with
  | zero => exact (lt_irrefl _ hn).elim
  | one => exact ⟨1, 1, one_mul _, supported_one _, supported_one _⟩
  | prime p hp =>
    by_cases h : p ∈ π
    · exact ⟨p, 1, mul_one _, fun q hq hd =>
        ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm ▸ h, supported_one _⟩
    · exact ⟨1, p, one_mul _, supported_one _, fun q hq hd =>
        ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm ▸ h⟩
  | mul a b ha hb =>
    have ha' : 0 < a := Nat.pos_of_mul_pos_right hn
    have hb' : 0 < b := Nat.pos_of_mul_pos_left hn
    obtain ⟨a₁, a₂, rfl, h₁, h₂⟩ := ha ha'
    obtain ⟨b₁, b₂, rfl, h₃, h₄⟩ := hb hb'
    exact ⟨a₁ * b₁, a₂ * b₂, mul_mul_mul_comm _ _ _ _, h₁.mul h₃, h₂.mul h₄⟩

private theorem exists_primary (π : Set ℕ) (hx : IsOfFinOrder x) :
    ∃ n : ℕ, PiElem π (x ^ n) ∧ PiElem πᶜ ((x ^ n)⁻¹ * x) := by
  obtain ⟨a, b, he, ha, hb⟩ := split_nat π hx.orderOf_pos
  have hpos : 0 < a * b := he.symm ▸ hx.orderOf_pos
  have ha' : 0 < a := Nat.pos_of_mul_pos_right hpos
  have hb' : 0 < b := Nat.pos_of_mul_pos_left hpos
  have ho : orderOf (x ^ b) ∣ a := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, Nat.mul_comm b, he, pow_orderOf_eq_one])
  have hco : Nat.Coprime b (orderOf (x ^ b)) := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpa
    exact hb p hp hpb (ha p hp (hpa.trans ho))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hco
  refine ⟨b * m, ?_, ?_⟩
  · rw [pow_mul]
    exact PiElem.pow ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos ho ha'),
      fun p hp hd => ha p hp (hd.trans ho)⟩ m
  · have heq : ((x ^ (b * m))⁻¹ * x) ^ b = 1 := by
      rw [((Commute.refl x).pow_left (b * m)).inv_left.mul_pow, inv_pow, pow_mul,
        pow_right_comm (x ^ b) m b, hm, inv_mul_cancel]
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb', heq⟩,
      fun p hp hd => hb p hp (hd.trans (orderOf_dvd_of_pow_eq_one heq))⟩

/-- The π-component of a finite-order element, extended by one on elements of infinite order. -/
noncomputable def primary (π : Set ℕ) (x : G) : G := by
  classical
  exact x ^ (if h : IsOfFinOrder x then (exists_primary π h).choose else 0)

theorem primary_pow (π : Set ℕ) (x : G) : ∃ n : ℕ, primary π x = x ^ n := by
  unfold primary
  exact ⟨_, rfl⟩

theorem primary_mem (π : Set ℕ) (hx : x ∈ A) : primary π x ∈ A := by
  obtain ⟨n, he⟩ := primary_pow π x
  rw [he]
  exact A.pow_mem hx n

theorem primary_spec (π : Set ℕ) (hx : IsOfFinOrder x) :
    PiElem π (primary π x) ∧ PiElem πᶜ ((primary π x)⁻¹ * x) := by
  unfold primary
  rw [dite_eq_left hx]
  exact (exists_primary π hx).choose_spec

theorem primary_piElem (π : Set ℕ) (x : G) : PiElem π (primary π x) := by
  by_cases h : IsOfFinOrder x
  · exact (primary_spec π h).1
  · unfold primary
    rw [dite_eq_right h, pow_zero]
    exact piElem_one π G

theorem primary_piElem_of_subset (π : Set ℕ) (hx : PiElem σ x) :
    PiElem (π ∩ σ) (primary π x) := by
  have h := primary_piElem π x
  obtain ⟨n, he⟩ := primary_pow π x
  rw [he] at h ⊢
  exact ⟨h.1, fun p hp hd => ⟨h.2 p hp hd, (hx.pow n).2 p hp hd⟩⟩

theorem commute_primary_left (π : Set ℕ) (h : Commute x y) : Commute (primary π x) y := by
  obtain ⟨n, he⟩ := primary_pow π x
  rw [he]
  exact h.pow_left n

theorem commute_primary (π σ : Set ℕ) (h : Commute x y) : Commute (primary π x) (primary σ y) :=
  (commute_primary_left σ (commute_primary_left π h).symm).symm

theorem primary_eq_of_mul (hx : PiElem π x) (hy : PiElem σ y) (hd : Disjoint π σ)
    (hc : Commute x y) : primary π (x * y) = x := by
  obtain ⟨ha, hb⟩ := primary_spec π (hc.isOfFinOrder_mul hx.1 hy.1)
  have hax := commute_primary_left π ((Commute.refl x).mul_left hc.symm)
  have hay := commute_primary_left π (hc.mul_left (Commute.refl y))
  have hu := ha.inv.mul hx hax.inv_left
  rw [← mul_assoc] at hb
  have hc' := ((hay.inv_left.mul_left hc).mul_left (Commute.refl y)).inv_right
  have hyv : PiElem πᶜ y := hy.mono (fun _ hm hv => Set.disjoint_left.mp hd hv hm)
  have hv := hb.mul hyv.inv hc'
  rw [mul_inv_cancel_right] at hv
  exact inv_mul_eq_one.mp (hu.eq_one_of_disjoint hv disjoint_compl_right)

theorem PiElem.primary_eq_self (hx : PiElem π x) : primary π x = x := by
  simpa only [mul_one] using primary_eq_of_mul hx (piElem_one πᶜ G)
    disjoint_compl_right (Commute.one_right x)

theorem PiElem.primary_eq_one (hx : PiElem π x) (hd : Disjoint π σ) : primary σ x = 1 := by
  simpa only [one_mul] using primary_eq_of_mul (piElem_one σ G) hx hd.symm (Commute.one_left x)

theorem primary_mul_compl (π : Set ℕ) (hx : IsOfFinOrder x) :
    primary π x * primary πᶜ x = x := by
  obtain ⟨ha, hb⟩ := primary_spec π hx
  have hc := ((Commute.refl (primary π x)).inv_left).mul_left
    (commute_primary_left π (Commute.refl x)).symm
  have he := primary_eq_of_mul hb ha disjoint_compl_left hc
  rw [hc.eq, mul_inv_cancel_left] at he
  rw [he, mul_inv_cancel_left]

theorem primary_compl_eq_one_iff (π : Set ℕ) (hx : IsOfFinOrder x) :
    primary πᶜ x = 1 ↔ PiElem π x := by
  refine ⟨fun he => ?_, fun h => h.primary_eq_one disjoint_compl_right⟩
  have h := primary_mul_compl π hx
  rw [he, mul_one] at h
  exact h ▸ primary_piElem π x

theorem map_primary (π : Set ℕ) (f : G →* F) (hx : IsOfFinOrder x) :
    f (primary π x) = primary π (f x) := by
  have he := primary_eq_of_mul ((primary_piElem π x).map f)
    ((primary_piElem πᶜ x).map f) disjoint_compl_right
    ((commute_primary π πᶜ (Commute.refl x)).map f)
  rw [← map_mul, primary_mul_compl π hx] at he
  exact he.symm

theorem primary_mul (π : Set ℕ) (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (hc : Commute x y) : primary π (x * y) = primary π x * primary π y := by
  have h₁ := (primary_piElem π x).mul (primary_piElem π y) (commute_primary π π hc)
  have h₂ := (primary_piElem πᶜ x).mul (primary_piElem πᶜ y) (commute_primary πᶜ πᶜ hc)
  have hc' := ((commute_primary π πᶜ (Commute.refl x)).mul_left
      (commute_primary π πᶜ hc.symm)).mul_right
    ((commute_primary π πᶜ hc).mul_left (commute_primary π πᶜ (Commute.refl y)))
  have he := primary_eq_of_mul h₁ h₂ disjoint_compl_right hc'
  rw [(commute_primary π πᶜ hc.symm).mul_mul_mul_comm, primary_mul_compl π hx,
    primary_mul_compl π hy] at he
  exact he

/-- Projection of a torsion abelian subgroup onto its π-part. -/
noncomputable def partsProj (A : Subgroup G) (π : Set ℕ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y) (ht : ∀ x ∈ A, IsOfFinOrder x) :
    A →* parts A π hA where
  toFun x := ⟨primary π x.val, primary_mem π x.property, primary_piElem π x.val⟩
  map_one' := Subtype.ext (piElem_one π G).primary_eq_self
  map_mul' x y := Subtype.ext (primary_mul π (ht x x.property) (ht y y.property)
    (hA x x.property y y.property))

@[simp] theorem partsProj_apply (A : Subgroup G) (π : Set ℕ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y) (ht : ∀ x ∈ A, IsOfFinOrder x) (a : A) :
    (partsProj A π hA ht a : G) = primary π (a : G) := rfl

theorem PiElem.primary_mul_union (hx : PiElem (π ∪ σ) x) (hd : Disjoint π σ) :
    primary π x * primary σ x = x := by
  have hb : PiElem σ (primary πᶜ x) :=
    (primary_piElem_of_subset πᶜ hx).mono fun _ h => h.2.resolve_left h.1
  have hc := (commute_primary π πᶜ (Commute.refl x)).symm
  have he := primary_eq_of_mul hb (primary_piElem π x) hd.symm hc
  rw [hc.eq, primary_mul_compl π hx.1] at he
  rw [he, primary_mul_compl π hx.1]

theorem PiElem.primary_mul_singleton {p : ℕ} (hx : PiElem (insert p σ) x) (hp : p ∉ σ) :
    primary {p} x * primary σ x = x :=
  PiElem.primary_mul_union (π := {p}) (σ := σ) (by simpa only [Set.singleton_union] using hx)
    (Set.disjoint_singleton_left.mpr hp)

theorem parts_disjoint (A : Subgroup G) (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (hd : Disjoint π σ) : Disjoint (parts A π hA) (parts A σ hA) := by
  apply disjoint_iff_inf_le.mpr
  intro x hx
  exact Subgroup.mem_bot.mpr (hx.1.2.eq_one_of_disjoint hx.2.2 hd)

theorem parts_sup_eq (A : Subgroup G) (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (h : ∀ x ∈ A, PiElem (π ∪ σ) x) (hd : Disjoint π σ) :
    parts A π hA ⊔ parts A σ hA = A := by
  refine le_antisymm (sup_le (parts_le ..) (parts_le ..)) ?_
  intro x hx
  have hu : primary π x ∈ parts A π hA := ⟨primary_mem π hx, primary_piElem π x⟩
  have hv : primary σ x ∈ parts A σ hA := ⟨primary_mem σ hx, primary_piElem σ x⟩
  rw [← (h x hx).primary_mul_union hd]
  exact (parts A π hA ⊔ parts A σ hA).mul_mem
    ((le_sup_left : parts A π hA ≤ parts A π hA ⊔ parts A σ hA) hu)
    ((le_sup_right : parts A σ hA ≤ parts A π hA ⊔ parts A σ hA) hv)

end K914
