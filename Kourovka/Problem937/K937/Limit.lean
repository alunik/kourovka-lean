import K937.Ultra
namespace K937.Ultra
open Filter
noncomputable section
variable (D : ℕ → DV)
def ord (z : Q D) : ℤ := by
  classical
  exact if h : z = 0 then 0 else
    (exists_order D (Ideal.Quotient.mk_surjective z).choose
      (by rw [show mk D _ = z from (Ideal.Quotient.mk_surjective z).choose_spec]; exact h)).choose

theorem ord_spec (x : bd D) (h : mk D x ≠ 0) :
    ∀ᶠ n in U, x.val n ≠ 0 ∧ (D n).v (x.val n) = ord D (mk D x) := by
  let y : bd D := (Ideal.Quotient.mk_surjective (mk D x)).choose
  have he : mk D y = mk D x := (Ideal.Quotient.mk_surjective (mk D x)).choose_spec
  have hv : ∀ᶠ n in U, y.val n ≠ 0 ∧ (D n).v (y.val n) = ord D (mk D x) := by
    unfold ord
    rw [dite_eq_right h]
    exact (exists_order D y (he ▸ h)).choose_spec
  filter_upwards [hv, (eq_iff D x y).mp he.symm (ord D (mk D x) + 1)] with n hn kn
  have e := (D n).val_add hn.1 (y:=x.val n - y.val n) (by rw [hn.2]; exact kn)
  rw [add_sub_cancel] at e
  exact ⟨e.1, e.2.trans hn.2⟩

theorem ord_unique (x : bd D) {i : ℤ}
    (hi : ∀ᶠ n in U, x.val n ≠ 0 ∧ (D n).v (x.val n) = i) :
    mk D x ≠ 0 ∧ ord D (mk D x) = i := by
  have hne : mk D x ≠ 0 := by
    intro h
    obtain ⟨n,⟨hn,hv⟩,hk⟩ := (hi.and ((zero_iff D x).mp h (i+1))).exists
    have := Or.resolve_left hk hn
    omega
  obtain ⟨n,hv,hw⟩ := (hi.and (ord_spec D x hne)).exists
  exact ⟨hne,hw.2.symm.trans hv.2⟩

theorem ge_iff (x : bd D) (i : ℤ) :
    (mk D x = 0 ∨ i ≤ ord D (mk D x)) ↔ ∀ᶠ n in U, (D n).Ge (x.val n) i := by
  by_cases hx : mk D x = 0
  · exact iff_of_true (.inl hx) ((zero_iff D x).mp hx i)
  constructor
  · intro h
    exact (ord_spec D x hx).mono (fun n hn => Or.inr (hn.2.symm ▸ h.resolve_left hx))
  · intro h
    obtain ⟨n,hn,hv⟩ := (h.and (ord_spec D x hx)).exists
    exact Or.inr (hv.2 ▸ Or.resolve_left hn hv.1)

theorem charQ : letI := (fieldQ D).toField; CharP (Q D) 2 := by
  let := (fieldQ D).toField
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [← map_natCast (mk D), zero_iff]
  intro i
  refine Eventually.of_forall fun n => ?_
  change (D n).Ge ((↑(2:ℕ) : bd D).val n) i
  rw [Nat.cast_ofNat, show (2 : bd D) = 1 + 1 by norm_num]
  change (D n).Ge (1+1) i
  rw [(D n).twice]
  exact (D n).ge_zero _

def limit : DV where
  K := Q D
  fld := (fieldQ D).toField
  ch := charQ D
  v := ord D
  mul := by
    intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    intro hx hy
    change ord D (mk D x * mk D y) = _
    rw [← map_mul]
    refine (ord_unique D (x*y) (i:=ord D (mk D x) + ord D (mk D y)) ?_).2
    filter_upwards [ord_spec D x hx,ord_spec D y hy] with n hn kn
    exact ⟨mul_ne_zero hn.1 kn.1, ((D n).mul hn.1 kn.1).trans (congrArg₂ (·+·) hn.2 kn.2)⟩
  add := by
    intro x y i
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    intro hx hy
    rw [show (Ideal.Quotient.mk (small D)) x + Ideal.Quotient.mk (small D) y = mk D (x+y) from (map_add _ _ _).symm]
    apply (ge_iff D _ _).mpr
    filter_upwards [(ge_iff D x i).mp hx,(ge_iff D y i).mp hy] with n hn kn
    exact (D n).ge_add hn kn
  res := by
    intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    intro hx hy h
    rw [show (Ideal.Quotient.mk (small D)) x + Ideal.Quotient.mk (small D) y = mk D (x+y) from (map_add _ _ _).symm]
    apply (ge_iff D _ (ord D (mk D x) + 1)).mpr
    filter_upwards [ord_spec D x hx,ord_spec D y hy] with n hn kn
    rw [← hn.2]
    exact (D n).res hn.1 kn.1 (hn.2.trans (h.trans kn.2.symm))
  unif := by
    choose t ht hv using fun n => (D n).unif
    let u : bd D := ⟨t,1,Eventually.of_forall fun n => Or.inr (hv n).ge⟩
    exact ⟨mk D u,ord_unique D u (i:=1) (Eventually.of_forall fun n => ⟨ht n,hv n⟩)⟩

theorem limit_ge (x : bd D) (i : ℤ) :
    (limit D).Ge (mk D x) i ↔ ∀ᶠ n in U, (D n).Ge (x.val n) i := ge_iff D x i
end
end K937.Ultra
