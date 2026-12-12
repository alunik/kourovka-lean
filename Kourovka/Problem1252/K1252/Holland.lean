import K1252.Perm

/-!
Holland separation by right translates of a prime ideal of the underlying lattice.
The orbits are chains under inclusion. The construction works for noncommutative
groups and stays in the universe of the input group.
-/

set_option autoImplicit false
noncomputable section
namespace K1252
namespace Holland

variable {G : Type} [Group G] [Lattice G] [MulLeftMono G] [MulRightMono G]

lemma sup_formula (x y : G) : x ⊔ y = x * (x ⊓ y)⁻¹ * y := by
  rw [inv_inf, mul_sup, mul_inv_cancel, sup_mul, one_mul, inv_mul_cancel_right, sup_comm]

/-- Distributivity uses both invariant orders, without any commutativity assumption. -/
@[instance_reducible] def distrib (G : Type) [Group G] [Lattice G] [MulLeftMono G] [MulRightMono G] :
    DistribLattice G where
  le_sup_inf x y z := by
    rw [sup_formula x y, sup_formula x z, sup_formula x (y ⊓ z), mul_inf]
    exact inf_le_inf
      (mul_le_mul_left (mul_le_mul_right
        (inv_le_inv_iff.mpr (inf_le_inf_left x inf_le_left)) x) y)
      (mul_le_mul_left (mul_le_mul_right
        (inv_le_inv_iff.mpr (inf_le_inf_left x inf_le_right)) x) z)

lemma separate {x y : G} (h : ¬ y ≤ x) :
    ∃ I : Order.Ideal G, I.IsPrime ∧ x ∈ I ∧ y ∉ I := by
  let : DistribLattice G := distrib G
  have hd : Disjoint (Order.PFilter.principal y : Set G) (Order.Ideal.principal x : Set G) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact h ((Order.PFilter.mem_principal.mp hz).trans (Order.Ideal.mem_principal.mp hz'))
  obtain ⟨I, hi, hle, hd'⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨I, hi, hle (Order.Ideal.mem_principal.mpr le_rfl),
    Set.disjoint_left.mp hd' (Order.PFilter.mem_principal.mpr le_rfl)⟩

/-- The translate A g of a set A. -/
def shift (A : Set G) (g : G) : Set G := {z | z * g⁻¹ ∈ A}

omit [Lattice G] [MulLeftMono G] [MulRightMono G] in
@[simp] lemma shift_one (A : Set G) : shift A 1 = A := by
  ext z
  simp [shift]

omit [Lattice G] [MulLeftMono G] [MulRightMono G] in
lemma shift_shift (A : Set G) (g h : G) : shift (shift A g) h = shift A (g * h) := by
  ext z
  simp [shift, mul_inv_rev, mul_assoc]

lemma opposite_le (g : G) : g ⊓ g⁻¹ ≤ 1 := by
  simpa only [mabs, inv_sup, inv_inv, inv_one] using
    (inv_le_inv_iff.mpr (one_le_mabs g⁻¹))

variable {I : Order.Ideal G}

lemma total (hi : I.IsPrime) (g h : G) :
    shift I g ⊆ shift I h ∨ shift I h ⊆ shift I g := by
  by_cases hsub : shift I g ⊆ shift I h
  · exact Or.inl hsub
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hsub
  right
  intro y hy
  change x * g⁻¹ ∈ I at hx
  change x * h⁻¹ ∉ I at hx'
  change y * h⁻¹ ∈ I at hy
  change y * g⁻¹ ∈ I
  let a := x * g⁻¹ ⊔ y * h⁻¹
  have ha : a ∈ I := Order.Ideal.sup_mem hx hy
  have h₁ : x * h⁻¹ ≤ a * (g * h⁻¹) := by
    calc
      _ = x * g⁻¹ * (g * h⁻¹) := by rw [← mul_assoc, inv_mul_cancel_right]
      _ ≤ _ := mul_le_mul_left le_sup_left _
  have h₂ : y * g⁻¹ ≤ a * (g * h⁻¹)⁻¹ := by
    rw [mul_inv_rev, inv_inv]
    calc
      _ = y * h⁻¹ * (h * g⁻¹) := by rw [← mul_assoc, inv_mul_cancel_right]
      _ ≤ _ := mul_le_mul_left le_sup_right _
  have hm : x * h⁻¹ ⊓ y * g⁻¹ ≤ a := by
    refine (inf_le_inf h₁ h₂).trans ?_
    rw [← mul_inf]
    simpa only [mul_one] using mul_le_mul_right (opposite_le (g * h⁻¹)) a
  exact (hi.mem_or_mem (I.lower hm ha)).resolve_left hx'

@[ext] structure Point (I : Order.Ideal G) where
  carrier : Set G
  generated : ∃ g : G, carrier = shift I g

instance : PartialOrder (Point I) := PartialOrder.lift Point.carrier (fun _ _ => Point.ext)

instance [hi : I.IsPrime] : LinearOrder (Point I) where
  le_total p q := by
    change p.carrier ⊆ q.carrier ∨ q.carrier ⊆ p.carrier
    obtain ⟨g, hg⟩ := p.generated
    obtain ⟨h, hh⟩ := q.generated
    rw [hg, hh]
    exact total hi g h
  toDecidableLE := Classical.decRel _

def base (I : Order.Ideal G) : Point I := ⟨I, 1, (shift_one (I : Set G)).symm⟩

def move (p : Point I) (g : G) : Point I where
  carrier := shift p.carrier g
  generated := by
    obtain ⟨x, hx⟩ := p.generated
    exact ⟨x * g, by rw [hx, shift_shift]⟩

omit [MulLeftMono G] [MulRightMono G] in
@[simp] lemma move_one (p : Point I) : move p 1 = p := Point.ext (shift_one _)

omit [MulLeftMono G] [MulRightMono G] in
lemma move_move (p : Point I) (g h : G) : move (move p g) h = move p (g * h) :=
  Point.ext (shift_shift _ _ _)

omit [MulLeftMono G] [MulRightMono G] in
lemma move_mono (g : G) : Monotone (fun p : Point I => move p g) := by
  intro p q hp
  change p.carrier ⊆ q.carrier at hp
  change shift p.carrier g ⊆ shift q.carrier g
  exact fun _ hz => hp hz

def translate (I : Order.Ideal G) (g : G) : Point I ≃o Point I where
  toFun p := move p g
  invFun p := move p g⁻¹
  left_inv p := by simp [move_move]
  right_inv p := by simp [move_move]
  map_rel_iff' := by
    intro p q
    exact ⟨fun h => by simpa [move_move] using move_mono g⁻¹ (show move p g ≤ move q g from h),
      fun h => move_mono g h⟩

def rep (I : Order.Ideal G) : G →* (Point I ≃o Point I)ᵐᵒᵖ where
  toFun g := MulOpposite.op (translate I g)
  map_one' := MulOpposite.unop_injective (OrderIso.ext (funext move_one))
  map_mul' g h := MulOpposite.unop_injective
    (OrderIso.ext (funext fun p => (move_move p g h).symm))

variable [hi : I.IsPrime]

lemma carrier_sup (p q : Point I) : (p ⊔ q).carrier = p.carrier ∪ q.carrier := by
  rcases le_total p q with h | h
  · rw [sup_eq_right.mpr h, Set.union_eq_right.mpr (show p.carrier ⊆ q.carrier from h)]
  · rw [sup_eq_left.mpr h, Set.union_eq_left.mpr (show q.carrier ⊆ p.carrier from h)]

lemma carrier_inf (p q : Point I) : (p ⊓ q).carrier = p.carrier ∩ q.carrier := by
  rcases le_total p q with h | h
  · rw [inf_eq_left.mpr h, Set.inter_eq_left.mpr (show p.carrier ⊆ q.carrier from h)]
  · rw [inf_eq_right.mpr h, Set.inter_eq_right.mpr (show q.carrier ⊆ p.carrier from h)]

lemma move_sup (p : Point I) (g h : G) : move p (g ⊔ h) = move p g ⊔ move p h := by
  apply Point.ext
  rw [carrier_sup]
  change shift p.carrier (g ⊔ h) = shift p.carrier g ∪ shift p.carrier h
  obtain ⟨x, hx⟩ := p.generated
  rw [hx, shift_shift, shift_shift, shift_shift, mul_sup]
  ext z
  simp only [shift, Set.mem_ofPred_eq, Set.mem_union, inv_sup, mul_inf, SetLike.mem_coe]
  exact ⟨hi.mem_or_mem, fun hmem => hmem.elim (I.lower inf_le_left) (I.lower inf_le_right)⟩

lemma move_inf (p : Point I) (g h : G) : move p (g ⊓ h) = move p g ⊓ move p h := by
  apply Point.ext
  rw [carrier_inf]
  change shift p.carrier (g ⊓ h) = shift p.carrier g ∩ shift p.carrier h
  obtain ⟨x, hx⟩ := p.generated
  rw [hx, shift_shift, shift_shift, shift_shift, mul_inf]
  ext z
  simp only [shift, Set.mem_ofPred_eq, Set.mem_inter_iff, inv_inf, mul_sup, SetLike.mem_coe]
  exact ⟨fun hz => ⟨I.lower le_sup_left hz, I.lower le_sup_right hz⟩,
    fun hz => Order.Ideal.sup_mem hz.1 hz.2⟩

omit hi [MulLeftMono G] [MulRightMono G] in
lemma rep_neq {x y : G} (hx : x⁻¹ ∈ I) (hy : y⁻¹ ∉ I) : rep I x ≠ rep I y := by
  intro h
  have hm := congrArg (fun f : (Point I ≃o Point I)ᵐᵒᵖ => (f.unop (base I)).carrier) h
  change shift (I : Set G) x = shift (I : Set G) y at hm
  have hx' : (1 : G) ∈ shift (I : Set G) x := by simpa [shift]
  rw [hm] at hx'
  exact hy (by simpa [shift] using hx')

lemma distinguish {x y : G} (h : x ≠ y) :
    ∃ I : Order.Ideal G, I.IsPrime ∧ rep I x ≠ rep I y := by
  by_cases hle : y⁻¹ ≤ x⁻¹
  · have h' : ¬ x⁻¹ ≤ y⁻¹ := fun h'' => h (inv_injective (le_antisymm h'' hle))
    obtain ⟨J, hj, hy, hx⟩ := separate h'
    exact ⟨J, hj, (rep_neq hy hx).symm⟩
  · obtain ⟨J, hj, hx, hy⟩ := separate hle
    exact ⟨J, hj, rep_neq hx hy⟩

omit [MulLeftMono G] [MulRightMono G] in
/-- Term evaluations commute with group homomorphisms preserving the two lattice operations. -/
lemma map_eval {H ι : Type} [Group H] [Lattice H] (f : G →* H)
    (hs : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (x : ι → G) (t : Term ι) :
    f (t.eval x) = t.eval (f ∘ x) := by
  induction t <;> simp only [Term.eval, Function.comp_apply, map_one, map_mul, map_inv, *]

end Holland

/-- Each pair of distinct elements is separated by a lattice-preserving action on a chain. -/
theorem holland {G : Type} [Group G] [Lattice G] [MulLeftMono G] [MulRightMono G]
    {x y : G} (h : x ≠ y) :
    ∃ (D : Type) (_ : LinearOrder D) (f : G →* Perm D),
      (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧
      (∀ a b, f (a ⊓ b) = f a ⊓ f b) ∧ f x ≠ f y := by
  obtain ⟨I, hi, hne⟩ := Holland.distinguish h
  refine ⟨Holland.Point I, inferInstance, Holland.rep I, ?_, ?_, hne⟩
  · intro a b
    exact perm_ext fun p => Holland.move_sup p a b
  · intro a b
    exact perm_ext fun p => Holland.move_inf p a b

/-- Identity testing on chain actions suffices for the entire variety of lattice-ordered groups. -/
theorem split_of_chains {ι κ : Type} {T : κ → Term ι} {S : ι → Term κ}
    (h : ∀ (D : Type) [LinearOrder D] (x : ι → Perm D), run S (run T x) = x) : Split T S := by
  intro G _ _ _ _ x
  funext i
  by_contra hne
  obtain ⟨D, hD, f, hs, hi, hf⟩ := holland hne
  have hmap : f ∘ run T x = run T (f ∘ x) :=
    funext fun j => Holland.map_eval f hs hi x (T j)
  apply hf
  calc
    f (run S (run T x) i) = run S (f ∘ run T x) i := Holland.map_eval f hs hi _ (S i)
    _ = run S (run T (f ∘ x)) i := by rw [hmap]
    _ = f (x i) := congrFun (h D (f ∘ x)) i

end K1252

#print axioms K1252.holland
#print axioms K1252.split_of_chains
