import K855.Base

/-!
For a finitely generated group, we need a finite list of endomorphisms
beginning with the identity whose ordered product vanishes in the
abelianization. The extra entries factor through infinite cyclic groups.
-/
noncomputable section
namespace K855.Boxes
universe u v

open scoped Classical

variable {X : Type u} [Group X]

/-- Infinite cyclic groups lift through a surjective homomorphism. -/
lemma lift_cyclic {A : Type v} [Group A] (f : X →* A)
    (hf : Function.Surjective f) (a : Multiplicative ℤ →* A) :
    ∃ b : Multiplicative ℤ →* X, f.comp b = a := by
  obtain ⟨b, hb⟩ := hf ((zpowersHom A).symm a)
  refine ⟨zpowersHom X b, ?_⟩
  apply (zpowersHom A).symm.injective
  change f ((zpowersHom X).symm (zpowersHom X b)) = _
  rw [Equiv.symm_apply_apply, hb]

variable {ι T : Type} [Fintype ι] [CommGroup T]

def neg_coord (f : X →* (ι → Multiplicative ℤ) × T) (n : ℕ) (i : ι) :
    X →* Multiplicative ℤ where
  toFun x := ((f x).1 i ^ n)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_pow, mul_comm]

theorem balance_aux [Fintype T] (f : X →* (ι → Multiplicative ℤ) × T)
    (hf : Function.Surjective f) :
    ∃ l : List (X →* X), l ≠ [] ∧ l.headD 1 = MonoidHom.id X ∧
      ∀ x, f ((l.map (fun a => a x)).prod) = 1 := by
  let m := Fintype.card T
  let g (i : ι) : Multiplicative ℤ →* (ι → Multiplicative ℤ) × T :=
    (MonoidHom.mulSingle (fun _ : ι => Multiplicative ℤ) i).prod 1
  choose b hb using fun i => lift_cyclic f hf (g i)
  let c (i : ι) := (b i).comp (neg_coord f m i)
  let rest := (Finset.univ : Finset ι).toList.map c
  have hm : 0 < m := Fintype.card_pos
  refine ⟨(List.replicate m (MonoidHom.id X)) ++ rest, ?_, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hk, List.replicate_succ]
    simp
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hk, List.replicate_succ]
    rfl
  intro x
  have hrest : f ((rest.map (fun a => a x)).prod) =
      ∏ i : ι, (Pi.mulSingle i (((f x).1 i ^ m)⁻¹), (1 : T)) := by
    rw [map_list_prod]
    simp only [rest, List.map_map]
    rw [← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    apply Finset.prod_congr rfl
    intro i _
    change f.comp (b i) (neg_coord f m i x) = _
    rw [hb]
    rfl
  rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    MonoidHom.id_apply, map_mul, hrest, map_pow]
  apply Prod.ext
  · change (f x).1 ^ m * (MonoidHom.fst _ _) _ = 1
    rw [map_prod]
    funext j
    simp [Finset.prod_apply, Pi.mulSingle_apply]
  · change (f x).2 ^ m * (MonoidHom.snd _ _) _ = 1
    rw [map_prod]
    simp [m]

theorem balance (X : Type u) [Group X] [Group.FG X] :
    ∃ l : List (X →* X), l ≠ [] ∧ l.headD 1 = MonoidHom.id X ∧
      ∀ x, Abelianization.of ((l.map (fun a => a x)).prod) = 1 := by
  have hs : Function.Surjective (Abelianization.of : X →* Abelianization X) :=
    QuotientGroup.mk'_surjective (commutator X)
  let : Group.FG (Abelianization X) := Group.fg_of_surjective hs
  obtain ⟨I, J, iI, iJ, p, hp, n, ⟨e⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (Abelianization X)
  let : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  obtain ⟨l, hn, hd, h⟩ := balance_aux (e.toMonoidHom.comp Abelianization.of)
    (e.surjective.comp hs)
  refine ⟨l, hn, hd, fun x => e.injective ?_⟩
  rw [map_one]
  exact h x

lemma kill_of_commute {A : Type v} [Group A] (f : X →* A)
    (hc : ∀ x y, Commute (f x) (f y)) {z : X} (hz : Abelianization.of z = 1) :
    f z = 1 := by
  have h : commutator X ≤ f.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a,b,rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def,
      map_mul, map_inv]
    rw [(hc a b).eq]
    group
  apply h
  rw [← Abelianization.ker_of]
  exact hz

end K855.Boxes
