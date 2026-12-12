import Merzlyakov.Defs

set_option autoImplicit false

namespace Merzlyakov

universe u

variable {G H K : Type u} [Group G] [Group H] [Group K]
variable {onto : Bool} {X Y : GClass.{u}} {R S : Set G}

private theorem forces_mono {w : G} (h : Forces onto X R w) (hs : R ⊆ S) :
    Forces onto X S w := by
  intro B _ hb f hf hkill
  exact h B hb f hf fun v hv => hkill v (hs hv)

private theorem closed_left : Closed onto X (Deleted onto X Y R) := by
  intro w h S hr hx hy
  exact hx w (forces_mono h fun _ hv => hv S hr hx hy)

private theorem closed_right : Closed onto Y (Deleted onto X Y R) := by
  intro w h S hr hx hy
  exact hy w (forces_mono h fun _ hv => hv S hr hx hy)

private def asSubgroup (h : Closed onto X S) : Subgroup G where
  carrier := S
  one_mem' := h 1 fun _ _ _ f _ _ => map_one f
  mul_mem' := by
    intro a b ha hb
    apply h
    intro B _ _ f _ hk
    rw [map_mul, hk a ha, hk b hb, one_mul]
  inv_mem' := by
    intro a ha
    apply h
    intro B _ _ f _ hk
    rw [map_inv, hk a ha, inv_one]

private theorem normal_of_closed (h : Closed onto X S) : (asSubgroup h).Normal := by
  constructor
  intro x hx g
  apply h
  intro B _ _ f _ hk
  rw [map_mul, map_mul, hk x hx, mul_one, map_inv, mul_inv_cancel]

private theorem residual_of_closed (N : Subgroup G) [N.Normal]
    (h : Closed onto X (N : Set G)) : Residual onto X (G ⧸ N) := by
  intro x hx
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N x
  by_contra hn
  apply hx
  apply (QuotientGroup.eq_one_iff w).mpr
  apply h
  intro B _ hb f hf hk
  have hle : N ≤ f.ker := fun v hv => hk v hv
  let q := QuotientGroup.lift N f hle
  have hq : Valid onto q := by
    intro ho b
    obtain ⟨v, rfl⟩ := hf ho b
    exact ⟨QuotientGroup.mk' N v, rfl⟩
  by_contra hne
  exact hn ⟨B, inferInstance, hb, q, hq, hne⟩

private theorem works_to_test (h : Works onto X Y) : WordTest onto X Y := by
  intro I a R hz
  have hX : Closed onto X (Deleted onto X Y R) := closed_left
  have hY : Closed onto Y (Deleted onto X Y R) := closed_right
  let N := asSubgroup hX
  let _ : N.Normal := normal_of_closed hX
  have hr := h (FreeGroup I ⧸ N) (residual_of_closed N hX) (residual_of_closed N hY)
  let p := QuotientGroup.mk' N
  by_contra hn
  have hne : p (FreeGroup.of a) ≠ 1 := fun he =>
    hn ((QuotientGroup.eq_one_iff _).mp he)
  obtain ⟨B, _, hb, f, hf, hsurv⟩ := hr _ hne
  apply hsurv
  apply hz B hb (f.comp p) (fun ho => (hf ho).comp (QuotientGroup.mk'_surjective N))
  intro v hv
  have hvN : v ∈ N := fun _ hr _ _ => hr hv
  change f (p v) = 1
  have hp : p v = 1 := (QuotientGroup.eq_one_iff v).mpr hvN
  rw [hp, map_one]

private theorem kernel_closed (e : G →* H) (he : Function.Surjective e)
    (hr : Residual onto X H) : Closed onto X (e.ker : Set G) := by
  intro w hw
  change e w = 1
  by_contra hn
  obtain ⟨B, _, hb, f, hf, hne⟩ := hr _ hn
  apply hne
  apply hw B hb (f.comp e) (fun ho => (hf ho).comp he)
  intro v hv
  change e v = 1 at hv
  change f (e v) = 1
  rw [hv, map_one]

private theorem descends (e : G →* H) (he : Function.Surjective e)
    (f : G →* K) (hf : Valid onto f) (hle : e.ker ≤ f.ker) :
    ∃ q : H →* K, Valid onto q ∧ ∀ v, q (e v) = f v := by
  let j := QuotientGroup.quotientKerEquivOfSurjective e he
  let q := (QuotientGroup.lift e.ker f hle).comp j.symm.toMonoidHom
  have hq (v : G) : q (e v) = f v := by
    change QuotientGroup.lift e.ker f hle (j.symm (j (QuotientGroup.mk' e.ker v))) = _
    rw [j.symm_apply_apply]
    rfl
  refine ⟨q, ?_, hq⟩
  intro ho b
  obtain ⟨v, rfl⟩ := hf ho b
  exact ⟨e v, hq v⟩

private theorem test_to_works (ht : WordTest onto X Y) : Works onto X Y := by
  intro A _ hx hy g hg
  let e : FreeGroup A →* A := FreeGroup.lift (fun x : A => x)
  have evalOf (x : A) : e (FreeGroup.of x) = x :=
    FreeGroup.lift_apply_of (f := fun y : A => y)
  have he : Function.Surjective e := fun x => ⟨FreeGroup.of x, evalOf x⟩
  by_contra hn
  have hz : Forces onto (meet X Y) (e.ker : Set (FreeGroup A)) (FreeGroup.of g) := by
    intro B _ hb f hf hk
    obtain ⟨q, hq, eq⟩ := descends e he f hf (fun v hv => hk v hv)
    rw [← eq, evalOf]
    by_contra hqg
    exact hn ⟨B, inferInstance, hb, q, hq, hqg⟩
  have hd := ht A g _ hz
  have hm : e (FreeGroup.of g) = 1 :=
    hd (e.ker : Set (FreeGroup A)) (fun _ h => h) (kernel_closed e he hx) (kernel_closed e he hy)
  exact hg ((evalOf g).symm.trans hm)

/-- The implication of Kourovka 8.45 holds exactly when the two deletion rules
derive each distinguished-letter consequence of the common marked targets. -/
theorem kourovka_8_45 (onto : Bool) (X Y : GClass.{u}) :
    Works onto X Y ↔ WordTest onto X Y :=
  ⟨works_to_test, test_to_works⟩

end Merzlyakov
