import K126.Lift

/-! Seven-cycles on a set and on its seven-element subsets. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace K126
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- In characteristic seven only fixed points contribute to an invariant sum. -/
theorem sum_cycles {α : Type} (p : α → α) (hp : ∀ x, p^[7] x = x)
    (f : α → k) (hf : ∀ x, f (p x) = f x)
    (s : Finset α) (hs : ∀ x ∈ s, p x ∈ s) :
    ∑ x ∈ s, f x = ∑ x ∈ s.filter (fun a => p a = a), f x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ x ∈ s, p x = x
    · rw [Finset.filter_true_of_mem h]
    push Not at h
    obtain ⟨x,hx,hne⟩ := h
    have per : IsPeriodicPt p 7 x := hp x
    have mp : minimalPeriod p x = 7 := minimalPeriod_eq_prime per hne
    let o := (range 7).image (fun i => p^[i] x)
    have om (i : ℕ) : p^[i] x ∈ o :=
      mem_image.mpr ⟨i % 7,mem_range.mpr (Nat.mod_lt _ (by decide)),per.iterate_mod_apply i⟩
    have op : ∀ y ∈ o, p y ∈ o := by
      intro y hy
      obtain ⟨i,hi0,rfl⟩ := mem_image.mp hy
      clear hy hi0
      rw [← iterate_succ_apply' p i x]
      exact om _
    have sub : o ⊆ s := by
      intro y hy
      obtain ⟨i,hi0,rfl⟩ := mem_image.mp hy
      clear hy hi0
      induction i with
      | zero => exact hx
      | succ i hi => rw [iterate_succ_apply']; exact hs _ hi
    have hsd : ∀ y ∈ s \ o, p y ∈ s \ o := by
      intro y hy
      obtain ⟨ys, yo⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hs _ ys, fun e => yo ?_⟩
      have he : ∀ i : ℕ, p^[i] (p y) ∈ o := by
        intro i
        induction i with
        | zero => exact e
        | succ i hi => rw [iterate_succ_apply']; exact op _ hi
      have hy7 := he 6
      rw [← iterate_succ_apply, hp] at hy7
      exact hy7
    have ofix (y) (hy : y ∈ o) : p y ≠ y := by
      intro e
      have hfix : ∀ i : ℕ, p^[i] y = y := by
        intro i
        induction i with
        | zero => rfl
        | succ i hi => rw [iterate_succ_apply, e, hi]
      obtain ⟨i, hi, hi'⟩ := mem_image.mp hy
      have ex := hfix (7-i)
      rw [← hi', ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt (mem_range.mp hi)), hp, hi'] at ex
      exact hne (by rw [ex, e])
    have card : o.card = 7 := by
      refine (card_image_of_injOn ?_).trans (card_range 7)
      have inj := iterate_injOn_Iio_minimalPeriod (f := p) (x := x)
      rw [mp] at inj
      exact fun i hi j hj => inj (mem_range.mp hi) (mem_range.mp hj)
    have zero : ∑ y ∈ o, f y = 0 := by
      have c : ∀ y ∈ o, f y = f x := by
        intro y hy
        obtain ⟨i,hi0,rfl⟩ := mem_image.mp hy
        clear hy hi0
        induction i with
        | zero => rfl
        | succ i hi => rw [iterate_succ_apply', hf, hi]
      rw [sum_congr rfl c, sum_const, card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have eq : (s \ o).filter (fun y => p y = y) = s.filter (fun y => p y = y) := by
      ext y
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hy => ofix y hy h.2⟩,h.2⟩⟩
    have hh := ih _ (sdiff_ssubset sub ⟨_,om 0⟩) hsd
    rw [sum_sdiff_eq_sub sub, zero, sub_zero, eq] at hh
    exact hh

variable {G : Type} [Group G]

def tr (z : G) (o : Finset G) := o.image (z * ·)

theorem tr_iter (z : G) (o : Finset G) (i : ℕ) : (tr z)^[i] o = tr (z ^ i) o := by
  induction i with
  | zero => simp [tr]
  | succ i ih => rw [iterate_succ_apply', ih, pow_succ']; simp only [tr, image_image, Function.comp_def, mul_assoc]

theorem tr_inv (z : G) (o : Finset G) : tr z⁻¹ (tr z o) = o := by
  simp only [tr, image_image, Function.comp_def, inv_mul_cancel_left, Finset.image_id']

theorem tr_of_mem {z x : G} {o : Finset G} (ho : tr z o = o) (hx : x ∈ o) :
    z * x ∈ o := ho ▸ (show z * x ∈ tr z o from mem_image_of_mem _ hx)

theorem tr_pow_of_mem {z x : G} {o : Finset G} (ho : tr z o = o) (hx : x ∈ o) (i : ℕ) :
    z ^ i * x ∈ o := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', mul_assoc]; exact tr_of_mem ho ih

def orb (z x : G) := (range 7).image (fun i => z ^ i * x)

theorem orb_inj {z : G} (hz : orderOf z = 7) (x : G) :
    Set.InjOn (fun i : ℕ => z ^ i * x) (↑(range 7) : Set ℕ) := by
  have h := pow_injOn_Iio_orderOf (x := z)
  rw [hz] at h
  exact fun _ hi _ hj e => h (mem_range.mp hi) (mem_range.mp hj) (mul_right_cancel e)

theorem orb_card {z : G} (hz : orderOf z = 7) (x : G) : (orb z x).card = 7 :=
  (card_image_of_injOn (orb_inj hz x)).trans (card_range 7)

theorem mem_orb (z x : G) : x ∈ orb z x := mem_image.mpr ⟨0, by decide, by simp⟩

theorem orb_eq {z x : G} (hz : orderOf z = 7) {o : Finset G} (ho : tr z o = o)
    (hcard : o.card = 7) (hx : x ∈ o) : orb z x = o := by
  apply eq_of_subset_of_card_le _ (by rw [hcard, orb_card hz])
  intro t ht
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  exact tr_pow_of_mem ho hx _

theorem tr_orb {z : G} (hz : orderOf z = 7) (x : G) : tr z (orb z x) = orb z x := by
  refine eq_of_subset_of_card_le ?_ (by unfold tr; rw [card_image_of_injective _ (fun _ _ e => mul_left_cancel e)])
  intro y hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  refine mem_image.mpr ⟨(i+1) % orderOf z, mem_range.mpr (by rw [hz]; omega), ?_⟩
  rw [pow_mod_orderOf, pow_succ', mul_assoc]

end K126
