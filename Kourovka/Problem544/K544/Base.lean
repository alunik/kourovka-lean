import K544.BaseGroup

/-! The quotient of the two binary lamp spaces with exactly the prescribed test. -/

noncomputable section
namespace K544
namespace Base

variable {k : ℕ} {H : Type} [Group H] [Fintype H] (A : Actor k H)

/-- Symmetric lamps on pairs with zero parity on every fibre. -/
def noise : Subgroup (Up A) where
  carrier := {b | ∃ u : Lamps H, fibre A u = 0 ∧ b = tail A (paired A u)}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, by rw [fibre_add, hu, hv, zero_add], by rw [tail_mul, paired_add]⟩
  one_mem' := by
    refine ⟨0, fibre_zero A, ?_⟩
    rw [show paired A 0 = 0 by funext a; simp [paired], tail_zero]
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, tail_inv _ _⟩

instance : (noise A).Normal where
  conj_mem := by
    rintro _ ⟨u, hu, rfl⟩ g
    refine ⟨shift g.h u, ?_, ?_⟩
    · funext x
      simp only [fibre_shift, hu, Pi.zero_apply]
    · rw [tail_conj, paired_shift]

theorem paired_mem (u : Lamps H) : tail A (paired A u) ∈ noise A ↔ fibre A u = 0 := by
  constructor
  · rintro ⟨v, hv, he⟩
    exact (fibre_of_paired_eq A (u := u) (v := v) (congrArg Up.z he)).trans hv
  · exact fun hu => ⟨u, hu, rfl⟩

abbrev Down := Up A ⧸ noise A

def q : Up A →* Down A := QuotientGroup.mk' (noise A)

theorem onto_q : Function.Surjective (q A) := QuotientGroup.mk'_surjective _

def actor : Down A →* H :=
  QuotientGroup.lift (noise A) (proj A) (by
    rintro _ ⟨u, _, rfl⟩
    rfl)

theorem actor_q (b : Up A) : actor A (q A b) = b.h := rfl

/-- The first lamp field is unchanged upon passing to a different representative. -/
def readout : Down A → D k → ZMod 2 :=
  Quotient.lift (fun b : Up A => fibre A b.u) (by
    intro b c h
    have he : QuotientGroup.mk' (noise A) b = QuotientGroup.mk' (noise A) c :=
      Quotient.sound h
    obtain ⟨z, hz, rfl⟩ := (QuotientGroup.mk'_eq_mk' (noise A)).mp he
    obtain ⟨u, _, rfl⟩ := hz
    have hm : (b * tail A (paired A u)).u = b.u := by
      funext i
      simp [tail]
    rw [hm])

theorem readout_q (b : Up A) : readout A (q A b) = fibre A b.u := rfl

theorem quotient_test (b a : Up A) (hb : b.h = 1) (ha : A.π a.h = 1) :
    q A (cmt b (a*b*a⁻¹)) ≠ 1 ↔ a.h = A.d ∧ fibre A b.u ≠ 0 := by
  rw [test_cmt _ _ hb ha]
  change (↑(tail A (paired A (halfCross A b.u a.h))) : Down A) ≠ 1 ↔ _
  rw [Ne, QuotientGroup.eq_one_iff, paired_mem]
  exact fibre_halfCross_ne A b.u a.h ha

def layer : Layer A (Down A) where
  p := actor A
  onto := fun h => ⟨q A ⟨h, 0, 0⟩, rfl⟩
  exp := by
    intro b
    obtain ⟨x, rfl⟩ := onto_q A b
    rw [← map_pow, up_exp, map_one]
  R := readout A
  lamp := ⟨q A ⟨1, point H, 0⟩, rfl, fibre_point A⟩
  diff := by
    intro b a hb i
    obtain ⟨b, rfl⟩ := onto_q A b
    obtain ⟨a, rfl⟩ := onto_q A a
    rw [actor_q] at hb
    rw [← map_cmt, readout_q, readout_q, actor_q, base_diff _ _ hb, fibre_add,
      Pi.add_apply, fibre_shift]
  test := by
    intro b a hb ha
    obtain ⟨b, rfl⟩ := onto_q A b
    obtain ⟨a, rfl⟩ := onto_q A a
    rw [actor_q] at hb ha
    rw [← map_mul, ← map_inv, ← map_mul, ← map_cmt, actor_q, readout_q]
    exact quotient_test A b a hb ha
  sq := by
    intro b c hb hc
    obtain ⟨b, rfl⟩ := onto_q A b
    obtain ⟨c, rfl⟩ := onto_q A c
    rw [actor_q] at hb hc
    rw [← map_cmt, ← map_mul, base_cmt _ _ hb hc, tail_sq, map_one]
  comm := by
    intro b c x y hb hc hx hy
    obtain ⟨b, rfl⟩ := onto_q A b
    obtain ⟨c, rfl⟩ := onto_q A c
    obtain ⟨x, rfl⟩ := onto_q A x
    obtain ⟨y, rfl⟩ := onto_q A y
    rw [actor_q] at hb hc hx hy
    rw [← map_cmt, ← map_cmt, ← map_mul, ← map_mul, base_cmt _ _ hb hc,
      base_cmt _ _ hx hy, tail_mul, tail_mul, add_comm]

end Base

theorem makeLayer {k : ℕ} {H : Type} [Group H] [Fintype H] (A : Actor k H) :
    ∃ (K : Type) (_ : Group K), Nonempty (Layer A K) :=
  ⟨Base.Down A, inferInstance, ⟨Base.layer A⟩⟩

end K544
