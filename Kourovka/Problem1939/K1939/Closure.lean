import K1939.Defs

set_option autoImplicit false
open scoped commutatorElement
open Subgroup

namespace K1939

variable {G J : Type} [Group G] [Group J]

section Images

variable {H A D : Subgroup G}

theorem Fixes.map {x : G} (h : Fixes A D x) (f : G →* J) :
    Fixes (A.map f) (D.map f) (f x) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [← map_commutatorElement]
  exact mem_map_of_mem f (h u hu)

theorem Slice.map (s : Slice H A D) (f : G →* J) :
    Slice (H.map f) (A.map f) (D.map f) := by
  refine ⟨map_mono s.da, map_mono s.ah,
    (map_mono s.na).trans (le_normalizer_map f),
    (map_mono s.nd).trans (le_normalizer_map f), ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (s.ab u hu).map f
  · rintro _ ⟨u, hu, rfl⟩
    rw [← map_pow]
    exact mem_map_of_mem f (s.five u hu)

theorem Pattern.map (p : Pattern H A D) (f : G →* J) :
    Pattern (H.map f) (A.map f) (D.map f) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow]
    exact (p.fourth x hx).map f
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases p.pairs x hx y hy with h | ⟨h, k⟩
    · exact Or.inl (by simpa only [map_commutatorElement] using h.map f)
    · right
      simpa only [map_mul, map_inv, map_pow, map_commutatorElement] using
        And.intro (h.map f) (k.map f)

theorem Quiet.map (q : Quiet H A D) (f : G →* J) :
    Quiet (H.map f) (A.map f) (D.map f) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_commutatorElement]
  exact (q x hx y hy).map f

theorem Good.of_injective (h : Good J) (f : G →* J) (hf : Function.Injective f) :
    Good G := by
  intro H A D s p x hx y hy u hu
  apply (mem_map_iff_mem hf).mp
  rw [map_commutatorElement, map_commutatorElement]
  exact h _ _ _ (s.map f) (p.map f) _ (mem_map_of_mem f hx)
    _ (mem_map_of_mem f hy) _ (mem_map_of_mem f hu)

end Images

section Preimages

variable {H A D : Subgroup J}

theorem Fixes.comap (f : G →* J) {x : G} (h : Fixes A D (f x)) :
    Fixes (A.comap f) (D.comap f) x := by
  intro u hu
  rw [mem_comap, map_commutatorElement]
  exact h (f u) hu

theorem Slice.comap (s : Slice H A D) (f : G →* J) :
    Slice (H.comap f) (A.comap f) (D.comap f) := by
  refine ⟨comap_mono s.da, comap_mono s.ah,
    (comap_mono s.na).trans (le_normalizer_comap f),
    (comap_mono s.nd).trans (le_normalizer_comap f), ?_, ?_⟩
  · intro u hu
    exact (s.ab (f u) hu).comap f
  · intro u hu
    rw [mem_comap, map_pow]
    exact s.five (f u) hu

theorem Pattern.comap (p : Pattern H A D) (f : G →* J) :
    Pattern (H.comap f) (A.comap f) (D.comap f) := by
  constructor
  · intro x hx
    apply Fixes.comap f
    rw [map_pow]
    exact p.fourth (f x) hx
  · intro x hx y hy
    rcases p.pairs (f x) hx (f y) hy with h | ⟨h, k⟩
    · left
      apply Fixes.comap f
      rw [map_commutatorElement]
      exact h
    · right
      constructor <;> apply Fixes.comap f <;>
        simp only [map_mul, map_commutatorElement, map_inv, map_pow]
      · exact h
      · exact k

theorem Quiet.comap (q : Quiet H A D) (f : G →* J) :
    Quiet (H.comap f) (A.comap f) (D.comap f) := by
  intro x hx y hy
  apply Fixes.comap f
  rw [map_commutatorElement]
  exact q (f x) hx (f y) hy

theorem Good.of_surjective (h : Good G) (f : G →* J) (hf : Function.Surjective f) :
    Good J := by
  intro H A D s p x hx y hy u hu
  obtain ⟨x, rfl⟩ := hf x
  obtain ⟨y, rfl⟩ := hf y
  obtain ⟨u, rfl⟩ := hf u
  have hq := h _ _ _ (s.comap f) (p.comap f) x hx y hy u hu
  simpa only [mem_comap, map_commutatorElement] using hq

end Preimages

section Layers

variable {H A D : Subgroup G}

private theorem comm_mem_of_normalizes {x u : G}
    (hx : x ∈ normalizer D) (hu : u ∈ D) : ⁅x,u⁆ ∈ D := by
  rw [commutatorElement_def]
  exact D.mul_mem ((mem_normalizer_iff.mp hx u).mp hu) (D.inv_mem hu)

/-- When c fixes its difference v = [c,u] modulo D, iteration gives
[c^n,u] = v^n modulo D. D needs to be normalized only by c and v. -/
private theorem iterate_difference {c u : G} (hc : c ∈ normalizer D)
    (hv : ⁅c,u⁆ ∈ normalizer D) (h : ⁅c,⁅c,u⁆⁆ ∈ D) (n : ℕ) :
    ⁅c,⁅c,u⁆ ^ n⁆ ∈ D ∧ ⁅c ^ n,u⁆ * (⁅c,u⁆ ^ n)⁻¹ ∈ D := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ', commutatorElement_mul_right_eq_mul_conj]
      simpa only [mul_assoc] using D.mul_mem h ((mem_normalizer_iff.mp hv _).mp ih.1)
    · have he (a b v w : G) : a * b * a⁻¹ * v * (w * v)⁻¹ =
          a * (b * w⁻¹) * a⁻¹ * ⁅a,w⁆ := by
        rw [commutatorElement_def]
        group
      rw [pow_succ' c, pow_succ ⁅c,u⁆, commutatorElement_mul_left_eq_conj_mul, he]
      exact D.mul_mem ((mem_normalizer_iff.mp hc _).mp ih.2) ih.1

/-- A difference killed by both four and five vanishes in the section. -/
theorem Slice.fixes_of_twice {c : G} (s : Slice H A D) (hc : c ∈ H)
    (h : ∀ u ∈ A, ⁅c,⁅c,u⁆⁆ ∈ D) (h4 : Fixes A D (c ^ 4)) : Fixes A D c := by
  intro u hu
  have hv := comm_mem_of_normalizes (s.na hc) hu
  have ht := (iterate_difference (s.nd hc) (s.nd (s.ah hv)) (h u hu) 4).2
  have hi := (D.mul_mem_cancel_left (h4 u hu)).mp ht
  have h5 := s.five _ hv
  rw [show 5 = 4 + 1 from rfl, pow_succ] at h5
  exact (D.mul_mem_cancel_left (D.inv_mem_iff.mp hi)).mp h5

theorem Slice.fixes_of_layers {M : Subgroup G} {z : G} (s : Slice H A D)
    (hz : z ∈ H) (htop : Fixes A M z) (hbot : Fixes M D z)
    (h4 : Fixes A D (z ^ 4)) : Fixes A D z :=
  s.fixes_of_twice hz (fun u hu => hbot _ (htop u hu)) h4

private theorem comm_mem_ker (f : G →* J) (x : G) {u : G} (hu : u ∈ f.ker) :
    ⁅x,u⁆ ∈ f.ker := by
  rw [MonoidHom.mem_ker, map_commutatorElement, MonoidHom.mem_ker.mp hu,
    commutatorElement_one_right]

theorem Fixes.inf_ker {x : G} (h : Fixes A D x) (f : G →* J) :
    Fixes (A ⊓ f.ker) (D ⊓ f.ker) x :=
  fun u hu => ⟨h u hu.1, comm_mem_ker f x hu.2⟩

theorem Slice.inf_ker (s : Slice H A D) (f : G →* J) :
    Slice H (A ⊓ f.ker) (D ⊓ f.ker) := by
  refine ⟨inf_le_inf_right _ s.da, inf_le_left.trans s.ah, ?_, ?_,
    fun u hu => (s.ab u hu.1).inf_ker f,
    fun u hu => ⟨s.five u hu.1, f.ker.pow_mem hu.2 5⟩⟩
  · exact (le_inf s.na le_normalizer_of_normal).trans inf_normalizer_le_normalizer_inf
  · exact (le_inf s.nd le_normalizer_of_normal).trans inf_normalizer_le_normalizer_inf

theorem Pattern.inf_ker (p : Pattern H A D) (f : G →* J) :
    Pattern H (A ⊓ f.ker) (D ⊓ f.ker) := by
  refine ⟨fun x hx => (p.fourth x hx).inf_ker f, ?_⟩
  intro x hx y hy
  rcases p.pairs x hx y hy with h | ⟨h, k⟩
  · exact Or.inl (h.inf_ker f)
  · exact Or.inr ⟨h.inf_ker f, k.inf_ker f⟩

/-- An element of A whose image is in the image of D can be written as an element
of D times an element of A in the kernel. -/
private theorem fixes_over_image {c v : G} (s : Slice H A D) (f : G →* J)
    (hc : c ∈ H) (hv : v ∈ A) (hfv : f v ∈ D.map f)
    (hk : Fixes (A ⊓ f.ker) (D ⊓ f.ker) c) : ⁅c,v⁆ ∈ D := by
  obtain ⟨d, hd, he⟩ := hfv
  have ht : d⁻¹ * v ∈ A ⊓ f.ker := by
    refine ⟨A.mul_mem (A.inv_mem (s.da hd)) hv, ?_⟩
    change f (d⁻¹ * v) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hct := (hk _ ht).1
  have hcd := comm_mem_of_normalizes (s.nd hc) hd
  have h : ⁅c,d * (d⁻¹ * v)⁆ ∈ D := by
    rw [commutatorElement_mul_right_eq_mul_conj]
    exact D.mul_mem (D.mul_mem (D.mul_mem hcd hd) hct) (D.inv_mem hd)
  rwa [mul_inv_cancel_left] at h

private theorem good_image (h : Good J) (f : G →* J) (s : Slice H A D)
    (p : Pattern H A D) {x y u : G} (hx : x ∈ H) (hy : y ∈ H) (hu : u ∈ A) :
    f ⁅⁅x,y⁆,u⁆ ∈ D.map f := by
  rw [map_commutatorElement, map_commutatorElement]
  exact h _ _ _ (s.map f) (p.map f) _ (mem_map_of_mem f hx)
    _ (mem_map_of_mem f hy) _ (mem_map_of_mem f hu)

/-- Use the first image for the quotient section and the second image for
the part in the kernel of the first projection. -/
theorem Good.of_jointly_injective {L : Type} [Group L] (h : Good J) (k : Good L)
    (f : G →* J) (g : G →* L)
    (hj : ∀ x y : G, f x = f y → g x = g y → x = y) : Good G := by
  intro H A D s p x hx y hy
  have hc : ⁅x,y⁆ ∈ H := by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  have hk : Fixes (A ⊓ f.ker) (D ⊓ f.ker) ⁅x,y⁆ := by
    intro u hu
    have ht := comm_mem_ker f ⁅x,y⁆ hu.2
    obtain ⟨z, hz, he⟩ := good_image k g (s.inf_ker f) (p.inf_ker f) hx hy hu
    have heq := hj z ⁅⁅x,y⁆,u⁆
      ((MonoidHom.mem_ker.mp hz.2).trans (MonoidHom.mem_ker.mp ht).symm) he
    exact heq ▸ hz
  refine s.fixes_of_twice hc ?_ (p.fourth _ hc)
  intro u hu
  exact fixes_over_image s f hc (comm_mem_of_normalizes (s.na hc) hu)
    (good_image h f s p hx hy hu) hk

theorem Good.prod (h : Good G) (k : Good J) : Good (G × J) :=
  h.of_jointly_injective k (MonoidHom.fst G J) (MonoidHom.snd G J)
    (fun _ _ h₁ h₂ => Prod.ext h₁ h₂)

end Layers

variable {H : Type} [Group H]

theorem F_of_injective [Finite G] [Finite H] (f : G →* H)
    (hf : Function.Injective f) (h : F H) : F G :=
  ⟨fun p hp hd => h.1 p hp (hd.trans (card_dvd_of_injective f hf)), h.2.of_injective f hf⟩

theorem F_of_surjective [Finite G] [Finite H] (f : G →* H)
    (hf : Function.Surjective f) (h : F G) : F H :=
  ⟨fun p hp hd => h.1 p hp (hd.trans (card_dvd_of_surjective hf)), h.2.of_surjective f hf⟩

theorem F_prod [Finite G] [Finite H] (h : F G) (k : F H) : F (G × H) := by
  refine ⟨?_, h.2.prod k.2⟩
  intro p hp hd
  rw [Nat.card_prod] at hd
  exact (hp.dvd_mul.mp hd).elim (h.1 p hp) (k.1 p hp)

end K1939
