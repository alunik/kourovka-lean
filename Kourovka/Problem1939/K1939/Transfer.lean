import K1939.Closure
import K1939.Factors
set_option autoImplicit false
open scoped commutatorElement Pointwise
open Subgroup
namespace K1939
variable {G : Type} [Group G] [Finite G]

lemma pattern_sylow {P : Subgroup G} (hn : P.Normal)
    {T : Sylow 2 G} (h : Pattern (T : Subgroup G) P ⊥) (Y : Sylow 2 G) :
    Pattern (Y : Subgroup G) P ⊥ := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G T Y
  have eq := Subgroup.mem_normalizer_iff_map_conj_eq.mp
    (show g ∈ normalizer P from le_normalizer_of_normal (mem_top g))
  have a := h.map (MulAut.conj g).toMonoidHom
  change P.map (MulAut.conj g).toMonoidHom = P at eq
  rw [Subgroup.map_bot, eq] at a
  exact a

lemma quotient_two (h : TwoFive G) (P : Sylow 5 G) (hn : (P : Subgroup G).Normal)
    (L : Subgroup G) : IsPGroup 2 (L ⧸ (P : Subgroup G).subgroupOf L) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply IsPGroup.iff_card.mpr
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro q hq hd
  have hi : q ∣ (P : Subgroup G).index := hd.trans (relIndex_dvd_index_of_normal _ _)
  exact (h q hq (hi.trans (index_dvd_card _))).resolve_right (fun e => P.not_dvd_index (e ▸ hi))

lemma section_pattern {R A D : Subgroup G} (hr : R.Normal) (hq : IsPGroup 2 (G ⧸ R))
    (s : Slice ⊤ A D) (ar : A ≤ R) (tr : ∀ x ∈ R, Fixes A D x)
    (Y : Sylow 2 G) (p : Pattern (Y : Subgroup G) R ⊥) : Pattern ⊤ A D := by
  let f := QuotientGroup.mk' R
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have htop : (Y : Subgroup G).map f = ⊤ :=
    (Y.mapSurjective hf).maximal_isPGroup.eq_of_le (hq.to_subgroup _) le_top
  have lift (x : G) : ∃ a ∈ (Y : Subgroup G), f a = f x := by
    change f x ∈ (Y : Subgroup G).map f
    rw [htop]
    trivial
  have transfer (a x : G) (e : f a = f x) (ha : Fixes R ⊥ a) : Fixes A D x := by
    have hx : x*a⁻¹ ∈ R := by
      apply (QuotientGroup.eq_one_iff _).mp
      change f (x*a⁻¹) = 1
      rw [map_mul, map_inv, e, mul_inv_cancel]
    have fa : Fixes A D a := fun u hu => (show (⊥ : Subgroup G) ≤ D from bot_le) (ha u (ar hu))
    simpa using prod_fixes s (mem_top _) (tr _ hx) fa
  constructor
  · intro x _
    obtain ⟨a,ha,e⟩ := lift x
    exact transfer (a^4) _ (by rw [map_pow, map_pow, e]) (p.fourth _ ha)
  intro x _ y _
  obtain ⟨a,ha,ea⟩ := lift x
  obtain ⟨b,hb,eb⟩ := lift y
  rcases p.pairs a ha b hb with c | ⟨u,v⟩
  · exact Or.inl (transfer ⁅a,b⁆ _ (by simp only [map_commutatorElement, ea, eb]) c)
  · right
    refine ⟨transfer _ _ ?_ u, transfer _ _ ?_ v⟩ <;>
      simp only [map_mul, map_inv, map_pow, map_commutatorElement, ea, eb]

end K1939
