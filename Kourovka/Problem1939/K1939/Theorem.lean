import K1939.Statement
import K1939.Burnside
import K1939.Example
import K1939.Lift
import K1939.Obstruction
import K1939.Super
import K1939.Transfer

set_option autoImplicit false
open Subgroup
namespace K1939
variable {G : Type} [Group G] [Finite G]

theorem proper_super (hc : Critical F G) (h : TwoFive G)
    (L : Subgroup G) (hl : L ≠ ⊤) : Super L := by
  obtain ⟨P,T,hn,pat⟩ := critical_lift hc h
  let R := (P : Subgroup G).subgroupOf L
  have hr : R.Normal := by unfold R; infer_instance
  have hp : IsPGroup 5 R := P.isPGroup.comap_of_ker_isPGroup L.subtype
    (IsPGroup.ker_isPGroup_of_injective Subtype.coe_injective)
  have hq : IsPGroup 2 (L ⧸ R) := quotient_two h P hn L
  apply super_of_local R hr hp hq
  intro A D s ar tr
  obtain ⟨Y⟩ := Sylow.nonempty (p := 2) (G := L)
  obtain ⟨S,hS⟩ := Y.exists_comap_subtype_eq
  have q : Pattern (Y : Subgroup L) R ⊥ := by
    have a := (pattern_sylow hn pat S).comap L.subtype
    rw [hS, MonoidHom.comap_bot, ker_subtype] at a
    exact a
  have p := section_pattern hr hq s ar tr Y q
  exact ⟨(hc.2 _ hl).2 _ _ _ s p, fun x => p.fourth x trivial⟩

theorem critical_dichotomy (hc : Critical F G) :
    (Nat.card G).Prime ∨ Critical Super G := by
  by_cases h : TwoFive G
  · obtain ⟨A,D,s,p,b⟩ := Lift.bad_section hc h
    exact Or.inr ⟨fun hs => b (quiet_of_super hs s p), proper_super hc h⟩
  exact Or.inl (prime_of_outside hc h)

/-- A negative answer to Kamornikov's question. -/
theorem kourovka_19_39 : Counterexample := by
  obtain ⟨X,gX,fX,hq,hx⟩ := failure
  refine ⟨F, ⟨⟨X ⧸ frattini X, inferInstance, inferInstance, hq⟩, ?_, ?_, ?_, ?_⟩,
    fun _ _ _ hc => critical_dichotomy hc, fun sat => hx (sat X hq)⟩
  · exact fun _ _ _ hf => soluble_twoFive hf.1
  · exact fun _ _ _ _ _ _ f hi => F_of_injective f hi
  · exact fun _ _ _ _ _ _ f hs => F_of_surjective f hs
  · exact fun _ _ _ _ _ _ => F_prod

end K1939
