import K1829.PrimeSeed
import K1829.PrimeWreath
import K1829.PrimeAugment

set_option autoImplicit false
namespace K1829

/-- A group of order p in the class gives its iterated regular wreath powers.
The regular representation embeds any p-group in a Sylow subgroup of a
symmetric group of prime-power degree, and that Sylow subgroup is such a power. -/
theorem allP {F : GClass} (h : Rules F) {p : ℕ} (hp : Spec F p) : AllP F p := by
  obtain ⟨hpr,L,inst,hL,hd⟩ := hp
  have : Fact p.Prime := ⟨hpr⟩
  have := h.finite hL
  obtain ⟨P,instP,hP,hpc⟩ := PrimeAux.seed h hpr hL hd
  have := h.finite hP
  intro G _ _ hG
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hG
  let e := Equiv.Perm.subgroupOfMulAction G G
  obtain ⟨S,hs⟩ := (hG.of_equiv e).exists_le_sylow
  have hS : F S := h.iso (Sylow.mulEquivIteratedWreathProduct p n G hn P hpc S).symm
    (PrimeAux.iterated h hP hpc n)
  have hk := PrimeAux.subP h hS S.isPGroup ((MulAction.toPermHom G G).range.subgroupOf (S : Subgroup _))
  exact h.iso ((Subgroup.subgroupOfEquivOfLe hs).trans e.symm) hk

end K1829
