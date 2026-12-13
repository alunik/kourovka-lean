import K1829.Prime
import K1829.ProjectSeed
import K1829.Tower

set_option autoImplicit false
namespace K1829
open Projection

variable {F : GClass} {p q r : ℕ}

/-- A first step in one direction, with the acting group of prime order. -/
def First (F : GClass) (p q : ℕ) : Prop :=
  ∀ (Q U : Type) [Group Q] [Group U] [Finite Q] [Finite U],
    IsPGroup q Q → Nat.card U = p → ∀ a : U →* MulAut Q, F (Q ⋊[a] U)

theorem Acts.first (hp : p.Prime) (ha : Acts F p q) : First F p q := by
  intro Q U _ _ _ _ hq hu
  have : Fact p.Prime := ⟨hp⟩
  exact ha Q U hq (IsPGroup.of_card (hu.trans (pow_one p).symm))
    (isCyclic_of_prime_card hu)

private theorem first_self (h : Rules F) (sp : Spec F p) : First F p p := by
  intro Q U _ _ _ _ hq hu a
  have : Fact p.Prime := ⟨sp.1⟩
  have : Finite (Q ⋊[a] U) := finiteSD _
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hq
  apply allP h sp
  apply IsPGroup.of_card (n := n+1)
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hn, hu, pow_succ]

/-- Transfer using a sum-zero module containing the given cyclic group. -/
private theorem via_prime (h : Rules F) (sp : Spec F p) (sr : Spec F r) (sq : Spec F q)
    (hpq : p ≠ q) (hpr : p ≠ r) (frp : First F r p) (frq : First F r q) : Acts F p q := by
  intro Q U _ _ _ _ hq hu cy a
  have : NeZero r := ⟨sr.1.ne_zero⟩
  let R := Multiplicative (ZMod r)
  have hR : Nat.card R = r := Nat.card_zmod _
  obtain ⟨V,_,_,hv,hc,φ,hfree,i,hi⟩ := augmentation sp.1 sr.1 hpr U R hu cy hR
  exact transfer h sp.1 sq.1 sr.1 hpq hpr (allP h sq) hv hc hR φ hfree (frp V R hv hR φ)
    (fun W _ _ hw => frq W R hw hR) hq hu cy i hi a

private theorem related_of_first (h : Rules F) (sp : Spec F p) (sq : Spec F q)
    (hne : p ≠ q) (f : First F p q) : Related F p q := by
  have qp := via_prime h sq sp sp hne.symm hne.symm f (first_self h sp)
  exact Or.inr ⟨via_prime h sp sq sq hne hne (qp.first sq.1) (first_self h sq), qp⟩

theorem trans_rule (h : Rules F) : TransRule F := by
  intro p r q sp sr sq pr rq
  rcases pr with e | ⟨pr,rp⟩
  · subst r
    exact rq
  rcases rq with e | ⟨rq,_⟩
  · subst q
    exact Or.inr ⟨pr,rp⟩
  by_cases e : p = q
  · exact Or.inl e
  by_cases e' : p = r
  · subst r
    exact related_of_first h sp sq e (rq.first sp.1)
  exact related_of_first h sp sq e
    ((via_prime h sp sr sq e e' (rp.first sr.1) (rq.first sr.1)).first sp.1)

theorem seed_rule (h : Rules F) : SeedRule F := by
  intro p q hp hq hn V P _ _ _ _ hv hc nt hP φ hfree him
  have : Fact q.Prime := ⟨hq⟩
  have hx := graph h hp hq hn hv hc nt hP φ hfree him
  have hd : q ∣ Nat.card V := hv.card_eq_or_dvd.resolve_left
    (ne_of_gt Finite.one_lt_card)
  have he : Nat.card (V ⋊[φ] P) = Nat.card V * p := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hP]
  have sp : Spec F p := ⟨hp,_,_,hx,by rw [he]; exact dvd_mul_left _ _⟩
  have sq : Spec F q := ⟨hq,_,_,hx,by rw [he]; exact dvd_mul_of_dvd_left hd _⟩
  have fq : First F q p := by
    intro Q U _ _ _ _ hQ hU a
    obtain ⟨B,hb⟩ := Sylow.exists_subgroup_card_pow_prime (G := V) q (n := 1) (by simpa using hd)
    rw [pow_one] at hb
    let e : U ≃* B := mulEquivOfPrimeCardEq hU hb
    have hu := IsPGroup.of_card (hU.trans (pow_one q).symm)
    exact transfer h hq hp hp hn.symm hn.symm (allP h sp) hv hc hP φ hfree hx
      (fun W _ _ hw => first_self h sp W P hw hP) hQ hu (isCyclic_of_prime_card hU)
      (B.subtype.comp e.toMonoidHom) ((Subgroup.subtype_injective B).comp e.injective) a
  exact Or.inr (And.symm ((related_of_first h sq sp hn.symm fq).resolve_left hn.symm))

end K1829
