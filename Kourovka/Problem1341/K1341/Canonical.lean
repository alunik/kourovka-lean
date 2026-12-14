import K1341.Structure
import K1341.Coding
import K1341.Marker

/-! The particular marked group whose domain and four tables are exact.
Validity there implies genuine halting at input zero. -/

namespace K1341

open Nat.Partrec (Code)

private def machineGraph : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, x, y, z => x + y = z
  | 1, x, y, z => x * y = z
  | 2, x, y, z => Nat.pair x y = z
  | 3, x, y, z => z ∈ (Code.ofNatCode x).eval y
  | _, _, _, _ => False

/-- Surjectivity suffices for the universal Horn clauses to transfer. -/
private theorem transport_rules {X : Type} (o : X) (s : X → X)
    (Ad Mu Pa Ev : X → X → X → Prop) (f : ℕ → X) (hf : Function.Surjective f)
    (ho : o = f 0) (hs : ∀ n, s (f n) = f n.succ)
    (ha : ∀ x y z, Ad (f x) (f y) (f z) ↔ x + y = z)
    (hm : ∀ x y z, Mu (f x) (f y) (f z) ↔ x * y = z)
    (hp : ∀ x y z, Pa (f x) (f y) (f z) ↔ Nat.pair x y = z)
    (he : ∀ x y z, Ev (f x) (f y) (f z) ↔ z ∈ (Code.ofNatCode x).eval y) :
    Rules o s Ad Mu Pa Ev := by
  have hq (P : X → Prop) : (∀ x, P x) ↔ ∀ n, P (f n) := by
    refine ⟨fun h i => h _, fun h x => ?_⟩
    obtain ⟨i,rfl⟩ := hf x
    exact h i
  simp only [Rules, hq, ho, hs, ha, hm, hp, he]
  exact nat_rules

private def params {G : Type} (a b : G) (c : ℕ → G) : ℕ → G
  | 0 => a
  | 1 => b
  | i + 2 => c i

private theorem halts_in_model {G : Type} [Group G] {a b : G} {c : ℕ → G}
    (h : Realizes (samples machineGraph) a b c) (n : ℕ)
    (hv : ValidAt (params a b c) n) : ((Code.ofNatCode n).eval 0).Dom := by
  let v := params a b c
  have hd (x : G) : D v x ↔ ∃ k : ℕ, x = value a k := domain_iff h x
  have hz : value a 0 = a := by simp [value]
  have hn (k : ℕ) : value a k ^ 8 = value a k.succ := by
    simp [value, pow_succ, pow_mul]
  let f : ℕ → Subtype (D v) := fun k => ⟨value a k, (hd _).mpr ⟨k,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨k,hk⟩ := (hd x.val).mp x.property
    exact ⟨k,Subtype.ext hk.symm⟩
  have ho : D v (v 0) := (hd _).mpr ⟨0,hz.symm⟩
  have hs : Closed v := by
    intro x hx
    obtain ⟨k,rfl⟩ := (hd x).mp hx
    exact (hd _).mpr ⟨k.succ, hn k⟩
  have hr : Rules (zeroD v ho) (succD v hs)
      (table v 0) (table v 1) (table v 2) (table v 3) :=
    transport_rules _ _ _ _ _ _ f hf (Subtype.ext hz.symm)
      (fun k => Subtype.ext (hn k))
      (rel_iff h 0) (rel_iff h 1) (rel_iff h 2) (rel_iff h 3)
  obtain ⟨y,hy,he⟩ := hv ho hs hr
  obtain ⟨z,rfl⟩ := (hd y).mp hy
  have hx : z ∈ (Code.ofNatCode n).eval 0 := by
    apply (rel_iff h 3 n 0 z).mp
    rw [hz]
    exact he
  exact hx.elim fun d _ => d

theorem canonical (n : ℕ)
    (h : ∀ (H : Subgroup (Filter.Germ (Filter.hyperfilter ℕ).toFilter (FreeGroup ℕ)))
      (v : ℕ → H), ValidAt v n) : ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom := by
  obtain ⟨H,a,b,c,hm⟩ := marker (samples machineGraph)
  exact halts_in_model hm n (h H (params a b c))

end K1341
