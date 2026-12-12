import Mader.Stabilize
import Mader.Divisible
import Mader.FiniteSocle

set_option autoImplicit false
universe u
namespace Mader

variable {A : Type u} [AddCommGroup A] {p : ℕ}

/-- Zero out the finite prefix. -/
private def cutPrefix (n : ℕ) : Seq A →+ Seq A where
  toFun x i := if i < n then 0 else x i
  map_zero' := by funext i; simp
  map_add' x y := by
    funext i
    by_cases hi : i < n <;> simp [hi]

private theorem cutPrefix_eq (n : ℕ) (x : Seq A) (hx : Tail n x) :
    cutPrefix n x = x := by
  funext i
  show (if i < n then 0 else x i) = x i
  split
  · exact (hx i ‹i < n›).symm
  · rfl

private theorem cutPrefix_equivariant (n m : ℕ) (h : Map A) (he : Equivariant h) :
    Equivariant (m • h.comp (cutPrefix n)) := by
  intro g x
  have aux : cutPrefix n (fun i => g.comp (x i)) =
      fun i => g.comp (cutPrefix n x i) := by
    funext i
    by_cases hi : i < n <;> simp [cutPrefix, hi]
  rw [AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, aux, he, map_nsmul]

/-- Descend one exponent at a time, passing to a smaller tail at each step. -/
private theorem bounded_tail (hs : SocleSlender p A) (h : Map A) (he : Equivariant h)
    (m : ℕ) (hm : ∃ n, ∀ x, Tail n x → (p ^ m) • h x = 0) : KillsTail h := by
  induction m with
  | zero => simpa [KillsTail] using hm
  | succ m ih =>
    obtain ⟨n, hn⟩ := hm
    let k : Map A := (p ^ m) • h.comp (cutPrefix n)
    have hk (x : Seq A) : p • k x = 0 := by
      have ht : Tail n (cutPrefix n x) := by
        intro i hi
        simp [cutPrefix, hi]
      have hz := hn (cutPrefix n x) ht
      rw [pow_succ', mul_smul] at hz
      simpa only [k, AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply] using hz
    obtain ⟨l, hl⟩ := hs k (cutPrefix_equivariant n (p ^ m) h he) hk
    apply ih
    refine ⟨l+n, ?_⟩
    intro x hx
    have hl' : Tail l x := fun i hi => hx i (by omega)
    have hn' : Tail n x := fun i hi => hx i (by omega)
    have hz := hl x hl'
    simpa only [k, AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply,
      cutPrefix_eq n x hn'] using hz

private theorem pow_roots (D : AddSubgroup A)
    (hd : ∀ a ∈ D, ∃ b ∈ D, p • b = a) (n : ℕ) :
    ∀ a ∈ D, ∃ b ∈ D, (p ^ n) • b = a := by
  induction n with
  | zero =>
    intro a ha
    exact ⟨a, ha, by simp⟩
  | succ n ih =>
    intro a ha
    obtain ⟨b, hb, eb⟩ := hd a ha
    obtain ⟨c, hc, ec⟩ := ih b hb
    exact ⟨c, hc, by rw [pow_succ', mul_smul, ec, eb]⟩

/-- A p-divisible subgroup of the image is already in the image of every tail. -/
private theorem divisible_in_tails (ha : Primary p A) (h : Map A) (he : Equivariant h)
    (D : AddSubgroup A) (hd : ∀ a ∈ D, ∃ b ∈ D, p • b = a)
    (hD : ∀ a ∈ D, ∃ x, h x = a) :
    ∀ n, ∀ a ∈ D, ∃ t, Tail n t ∧ h t = a := by
  intro n
  induction n with
  | zero =>
    intro a hmem
    obtain ⟨x, hx⟩ := hD a hmem
    exact ⟨x, fun i hi => (Nat.not_lt_zero i hi).elim, hx⟩
  | succ n ih =>
    intro a hmem
    let e : Seq A := fun i => if i = n then AddMonoidHom.id A else 0
    obtain ⟨k, hk⟩ := ha (h e)
    obtain ⟨b, hb, eb⟩ := pow_roots D hd k a hmem
    obtain ⟨x, hx, ex⟩ := ih b hb
    let d : Seq A := fun i => (x n).comp (e i)
    have ed : (p ^ k) • h d = 0 := by
      rw [show h d = (x n) (h e) from he (x n) e, ← map_nsmul, hk, map_zero]
    refine ⟨(p ^ k) • (x - d), ?_, ?_⟩
    · intro i hi
      have eq : x i = d i := by
        by_cases ei : i = n
        · subst i
          simp [d, e]
        · simp [d, e, ei, hx i (by omega)]
      rw [Pi.smul_apply, Pi.sub_apply, eq, sub_self, smul_zero]
    · rw [map_nsmul, map_sub, smul_sub, ex, eb, ed, sub_zero]

/-- Slenderness for maps whose images lie in the socle implies endo-slenderness
of the entire primary group. -/
theorem socle_slender (hp : p.Prime) (ha : Primary p A) (hs : SocleSlender p A) :
    EndoSlender A := by
  classical
  intro h he
  obtain ⟨m, hm⟩ := stabilize ha h
  let D : AddSubgroup A :=
    { carrier := {a | ∃ x : Seq A, (p ^ m) • h x = a}
      zero_mem' := ⟨0, by rw [map_zero, smul_zero]⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x+y, by rw [map_add, smul_add]⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨-x, by rw [map_neg, smul_neg]⟩ }
  have hd : ∀ a ∈ D, ∃ b ∈ D, p • b = a := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hm x
    exact ⟨_, ⟨y, rfl⟩, hy.symm⟩
  have hD : ∀ g : Op A, ∀ a ∈ D, g a ∈ D := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨fun i => g.comp (x i), by rw [he, map_nsmul]⟩
  by_cases hf : Set.Finite {a : A | a ∈ D ∧ p • a = 0}
  · have hz := finite_socle hp ha hs D hD hf
    apply bounded_tail hs h he m
    exact ⟨0, fun x _ => hz _ ⟨x, rfl⟩⟩
  · have him : ∀ a ∈ D, ∃ x, h x = a := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(p ^ m) • x, map_nsmul h _ _⟩
    exact (infinite_divisible hp ha D hd hf h he
      (divisible_in_tails ha h he D hd him)).elim

end Mader
