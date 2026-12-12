import K1150.Bijection
import K1150.Pullback

/-! Classification of all abstract middle-group isomorphisms in Mader's scheme. -/
set_option autoImplicit false

namespace K1150

theorem kourovka_11_50.{w,u,v} {A : Type u} {C : Type v} [AddCommGroup A] [AddCommGroup C]
    (n : ℕ) (_hn : 0 < n) (ha : ∀ a : A, n • a = 0 → a = 0)
    (f g : C →+ A ⧸ multiples n A) :
    Realizes.{w,u,v} n A C ∧
    ∃ e : ((middle n f ≃+ middle n g) ≃
      {t : Triple n (A × C) // Matches (middle n f) (middle n g) t}),
      ∀ h, Represents h (e h).val ∧ HasBound (e h).val :=
  ⟨realizes.{w,u,v} n A C ha, classify (middle_contains n f) (middle_contains n g)⟩

end K1150
