import Mathlib

/-! Common notation for the separating words and interfaces for the concrete constructions. -/
namespace K544

def cmt {G : Type} [Group G] (a b : G) := a*b*a⁻¹*b⁻¹
def pc {G : Type} [Group G] (n : ℕ) (r s : ℕ → G) : G :=
  ((List.range n).map (fun i => cmt (r i) (s i))).prod
def bc {G : Type} [Group G] (n : ℕ) (t : G) (g : ℕ → G) : G :=
  (List.range (4*n)).foldl (fun a i => cmt a (g i)) t
def mark {G : Type} [Group G] (n : ℕ) (t : G) (g r s : ℕ → G) : G :=
  cmt (bc n t g) (pc n r s * bc n t g * (pc n r s)⁻¹)
def Hit {G : Type} [Group G] (n : ℕ) (w : G) : Prop := ∃ (t : G) (g r s : ℕ → G), mark n t g r s = w
structure Detect (k : ℕ) (G : Type) [Group G] : Prop where
  exp : ∀ x : G, x^16 = 1
  sq : ∀ {i : ℕ} {x : G}, 0 < i → Hit i x → x*x = 1
  comm : ∀ {i j : ℕ} {x y : G}, 0 < i → 0 < j → Hit i x → Hit j y → x*y = y*x
  off : ∀ {i : ℕ} {x : G}, 0 < i → i ≠ k → Hit i x → x = 1
  on : ∃ x : G, Hit k x ∧ x ≠ 1
abbrev D (k : ℕ) := (Fin (2*k) → ZMod 2) × (Fin (2*k) → ZMod 2)
structure Actor (k : ℕ) (H : Type) [Group H] where
  π : H →* Multiplicative (D k)
  onto : Function.Surjective π
  d : H
  dn : d ≠ 1
  dk : π d = 1
  cent : ∀ h : H, π h = 1 → ∀ a : H, h*a = a*h
  invol : ∀ h : H, π h = 1 → h*h = 1
  short : ∀ (n : ℕ) (r s : ℕ → H), n < k → pc n r s ≠ d
  full : ∃ r s : ℕ → H, pc k r s = d
structure Layer {k : ℕ} {H : Type} [Group H] (A : Actor k H) (K : Type) [Group K] where
  p : K →* H
  onto : Function.Surjective p
  exp : ∀ b : K, b ^ 16 = 1
  R : K → D k → ZMod 2
  lamp : ∃ b : K, p b = 1 ∧ ∀ x : D k, R b x = if x = 0 then 1 else 0
  diff : ∀ b a : K, p b = 1 → ∀ x : D k, R (cmt b a) x = R b x + R b (x + (A.π (p a)).toAdd)
  test : ∀ b a : K, p b = 1 → A.π (p a) = 1 → (cmt b (a*b*a⁻¹) ≠ 1 ↔ p a = A.d ∧ R b ≠ 0)
  sq : ∀ b c : K, p b = 1 → p c = 1 → cmt b c * cmt b c = 1
  comm : ∀ b c x y : K, p b = 1 → p c = 1 → p x = 1 → p y = 1 → cmt b c * cmt x y = cmt x y * cmt b c
structure Wreath (H : Type) [Group H] where
  G : Type
  [grp : Group G]
  p : G →* H
  onto : Function.Surjective p
  comm : ∀ a b : G, p a = 1 → p b = 1 → a*b = b*a
  cube : ∀ a : G, p a = 1 → a^3 = 1
  shift : ∀ x : G, p x ≠ 1 → ∃ a : G, p a = 1 ∧ cmt x a ≠ 1
attribute [instance] Wreath.grp

variable {G H : Type} [Group G] [Group H]

theorem map_cmt (f : G →* H) (a b : G) : f (cmt a b) = cmt (f a) (f b) := by
  simp [cmt]

theorem map_pc (f : G →* H) (n : ℕ) (r s : ℕ → G) : f (pc n r s) = pc n (f ∘ r) (f ∘ s) := by
  simp [pc, map_list_prod, List.map_map, Function.comp_def, map_cmt]

theorem map_bc (f : G →* H) (n : ℕ) (t : G) (g : ℕ → G) : f (bc n t g) = bc n (f t) (f ∘ g) := by
  unfold bc
  induction List.range (4*n) generalizing t with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, ih, map_cmt, Function.comp_apply]

theorem map_mark (f : G →* H) (n : ℕ) (t : G) (g r s : ℕ → G) :
    f (mark n t g r s) = mark n (f t) (f ∘ g) (f ∘ r) (f ∘ s) := by
  simp only [mark, map_cmt, map_mul, map_inv, map_bc, map_pc]

theorem Hit.map {n : ℕ} {x : G} (hx : Hit n x) (f : G →* H) : Hit n (f x) := by
  obtain ⟨t,g,r,s,rfl⟩ := hx
  exact ⟨_,_,_,_,(map_mark f n t g r s).symm⟩

end K544
