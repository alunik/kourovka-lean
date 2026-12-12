import K1252.Basic

set_option autoImplicit false
namespace K1252
variable {ι : Type} {G H : Type} [Group G] [Lattice G] [Group H] [Lattice H]

/-- A group homomorphism that also preserves both lattice operations. -/
def PreservesLattice (f : G →* H) : Prop :=
  (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧ (∀ a b, f (a ⊓ b) = f a ⊓ f b)

/-- Universal property in the category of all lattice-ordered groups. -/
def FreeOn (x : ι → G) : Prop :=
  ∀ {A : Type} [Group A] [Lattice A] [MulLeftMono A] [MulRightMono A]
    (a : ι → A), ∃! f : G →* A, PreservesLattice f ∧ ∀ i, f (x i) = a i

def Hopfian (G : Type) [Group G] [Lattice G] : Prop :=
  ∀ f : G →* G, PreservesLattice f → Function.Surjective f → Function.Injective f

theorem eval_map {f : G →* H} (hf : PreservesLattice f) (x : ι → G) (t : Term ι) :
    f (t.eval x) = t.eval (f ∘ x) := by
  induction t <;> simp_all [Term.eval, hf.1, hf.2]

variable [MulLeftMono G] [MulRightMono G] {x : ι → G}

theorem FreeOn.generates (hx : FreeOn x) (a : G) : ∃ t : Term ι, t.eval x = a := by
  let D : Subgroup G := {
    carrier := Set.range (Term.eval x)
    one_mem' := ⟨.one, rfl⟩
    mul_mem' := by
      rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨.mul s t, rfl⟩
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨.inv s, rfl⟩ }
  letI : Lattice D := Subtype.lattice (P := fun b => b ∈ D)
    (by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨.sup s t, rfl⟩)
    (by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨.inf s t, rfl⟩)
  letI : MulLeftMono D := ⟨fun c {_ _} h => mul_le_mul_right (α := G) h c.val⟩
  letI : MulRightMono D := ⟨fun c {_ _} h => mul_le_mul_left (α := G) h c.val⟩
  let u : ι → D := fun i => ⟨x i, .intro (.var i) rfl⟩
  obtain ⟨f, ⟨hf, hfx⟩, _⟩ := hx u
  have eq : D.subtype.comp f = MonoidHom.id G := by
    apply (hx x).unique
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact fun b c => congrArg Subtype.val (hf.1 b c)
      · exact fun b c => congrArg Subtype.val (hf.2 b c)
      · exact fun i => congrArg Subtype.val (hfx i)
    · exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  have ha : (f a).val = a := DFunLike.congr_fun eq a
  exact ha ▸ (f a).property

theorem hopfian_of_directFinite (hx : FreeOn x) (hd : DirectFinite ι) : Hopfian G := by
  intro f hf onto
  choose T ht using fun i => hx.generates (f (x i))
  choose a ha using fun i => onto (x i)
  choose S hs using fun i => hx.generates (a i)
  have split : Split T S := by
    intro A _ _ _ _ y
    obtain ⟨g, ⟨hg, hgy⟩, _⟩ := hx y
    have eq : g ∘ f ∘ x = run T y := by
      funext i
      change g (f (x i)) = (T i).eval y
      rw [← ht, eval_map hg, show g ∘ x = y from funext hgy]
    funext i
    change (S i).eval (run T y) = y i
    rw [← eq, ← eval_map hg, ← eval_map hf, hs, ha, hgy]
  have inv := hd T S split x
  have invf : run T (run S x) = x := inv
  obtain ⟨g, ⟨hg, hgy⟩, _⟩ := hx (run S x)
  have left : g.comp f = MonoidHom.id G := by
    apply (hx x).unique
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro b c; simp only [MonoidHom.comp_apply, hf.1, hg.1]
      · intro b c; simp only [MonoidHom.comp_apply, hf.2, hg.2]
      · intro i
        change g (f (x i)) = x i
        rw [← ht, eval_map hg, show g ∘ x = run S x from funext hgy]
        exact congrFun invf i
    · exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  exact Function.LeftInverse.injective (g := g) (f := f) fun b => DFunLike.congr_fun left b

end K1252
