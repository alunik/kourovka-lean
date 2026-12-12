import Mathlib

/-! A two-sided alphabet for a countable group with a left order.  The lower
cuts make the upper end of every cyclic orbit a fixed digit. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation

open Set

variable {G : Type} [Group G]
abbrev Act (G X : Type) [Group G] [LinearOrder X] := G →* (X ≃o X)

theorem act_mul {X : Type} [LinearOrder X] (ρ : Act G X) (g h : G) (x : X) :
    ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul]; rfl

@[simp] theorem act_one {X : Type} [LinearOrder X] (ρ : Act G X) (x : X) :
    ρ 1 x = x := by rw [map_one]; rfl

variable {X : Type} [LinearOrder X]

def restrictAct (ρ : Act G X) (S : Set X) (hs : ∀ g x, x ∈ S → ρ g x ∈ S) :
    Act G S := MonoidHom.mk' (fun g => {
      toFun x := ⟨ρ g x, hs g _ x.2⟩
      invFun x := ⟨ρ g⁻¹ x, hs g⁻¹ _ x.2⟩
      left_inv x := Subtype.ext (by change ρ g⁻¹ (ρ g x) = _; rw [← act_mul, inv_mul_cancel,act_one])
      right_inv x := Subtype.ext (by change ρ g (ρ g⁻¹ x) = _; rw [← act_mul, mul_inv_cancel,act_one])
      map_rel_iff' := fun {a b} => (ρ g).le_iff_le
    } : G → S ≃o S) (by
      intro a b
      ext x
      exact act_mul ρ a b x)

structure Alphabet (G : Type) [Group G] where
  D : Type
  lin : LinearOrder D
  ct : Countable D
  act : Act G D
  lo : D
  mid : D
  hi : D
  lo_le : ∀ x, lo ≤ x
  le_hi : ∀ x, x ≤ hi
  lo_lt : lo < mid
  lt_hi : mid < hi
  fix_lo : ∀ g, act g lo = lo
  fix_hi : ∀ g, act g hi = hi
  fix_mid : ∀ g, act g mid = mid
  moves : ∀ g : G, g ≠ 1 → (∃ x, x < act g x) ∧ (∃ x, act g x < x)
  gap : ∀ g : G, ∀ a b, (∀ n : ℤ, act (g ^ n) a ≤ b) →
    ∃ z, a ≤ z ∧ z ≤ b ∧ act g z = z

attribute [instance] Alphabet.lin Alphabet.ct

namespace Cuts
variable [LinearOrder G] [MulLeftMono G]
abbrev Letters (G : Type) := G ⊕ₗ Gᵒᵈ
abbrev Cut (G : Type) [LinearOrder G] := LowerSet (Letters G)

def raw (g : G) : Letters G ≃o Letters G :=
  (OrderIso.mulLeft g).sumLexCongr (OrderIso.mulLeft g).dual

def action : Act G (Cut G) :=
  MonoidHom.mk' (fun g => LowerSet.map (raw g)) (by
    intro a b
    ext s x
    change x ∈ LowerSet.map (raw (a*b)) s ↔ x ∈ LowerSet.map (raw a) (LowerSet.map (raw b) s)
    simp only [LowerSet.mem_map]
    suffices (raw (a*b)).symm x = (raw b).symm ((raw a).symm x) by rw [this]
    apply (raw (a*b)).injective
    rw [OrderIso.apply_symm_apply]
    have aux (y : Letters G) : raw (a*b) y = raw a (raw b y) := by
      obtain ⟨y,rfl⟩ := toLex.surjective y
      cases y with
      | inl v => exact congrArg (fun z : G => toLex (Sum.inl z)) (mul_assoc a b v)
      | inr v => exact congrArg (fun z : G => toLex (Sum.inr (OrderDual.toDual z))) (mul_assoc a b (OrderDual.ofDual v))
    rw [aux,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply])

def l (a : G) : Cut G := LowerSet.Iic (toLex (Sum.inl a))
def r (a : G) : Cut G := LowerSet.Iic (toLex (Sum.inr (OrderDual.toDual a)))

theorem act_l (g a : G) : action g (l a) = l (g*a) :=
  LowerSet.map_Iic (raw g) _
theorem act_r (g a : G) : action g (r a) = r (g*a) :=
  LowerSet.map_Iic (raw g) _

theorem left_strict (a b : G) (h : a < b) : l a < l b :=
  LowerSet.Iic_strictMono (Letters G) (Sum.Lex.inl h)
theorem right_strict (a b : G) (h : a < b) : r b < r a :=
  LowerSet.Iic_strictMono (Letters G) (Sum.Lex.inr (show OrderDual.toDual b < OrderDual.toDual a from h))

def center : Cut G := ⨆ g : G, l g

theorem center_lo : ⊥ < center (G := G) :=
  (show ⊥ < l (1:G) from LowerSet.bot_lt_Iic).trans_le (le_iSup l 1)

theorem center_hi : center (G := G) < ⊤ := by
  let p := (toLex (Sum.inr (OrderDual.toDual (1:G))) : Letters G)
  apply lt_of_le_of_lt (b := LowerSet.Iio p)
  · refine iSup_le (fun a => ?_)
    exact LowerSet.Iic_le.mpr (show toLex (Sum.inl a) < p from Sum.Lex.inl_lt_inr _ _)
  · apply lt_top_iff_ne_top.mpr
    intro h
    have : p ∈ LowerSet.Iio p := h.symm ▸ (show p ∈ (⊤ : Cut G) from trivial)
    exact lt_irrefl p this

theorem fix_center (g : G) : action g center = center := by
  rw [center, OrderIso.map_iSup]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rw [act_l]
    exact le_iSup l _
  · refine iSup_le fun a => le_iSup_of_le (g⁻¹*a) ?_
    rw [act_l, mul_inv_cancel_left]

def peak (g : G) (a : Cut G) : Cut G := ⨆ n : ℤ, action (g ^ n) a

theorem fix_peak (g : G) (a : Cut G) : action g (peak g a) = peak g a := by
  rw [peak,OrderIso.map_iSup]
  apply le_antisymm
  · refine iSup_le fun n => le_iSup_of_le (n+1) ?_
    rw [← act_mul, zpow_add, zpow_one, (Commute.self_zpow g n).eq]
  · refine iSup_le fun n => le_iSup_of_le (n-1) ?_
    rw [← act_mul, (Commute.self_zpow g (n-1)).eq, ← zpow_add_one, sub_add_cancel]

def step : G ⊕ G → Cut G → Cut G
  | .inl g => action g
  | .inr g => peak g

def seed : Fin 3 ⊕ Bool → Cut G
  | .inl i => ![⊥,center,⊤] i
  | .inr b => if b then l 1 else r 1

def digits (G : Type) [Group G] [LinearOrder G] [MulLeftMono G] : Set (Cut G) :=
  Set.range (fun p : List (G ⊕ G) × (Fin 3 ⊕ Bool) => p.1.foldr step (seed p.2))

theorem closed (i : G ⊕ G) {a : Cut G} (h : a ∈ digits G) : step i a ∈ digits G := by
  obtain ⟨⟨s,z⟩,rfl⟩ := h
  exact ⟨(i::s,z),rfl⟩

theorem acts (g : G) (a : Cut G) (h : a ∈ digits G) : action g a ∈ digits G :=
  closed (.inl g) h

def alphabet (G : Type) [Group G] [LinearOrder G] [MulLeftMono G] [Countable G] :
    Alphabet G where
  D := digits G
  lin := inferInstance
  ct := (Set.countable_range _).to_subtype
  act := restrictAct action (digits G) acts
  lo := ⟨⊥, (show ⊥ ∈ digits G from ⟨([], .inl 0), rfl⟩)⟩
  mid := ⟨center, (show center ∈ digits G from ⟨([], .inl 1), rfl⟩)⟩
  hi := ⟨⊤, (show ⊤ ∈ digits G from ⟨([], .inl 2), rfl⟩)⟩
  lo_le _ := bot_le (α := Cut G)
  le_hi _ := le_top (α := Cut G)
  lo_lt := center_lo
  lt_hi := center_hi
  fix_lo g := Subtype.ext (map_bot (action g))
  fix_hi g := Subtype.ext (map_top (action g))
  fix_mid g := Subtype.ext (fix_center g)
  moves g hg := by
    have hl : l (1:G) ∈ digits G := ⟨([], .inr true),rfl⟩
    have hr : r (1:G) ∈ digits G := ⟨([], .inr false),rfl⟩
    have ha : action g (l 1) = l g := by rw [act_l, mul_one]
    have hb : action g (r 1) = r g := by rw [act_r, mul_one]
    rcases lt_or_gt_of_ne hg with h | h
    · refine ⟨⟨⟨_,hr⟩,?_⟩,⟨⟨_,hl⟩,?_⟩⟩
      · change r 1 < action g (r 1)
        rw [hb]; exact right_strict _ _ h
      · change action g (l 1) < l 1
        rw [ha]; exact left_strict _ _ h
    · refine ⟨⟨⟨_,hl⟩,?_⟩,⟨⟨_,hr⟩,?_⟩⟩
      · change l 1 < action g (l 1)
        rw [ha]; exact left_strict _ _ h
      · change action g (r 1) < r 1
        rw [hb]; exact right_strict _ _ h
  gap g a b h := by
    refine ⟨⟨peak g a,closed (.inr g) a.2⟩, ?_, (show peak g a ≤ b.val from iSup_le fun n => h n), Subtype.ext (fix_peak g a)⟩
    change a.val ≤ peak g a
    exact le_iSup_of_le (0:ℤ) (by simp)
end Cuts

#print axioms Cuts.alphabet
end K2180.Inflation
