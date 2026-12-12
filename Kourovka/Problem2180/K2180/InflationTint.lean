import K2180.InflationVivid
import K2180.InflationGerm

/-! Thickening each digit stream by a copy of the rationals makes
every fixed sample point interior to a fixed interval. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation

open Filter Set Topology

variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

theorem cmp_mono {u : X → Y} (h : StrictMono u) (x y : X) :
    cmp (u x) (u y) = cmp x y := by
  rcases lt_trichotomy x y with a|a|a
  · exact ((cmp_eq_lt_iff _ _).mpr (h a)).trans ((cmp_eq_lt_iff _ _).mpr a).symm
  · rw [a]; simp
  · exact ((cmp_eq_gt_iff _ _).mpr (h a)).trans ((cmp_eq_gt_iff _ _).mpr a).symm

theorem fixed_zpow {f : X ≃o X} {x : X} (h : f x = x) (n : ℤ) :
    (f ^ n) x = x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i ih => rw [zpow_add,zpow_one]; exact (congrArg (f ^ (i:ℤ)) h).trans ih
  | pred i ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one]
    have hi : f⁻¹ x = x := by
      apply f.injective
      exact (f.apply_symm_apply x).trans h.symm
    exact (congrArg (f ^ (-(i:ℤ))) hi).trans ih

theorem orbit_interior {f : X ≃o X} {x y : X}
    (h : ∀ n : ℤ, (f ^ n) x ≤ y) (k : ∃ n : ℤ, (f ^ n) x = y) :
    f x = x ∧ x = y := by
  obtain ⟨n,rfl⟩ := k
  have a := h (n+1)
  have b := h (n-1)
  rw [zpow_add,zpow_one] at a
  rw [sub_eq_add_neg,zpow_add,zpow_neg_one] at b
  have ha : f x ≤ x := (f ^ n).le_iff_le.mp a
  have hb : f.symm x ≤ x := (f ^ n).le_iff_le.mp b
  have hf : f x = x := le_antisymm ha (f.symm_apply_le.mp hb)
  exact ⟨hf,(fixed_zpow hf n).symm⟩

theorem Rich.sides {f : X ≃o X} (r : Rich f) (s : Flanked f)
    (x : X) (c : Ordering) :
    (∃ a, a < x ∧ cmp (f a) a = c) ∧ (∃ b, x < b ∧ cmp (f b) b = c) := by
  obtain ⟨⟨a,l,ha⟩,⟨b,h,hb⟩⟩ := s x
  obtain ⟨d,u,hd⟩ := (s b).2
  obtain ⟨i,_,hi,H⟩ := r a x (fun n => (fixed_zpow ha n).trans_lt l) c
  obtain ⟨j,hj,_,K⟩ := r b d (fun n => (fixed_zpow hb n).trans_lt u) c
  exact ⟨⟨i,hi,H⟩,⟨j,h.trans hj,K⟩⟩

instance ctLex {T : Type} [Countable T] : Countable (Lex T) := ofLex.injective.countable

namespace Tint

variable (e : X ×ₗ ℚ ≃o ℚ)

def pt (x : X) (r : ℚ) := e (toLex (x,r))

theorem all (t : ℚ) : ∃ x r, t = pt e x r :=
  ⟨(ofLex (e.symm t)).1,(ofLex (e.symm t)).2,(e.apply_symm_apply t).symm⟩

theorem lt {x y : X} {r s : ℚ} :
    pt e x r < pt e y s ↔ x < y ∨ x = y ∧ r < s := by
  rw [pt,pt,e.lt_iff_lt,Prod.Lex.toLex_lt_toLex]

theorem left {x y : X} {r s : ℚ} (a : pt e x r ≤ pt e y s) : x ≤ y :=
  Prod.Lex.monotone_fst _ _ (e.le_iff_le.mp a)

theorem mono (r : ℚ) : StrictMono (fun x => pt e x r) :=
  fun _ _ h => (lt e).mpr (.inl h)

variable {G : Type} [Group G] (ρ : Act G X)

def direct (g : G) (t : ℚ) :=
  pt e (ρ g (ofLex (e.symm t)).1) (ofLex (e.symm t)).2

theorem direct_pt (g : G) (x : X) (r : ℚ) :
    direct e ρ g (pt e x r) = pt e (ρ g x) r := by
  unfold direct pt
  rw [OrderIso.symm_apply_apply]; rfl

theorem direct_mul (g h : G) (t : ℚ) :
    direct e ρ (g*h) t = direct e ρ g (direct e ρ h t) := by
  obtain ⟨x,r,rfl⟩ := all e t
  rw [direct_pt,direct_pt,direct_pt,act_mul]

theorem direct_one (t : ℚ) : direct e ρ 1 t = t := by
  obtain ⟨x,r,rfl⟩ := all e t
  rw [direct_pt,act_one]

theorem strict (g : G) : StrictMono (direct e ρ g) := by
  intro t u
  obtain ⟨x,r,rfl⟩ := all e t
  obtain ⟨y,s,rfl⟩ := all e u
  rw [direct_pt,direct_pt,lt,lt,(ρ g).lt_iff_lt,(ρ g).injective.eq_iff]
  exact id

def act : Act G ℚ :=
  MonoidHom.mk' (fun g => {
    toFun := direct e ρ g
    invFun := direct e ρ g⁻¹
    left_inv x := by rw [← direct_mul,inv_mul_cancel,direct_one]
    right_inv x := by rw [← direct_mul,mul_inv_cancel,direct_one]
    map_rel_iff' := (strict e ρ g).le_iff_le
  } : G → ℚ ≃o ℚ) (fun g h => OrderIso.ext (funext (direct_mul e ρ g h)))

theorem at_pt (g : G) (x : X) (r : ℚ) :
    act e ρ g (pt e x r) = pt e (ρ g x) r := direct_pt e ρ g x r

theorem at_cmp (g : G) (x : X) (r : ℚ) :
    cmp (act e ρ g (pt e x r)) (pt e x r) = cmp (ρ g x) x := by
  rw [at_pt]
  exact cmp_mono (mono e r) _ _

theorem vivid (g : G) (h : Rich (ρ g)) (s : Flanked (ρ g)) : Vivid (act e ρ g) := by
  constructor
  · intro t c
    obtain ⟨x,r,rfl⟩ := all e t
    obtain ⟨⟨a,ha,u⟩,⟨b,hb,v⟩⟩ := h.sides s x c
    exact ⟨⟨pt e a r,mono e r ha,(at_cmp e ρ g a r).trans u⟩,
      ⟨pt e b r,mono e r hb,(at_cmp e ρ g b r).trans v⟩⟩
  · intro t u htu hw c
    obtain ⟨x,r,rfl⟩ := all e t
    obtain ⟨y,z,rfl⟩ := all e u
    obtain ⟨w,⟨l,k⟩,hw⟩ := hw
    obtain ⟨v,b,rfl⟩ := all e w
    have hn (n : ℤ) : (ρ g ^ n) x ≤ y := by
      have a := htu n
      rw [← map_zpow,at_pt,map_zpow] at a
      exact left e a.le
    have hs (n : ℤ) : (ρ g ^ n) x < y := by
      apply lt_of_le_of_ne (hn n)
      intro he
      obtain ⟨hf,rfl⟩ := orbit_interior hn ⟨n,he⟩
      have a : x = v := le_antisymm (left e l) (left e k)
      subst v
      exact hw (by rw [at_pt,hf])
    obtain ⟨a,ha,ka,ea⟩ := h x y hs c
    exact ⟨pt e a r, (lt e).mpr (.inl ha), (lt e).mpr (.inl ka),
      (at_cmp e ρ g a r).trans ea⟩
  · intro t ht
    obtain ⟨x,r,rfl⟩ := all e t
    rw [at_pt] at ht
    have hf := (mono e r).injective ht
    obtain ⟨a,ha⟩ := exists_lt r
    obtain ⟨b,hb⟩ := exists_gt r
    refine ⟨pt e x a,pt e x b,(lt e).mpr (.inr ⟨rfl,ha⟩),(lt e).mpr (.inr ⟨rfl,hb⟩),?_⟩
    intro w hw
    obtain ⟨y,u,rfl⟩ := all e w
    have hh : x = y := le_antisymm (left e hw.1.le) (left e hw.2.le)
    subst y
    rw [at_pt,hf]

end Tint

structure Tinted {G : Type} [Group G] (ρ : Act G ℝ) (p : ℝ) where
  act : Act G ℚ
  kernel : ∀ g : G, (ρ g =ᶠ[𝓝 p] id) → act g = 1
  vivid : ∀ g : G, ¬ (ρ g =ᶠ[𝓝 p] id) → Vivid (act g)

theorem tinted {G : Type} [Group G] [Countable G] (ρ : Act G ℝ) (p : ℝ)
    (hp : ∀ g : G, ρ g p = p) : Nonempty (Tinted ρ p) := by
  obtain ⟨F⟩ := Positive.fiber ρ p hp
  obtain ⟨e⟩ := Order.iso_of_countable_dense (F.X ×ₗ ℚ) ℚ
  refine ⟨⟨Tint.act e F.act,fun g hg => ?_,fun g hg =>
    Tint.vivid e F.act g (F.rich g hg) (F.sides g)⟩⟩
  apply OrderIso.ext; funext t
  obtain ⟨x,r,rfl⟩ := Tint.all e t
  rw [Tint.at_pt,F.kernel g hg]; rfl

#print axioms tinted
end K2180.Inflation
