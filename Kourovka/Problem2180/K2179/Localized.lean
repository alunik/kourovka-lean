import Mathlib

/-!
# Local commutators on the line

At a positive site (n,true) use n+t and at a negative site (n,false) use n-t.
The small open window J has pairwise disjoint images at *all* oriented sites.
The input placements may instead use the much larger fixed window I₀.
-/

namespace K2179.Localized

open Set
open scoped commutatorElement
noncomputable section

abbrev Line := ℝ ≃o ℝ
abbrev Site := ℤ × Bool

def chart (p : Site) (t : ℝ) : ℝ :=
  (p.1 : ℝ) + if p.2 then t else -t

def shift (k : ℤ) (p : Site) : Site :=
  (p.1 + if p.2 then k else -k, p.2)

def J : Set ℝ := Ioo (1 / 4) (3 / 8)
def I₀ : Set ℝ := Ioo (-2) 2

def translate (k : ℤ) (g : Line) : Line where
  toFun t := g (t + k) - k
  invFun t := g.symm (t + k) - k
  left_inv t := by simp
  right_inv t := by simp
  map_rel_iff' := by
    intro a b
    change g (a + k) - k ≤ g (b + k) - k ↔ a ≤ b
    simp

theorem chart_shift (p : Site) (k : ℤ) (t : ℝ) :
    chart (shift k p) (t - k) = chart p t := by
  rcases p with ⟨n, b⟩
  cases b <;> simp [chart, shift]
  ring

theorem shift_cancel (p : Site) (k : ℤ) : shift k (shift (-k) p) = p := by
  rcases p with ⟨n, b⟩
  cases b <;> simp [shift]

theorem J_sub (k : ℤ) (h₁ : -1 ≤ k) (h₂ : k ≤ 1) {t : ℝ} (ht : t ∈ J) :
    t - (k : ℝ) ∈ I₀ := by
  have hl : (-1 : ℝ) ≤ k := by exact_mod_cast h₁
  have hu : (k : ℝ) ≤ 1 := by exact_mod_cast h₂
  change 1 / 4 < t ∧ t < 3 / 8 at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem J_subset : J ⊆ I₀ := by
  intro t ht
  simpa using J_sub 0 (by decide) (by decide) ht

/-- Different oriented sites have disjoint copies of J, including opposite
orientations at the same integer center. -/
theorem chart_unique {p q : Site} {t u : ℝ} (ht : t ∈ J) (hu : u ∈ J)
    (e : chart p t = chart q u) : p = q := by
  rcases p with ⟨n, b⟩
  rcases q with ⟨m, c⟩
  change 1 / 4 < t ∧ t < 3 / 8 at ht
  change 1 / 4 < u ∧ u < 3 / 8 at hu
  have hnm : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
      cases b <;> cases c <;> simp only [chart, Bool.false_eq_true, ite_false, ite_true] at e <;>
        linarith [ht.1, ht.2, hu.1, hu.2]
    · exact h
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      cases b <;> cases c <;> simp only [chart, Bool.false_eq_true, ite_false, ite_true] at e <;>
        linarith [ht.1, ht.2, hu.1, hu.2]
  subst m
  cases b <;> cases c <;> first | rfl | (simp [chart] at e; linarith [ht.1, hu.1])

def region (C : Set Site) (I : Set ℝ) : Set ℝ :=
  {x | ∃ p ∈ C, ∃ t ∈ I, chart p t = x}

def Supported (I : Set ℝ) (f : Line) : Prop :=
  ∀ x ∉ I, f x = x

def Induces (I : Set ℝ) (p : Site) (f F : Line) : Prop :=
  ∀ t ∈ I, F (chart p t) = chart p (f t)

/-- F implements f on the copies selected by C and is the identity elsewhere. -/
structure Placed (C : Set Site) (I : Set ℝ) (f F : Line) : Prop where
  supp : Supported I f
  inside : ∀ p ∈ C, Induces I p f F
  outside : Supported (region C I) F

variable {I K : Set ℝ} {C D : Set Site} {p : Site} {f g F G : Line} {k : ℤ}

theorem Supported.one (I : Set ℝ) : Supported I 1 := fun _ _ => rfl

theorem Supported.maps (h : Supported I f) {t : ℝ} (ht : t ∈ I) : f t ∈ I := by
  by_contra hn
  exact hn ((f.injective (h (f t) hn)).symm ▸ ht)

theorem Supported.mul (h : Supported I f) (k : Supported I g) : Supported I (f * g) := by
  intro t ht
  change f (g t) = t
  rw [k t ht, h t ht]

theorem Supported.inv (h : Supported I f) : Supported I f⁻¹ := by
  intro t ht
  apply f.injective
  exact (f.apply_symm_apply t).trans (h t ht).symm

theorem Supported.comm (h : Supported I f) (k : Supported I g) : Supported I ⁅f, g⁆ := by
  rw [commutatorElement_def]
  exact ((h.mul k).mul h.inv).mul k.inv

theorem Induces.mul (hf : Induces I p f F) (hg : Induces I p g G) (sg : Supported I g) :
    Induces I p (f * g) (F * G) := by
  intro t ht
  change F (G (chart p t)) = chart p (f (g t))
  rw [hg _ ht, hf _ (sg.maps ht)]

theorem Induces.inv (hf : Induces I p f F) (sf : Supported I f) :
    Induces I p f⁻¹ F⁻¹ := by
  intro t ht
  apply F.injective
  rw [hf _ (sf.inv.maps ht)]
  change F (F.symm (chart p t)) = chart p (f (f.symm t))
  rw [F.apply_symm_apply, f.apply_symm_apply]

theorem Induces.comm (hf : Induces I p f F) (hg : Induces I p g G)
    (sf : Supported I f) (sg : Supported I g) : Induces I p ⁅f, g⁆ ⁅F, G⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  exact ((hf.mul hg sg).mul (hf.inv sf) sf.inv).mul (hg.inv sg) sg.inv

theorem Placed.one (C : Set Site) (I : Set ℝ) : Placed C I 1 1 :=
  ⟨Supported.one _, fun _ _ _ _ => rfl, Supported.one _⟩

theorem Placed.mul (h : Placed C I f F) (l : Placed C I g G) : Placed C I (f*g) (F*G) :=
  ⟨h.supp.mul l.supp, fun p hp => (h.inside p hp).mul (l.inside p hp) l.supp,
    h.outside.mul l.outside⟩

theorem Placed.inv (h : Placed C I f F) : Placed C I f⁻¹ F⁻¹ :=
  ⟨h.supp.inv, fun p hp => (h.inside p hp).inv h.supp, h.outside.inv⟩

/-- A placement on a large window already realizes a smaller supported map. -/
theorem Placed.shrink (h : Placed C I f F) (sub : K ⊆ I) (sf : Supported K f) :
    Placed C K f F := by
  refine ⟨sf, fun p hp t ht => h.inside p hp t (sub ht), ?_⟩
  intro x hx
  by_cases hi : x ∈ region C I
  · obtain ⟨p, hp, t, ht, rfl⟩ := hi
    rw [h.inside p hp t ht, sf t (fun h' => hx ⟨p, hp, t, h', rfl⟩)]
  · exact h.outside x hi

/-- Move the second selector into the coordinate system of the first. -/
theorem Placed.shifted (h : Placed D I (translate k g) G)
    (sub : ∀ t ∈ K, t - (k : ℝ) ∈ I) (sg : Supported K g) :
    Placed (shift k ⁻¹' D) K g G := by
  refine ⟨sg, ?_, ?_⟩
  · intro p hp t ht
    calc
      G (chart p t) = G (chart (shift k p) (t - k)) := by rw [chart_shift]
      _ = chart (shift k p) (translate k g (t - k)) :=
        h.inside _ hp _ (sub _ ht)
      _ = chart p (g t) := by
        change chart (shift k p) (g (t - k + k) - k) = _
        rw [sub_add_cancel, chart_shift]
  · intro x hx
    by_cases hi : x ∈ region D I
    · obtain ⟨p, hp, t, ht, rfl⟩ := hi
      have hu : t + k ∉ K := by
        intro hu
        apply hx
        exact ⟨shift (-k) p, show shift k (shift (-k) p) ∈ D by rwa [shift_cancel],
          t + k, hu, by simpa using chart_shift p (-k) t⟩
      rw [h.inside p hp _ ht]
      change chart p (g (t + k) - k) = chart p t
      rw [sg _ hu, add_sub_cancel_right]
    · exact h.outside _ hi

/-- A missing site has its whole small copy fixed. -/
theorem Placed.missing (h : Placed C J f F) (hp : p ∉ C) : Induces J p 1 F := by
  intro t ht
  apply h.outside
  rintro ⟨q, hq, u, hu, e⟩
  exact hp (chart_unique hu ht e ▸ hq)

theorem Placed.inter (h : Placed C J f F) (l : Placed D J g G) :
    Placed (C ∩ D) J ⁅f, g⁆ ⁅F, G⁆ := by
  refine ⟨h.supp.comm l.supp, fun p hp =>
    (h.inside p hp.1).comm (l.inside p hp.2) h.supp l.supp, ?_⟩
  intro x hx
  by_cases hc : x ∈ region C J
  · obtain ⟨p, hp, t, ht, rfl⟩ := hc
    have hn : p ∉ D := fun hd => hx ⟨p, ⟨hp, hd⟩, t, ht, rfl⟩
    have he := (h.inside p hp).comm (l.missing hn) h.supp (Supported.one J)
    rw [commutatorElement_one_right] at he
    exact he t ht
  by_cases hd : x ∈ region D J
  · obtain ⟨p, hp, t, ht, rfl⟩ := hd
    have hn : p ∉ C := fun hc => hx ⟨p, ⟨hc, hp⟩, t, ht, rfl⟩
    have he := (h.missing hn).comm (l.inside p hp) (Supported.one J) l.supp
    rw [commutatorElement_one_left] at he
    exact he t ht
  rw [commutatorElement_def]
  change F (G (F⁻¹ (G⁻¹ x))) = x
  rw [l.outside.inv x hd, h.outside.inv x hc, l.outside x hd, h.outside x hc]

/-- Realizable local actions form a subgroup. This includes finite products
of commutators, with the same selector. -/
def realized (Γ : Subgroup Line) (C : Set Site) (I : Set ℝ) : Subgroup Line where
  carrier := {f | ∃ F ∈ Γ, Placed C I f F}
  one_mem' := ⟨1, Γ.one_mem, Placed.one _ _⟩
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F*G, Γ.mul_mem hF hG, hf.mul hg⟩
  inv_mem' := by
    rintro f ⟨F, hF, hf⟩
    exact ⟨F⁻¹, Γ.inv_mem hF, hf.inv⟩

variable {Γ : Subgroup Line}

theorem mem_realized : f ∈ realized Γ C I ↔ ∃ F ∈ Γ, Placed C I f F := Iff.rfl

/-- The commutator vanishes on every site except the translated intersection.
No separation of the two selectors from one another is needed. -/
theorem localize (h₁ : -1 ≤ k) (h₂ : k ≤ 1)
    (sf : Supported J f) (sg : Supported J g)
    (hf : f ∈ realized Γ C I₀) (hg : translate k g ∈ realized Γ D I₀) :
    ⁅f, g⁆ ∈ realized Γ (C ∩ shift k ⁻¹' D) J := by
  obtain ⟨F, hF, h⟩ := mem_realized.mp hf
  obtain ⟨G, hG, l⟩ := mem_realized.mp hg
  have hFG : ⁅F, G⁆ ∈ Γ := by
    rw [commutatorElement_def]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hF hG) (Γ.inv_mem hF)) (Γ.inv_mem hG)
  exact ⟨⁅F,G⁆, hFG, (h.shrink J_subset sf).inter
    (l.shifted (fun _ ht => J_sub k h₁ h₂ ht) sg)⟩

theorem perfect_inter {H : Subgroup Line} [Group.IsPerfect H]
    (h₁ : -1 ≤ k) (h₂ : k ≤ 1) (hs : ∀ f ∈ H, Supported J f)
    (hc : H ≤ realized Γ C I₀) (hd : ∀ g ∈ H, translate k g ∈ realized Γ D I₀) :
    H ≤ realized Γ (C ∩ shift k ⁻¹' D) J := by
  have sub : ⁅H, H⁆ ≤ realized Γ (C ∩ shift k ⁻¹' D) J :=
    Subgroup.commutator_le.mpr fun f hf g hg =>
      localize h₁ h₂ (hs f hf) (hs g hg) (hc hf) (hd g hg)
  rwa [Subgroup.commutator_eq_self] at sub

/-- Distinct selected sites have disjoint images of I. -/
def Separated (C : Set Site) (I : Set ℝ) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ t ∈ I, ∀ u ∈ I, chart p t = chart q u → p = q

theorem Separated.mono (h : Separated C I) (sub : D ⊆ C) : Separated D I :=
  fun p hp q hq => h p (sub hp) q (sub hq)

theorem separated_I₀ (dist : ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
    p.1 + 4 ≤ q.1 ∨ q.1 + 4 ≤ p.1) : Separated C I₀ := by
  have bounds (p : Site) (t : ℝ) (ht : t ∈ I₀) :
      (p.1 : ℝ) - 2 < chart p t ∧ chart p t < (p.1 : ℝ) + 2 := by
    change -2 < t ∧ t < 2 at ht
    unfold chart
    split <;> constructor <;> linarith [ht.1, ht.2]
  intro p hp q hq t ht u hu e
  by_contra hne
  obtain ⟨pt, tp⟩ := bounds p t ht
  obtain ⟨qu, uq⟩ := bounds q u hu
  rcases dist p hp q hq hne with h | h
  · have : (p.1 : ℝ) + 4 ≤ q.1 := by exact_mod_cast h
    linarith
  · have : (q.1 : ℝ) + 4 ≤ p.1 := by exact_mod_cast h
    linarith

theorem chart_injective (p : Site) : Function.Injective (chart p) := by
  intro x y e
  rcases p with ⟨n, b⟩
  cases b <;> simpa [chart] using e

/-- On separated copies, extending the declared window adds only fixed points. -/
theorem Placed.enlarge (h : Placed C K f F) (sub : K ⊆ I) (sep : Separated C I) :
    Placed C I f F := by
  refine ⟨fun x hx => h.supp x (fun h' => hx (sub h')), ?_, ?_⟩
  · intro p hp t ht
    by_cases hk : t ∈ K
    · exact h.inside p hp t hk
    rw [h.supp _ hk]
    apply h.outside
    rintro ⟨q, hq, u, hu, e⟩
    obtain rfl := sep q hq p hp u (sub hu) t ht e
    exact hk (chart_injective _ e ▸ hu)
  · intro x hx
    apply h.outside
    rintro ⟨p, hp, t, ht, rfl⟩
    exact hx ⟨p, hp, t, sub ht, rfl⟩

/-- A coordinate change on a larger selector conjugates any action placed
on a subselector. Off the subselector the two coordinate changes cancel. -/
theorem Placed.conj_sub (h : Placed C I f F) (l : Placed D I g G) (sub : D ⊆ C) :
    Placed D I (f⁻¹ * g * f) (F⁻¹ * G * F) := by
  refine ⟨(h.supp.inv.mul l.supp).mul h.supp, ?_, ?_⟩
  · intro p hp
    exact ((h.inv.inside p (sub hp)).mul (l.inside p hp) l.supp).mul
      (h.inside p (sub hp)) h.supp
  · intro x hx
    have hn : F x ∉ region D I := by
      rintro ⟨p, hp, t, ht, e⟩
      apply hx
      refine ⟨p, hp, f⁻¹ t, h.supp.inv.maps ht, ?_⟩
      rw [← h.inv.inside p (sub hp) t ht, e]
      exact F.symm_apply_apply x
    change F.symm (G (F x)) = x
    rw [l.outside _ hn, F.symm_apply_apply]

/-- Close the intersection step on the original window. H is the large
local group and K is a perfect subgroup supported in J. The input hypotheses
on H and K do not mention the intersection selector. -/
theorem selector_inter {H K : Subgroup Line} [Group.IsPerfect K]
    (h₁ : -1 ≤ k) (h₂ : k ≤ 1) (sep : Separated C I₀)
    (small : K ≤ H) (supp : ∀ f ∈ K, Supported J f)
    (moves : ∀ g ∈ K, translate k g ∈ H)
    (compress : ∀ f ∈ H, ∃ a ∈ H, a * f * a⁻¹ ∈ K)
    (hc : H ≤ realized Γ C I₀) (hd : H ≤ realized Γ D I₀) :
    H ≤ realized Γ (C ∩ shift k ⁻¹' D) I₀ := by
  have sub : C ∩ shift k ⁻¹' D ⊆ C := inter_subset_left
  have localK : K ≤ realized Γ (C ∩ shift k ⁻¹' D) J :=
    perfect_inter h₁ h₂ supp (small.trans hc) (fun g hg => hd (moves g hg))
  intro f hf
  obtain ⟨a, ha, hmem⟩ := compress f hf
  obtain ⟨A, hA, pa⟩ := mem_realized.mp (hc ha)
  obtain ⟨F, hF, pf⟩ := mem_realized.mp (localK hmem)
  have pulled := pa.conj_sub (pf.enlarge J_subset (sep.mono sub)) sub
  have ea : a⁻¹ * (a * f * a⁻¹) * a = f := by group
  rw [ea] at pulled
  exact ⟨A⁻¹ * F * A, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hA) hF) hA, pulled⟩

#print axioms localize
#print axioms perfect_inter
#print axioms selector_inter

end
end K2179.Localized
