import K1169.Completion

set_option autoImplicit false
namespace K1169
open Equiv
universe u
variable {X : Type u} {a b c x y z : X} {G D : Subgroup (Perm X)} {r g : Perm X}

def stable (D : Subgroup (Perm X)) (e : Set X) : Prop := ∀ d ∈ D, carries d e e
def outside (D : Subgroup (Perm X)) (e : Set X) (c : X) : Prop :=
  ∀ z ∉ e, ∃ d ∈ D, d c = z

theorem inBall (h : g ∈ D) (r : Perm X) : g ∈ ball D r := Or.inl h

theorem ballInv : ∀ t ∈ ball D r, t⁻¹ ∈ ball D r := by
  rintro t (ht|⟨d,hd,s,hs,h|h⟩)
  · exact Or.inl (D.inv_mem ht)
  · subst t
    exact Or.inr ⟨_, D.inv_mem hs, _, D.inv_mem hd, Or.inr (by
      rw [mul_inv_rev, mul_inv_rev, mul_assoc])⟩
  · subst t
    exact Or.inr ⟨_, D.inv_mem hs, _, D.inv_mem hd, Or.inl (by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc])⟩

theorem ballRight {d : Perm X} (hg : g ∈ ball D r) (hd : d ∈ D) :
    g * d ∈ ball D r := by
  rcases hg with h | ⟨u, hu, v, hv, h|h⟩
  · exact Or.inl (D.mul_mem h hd)
  · subst g
    exact Or.inr ⟨u, hu, _, D.mul_mem hv hd, Or.inl (mul_assoc _ _ _)⟩
  · subst g
    exact Or.inr ⟨u, hu, _, D.mul_mem hv hd, Or.inr (mul_assoc _ _ _)⟩

theorem ballSub (h : ∀ d ∈ D, d ∈ G) (hr : r ∈ G) :
    ∀ t ∈ ball D r, t ∈ G := by
  rintro t (ht|⟨d,hd,s,hs,h'|h'⟩)
  · exact h t ht
  · rw [h']; exact G.mul_mem (G.mul_mem (h _ hd) hr) (h _ hs)
  · rw [h']; exact G.mul_mem (G.mul_mem (h _ hd) (G.inv_mem hr)) (h _ hs)

theorem cross {e : Set X} {d s t : Perm X}
    (hd : carries d e e) (ht : carries t e e)
    (hx : x ∈ e) (hy : y ∈ e) (hsx : s x ∈ e) (hsy : s y ∉ e) :
    meets e (d * s * t) ∧ ¬ carries (d * s * t) e e := by
  constructor
  · refine ⟨t⁻¹ x, (ht.inv x).mpr hx, ?_⟩
    change d (s (t (t.symm x))) ∈ e
    rw [apply_symm_apply, hd]
    exact hsx
  · intro h
    have ht' := (h _).mpr ((ht.inv y).mpr hy)
    change d (s (t (t.symm y))) ∈ e at ht'
    rw [apply_symm_apply, hd] at ht'
    exact hsy ht'

theorem geometry (ht : triple a b c) (hd : stable D (edge a b)) (hr : rotates a b c r)
    (hg : g ∈ ball D r) :
    meets (edge a b) g ∧ (carries g (edge a b) (edge a b) → g ∈ D) := by
  rcases hg with h|⟨d,hd',s,hs,h|h⟩
  · exact ⟨⟨a, left a b, (hd g h a).mpr (left a b)⟩, fun _ => h⟩
  · subst g
    have h' := cross (s := r) (hd _ hd') (hd _ hs) (left a b) (right a b)
      (by rw [hr.1]; exact right a b) (by rw [hr.2.1]; exact ht.2)
    exact ⟨h'.1, fun hp => (h'.2 hp).elim⟩
  · subst g
    have h' := cross (s := r⁻¹) (hd _ hd') (hd _ hs) (right a b) (left a b)
      (by rw [inv_at hr.1]; exact left a b) (by rw [inv_at hr.2.2]; exact ht.2)
    exact ⟨h'.1, fun hp => (h'.2 hp).elim⟩

theorem toOutside (hd : stable D (edge a b)) (ho : outside D (edge a b) c)
    (hr : rotates a b c r) (hx : x ∈ edge a b) (hy : y ∉ edge a b) :
    ∃ l ∈ ball D r, carries l (edge a b) (edge x y) := by
  obtain ⟨d, hD, hdy⟩ := ho y hy
  have hi := (hd d hD).inv
  rcases (hi x).mpr hx with ha|hb
  · have hdx : d a = x := by rw [← ha]; exact d.apply_symm_apply x
    refine ⟨d * r⁻¹, Or.inr ⟨d, hD, 1, D.one_mem, Or.inr (mul_one _).symm⟩, ?_⟩
    rw [flipEdge x y]
    apply carries.toEdge
    · rw [mul_at, inv_at hr.2.2, hdy]
    · rw [mul_at, inv_at hr.1, hdx]
  · have hdx : d b = x := by rw [← hb]; exact d.apply_symm_apply x
    refine ⟨d * r, Or.inr ⟨d, hD, 1, D.one_mem, Or.inl (mul_one _).symm⟩, ?_⟩
    apply carries.toEdge
    · rw [mul_at, hr.1, hdx]
    · rw [mul_at, hr.2.1, hdy]

theorem reach (hd : stable D (edge a b)) (ho : outside D (edge a b) c)
    (hr : rotates a b c r) (hne : x ≠ y) (hmeet : x ∈ edge a b ∨ y ∈ edge a b) :
    ∃ l ∈ ball D r, carries l (edge a b) (edge x y) := by
  by_cases hx : x ∈ edge a b
  · by_cases hy : y ∈ edge a b
    · refine ⟨1, inBall D.one_mem _, ?_⟩
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact (hne rfl).elim
      · exact carries.id _
      · rw [flipEdge]; exact carries.id _
      · exact (hne rfl).elim
    · exact toOutside hd ho hr hx hy
  · rw [flipEdge x y]
    exact toOutside hd ho hr (hmeet.resolve_left hx) hx

theorem covered (hd : stable D (edge a b)) (ho : outside D (edge a b) c)
    (hr : rotates a b c r) : cover a (edge a b) (ball D r) := by
  intro x
  by_cases h : a = x
  · subst x
    exact ⟨1, inBall D.one_mem _, left a b, left a b⟩
  obtain ⟨l, hl, hl'⟩ := reach hd ho hr h (Or.inl (left a b))
  exact ⟨l, hl, (hl'.inv a).mpr (left a x), (hl'.inv x).mpr (right a x)⟩

theorem baseFlag (hd : stable D (edge a b)) (ho : outside D (edge a b) c)
    (hr : rotates a b c r) (hL : ∀ l ∈ ball D r, l ∈ G) (ht : triple x y z) :
    ∃ g ∈ G, carries g (edge a b) (edge x y) ∧ g c = z := by
  obtain ⟨f, hf, _, hx⟩ := covered hd ho hr x
  obtain ⟨l, hl, he⟩ := reach hd ho hr (f.symm.injective.ne ht.1) (Or.inl hx)
  have hf' : carries f (edge (f.symm x) (f.symm y)) (edge x y) :=
    carries.toEdge (f.apply_symm_apply x) (f.apply_symm_apply y)
  have hu := hf'.mul he
  have hn : (f * l)⁻¹ z ∉ edge a b := fun hz => ht.2 ((hu.inv z).mp hz)
  obtain ⟨d, hD, hdz⟩ := ho _ hn
  refine ⟨f * l * d, G.mul_mem (G.mul_mem (hL _ hf) (hL _ hl))
      (hL _ (inBall hD r)), hu.mul (hd _ hD), ?_⟩
  rw [mul_at, hdz]
  exact (f * l).apply_symm_apply z

theorem flagFromBase (h : ∀ x y z, triple x y z →
    ∃ g ∈ G, carries g (edge a b) (edge x y) ∧ g c = z) : flags G := by
  intro i j k x y z hij hxy
  obtain ⟨u, hu, hu', huk⟩ := h i j k hij
  obtain ⟨v, hv, hv', hvz⟩ := h x y z hxy
  exact ⟨v * u⁻¹, G.mul_mem hv (G.inv_mem hu), hv'.mul hu'.inv,
    by rw [mul_at, inv_at huk, hvz]⟩

theorem construct (X : Type u) : construction X := by
  rintro a b c D r ⟨ht, hd, ho, hn, hr, hs⟩
  obtain ⟨G, hG, hrec⟩ := completeSquare (left a b) (inBall D.one_mem r) ballInv
    (fun _ hg => (geometry ht hd hr hg).1) (covered hd ho hr) hs
  have hL : ∀ l ∈ ball D r, l ∈ G := fun l hl => ((hrec l).mp hl).1
  have hstab : stab G D (edge a b) := by
    intro g
    refine ⟨fun hg => ⟨hL g (inBall hg r), hd g hg⟩, ?_⟩
    rintro ⟨hg, hp⟩
    have hm : meets (edge a b) g := ⟨a, left a b, (hp a).mpr (left a b)⟩
    exact (geometry ht hd hr ((hrec g).mpr ⟨hg, hm⟩)).2 hp
  refine ⟨G, hG, ⟨flagFromBase (fun _ _ _ h => baseFlag hd ho hr hL h), ?_⟩, hstab, hrec⟩
  intro hall
  obtain ⟨g, hg, ha, hb, hc⟩ := hall a b c b a c ht ht.swap
  have hp := carries.toEdge ha hb
  rw [flipEdge b a] at hp
  exact hn g ((hstab g).mpr ⟨hg, hp⟩) ha hb hc

/-- Either orientation on the base flag would give both orientations everywhere. -/
theorem noFlip (hG : target G) (ht : triple a b c)
    (hg : g ∈ G) (ha : g a = b) (hb : g b = a) (hc : g c = c) : False := by
  have fromBase (i j k : X) (h : triple i j k) :
      ∃ f ∈ G, f a = i ∧ f b = j ∧ f c = k := by
    obtain ⟨f, hf, he, hk⟩ := hG.1 a b c i j k ht h
    rcases he.casesPair ht.1 with h₁|h₂
    · exact ⟨f, hf, h₁.1, h₁.2, hk⟩
    · exact ⟨f * g, G.mul_mem hf hg, by rw [mul_at, ha, h₂.2],
        by rw [mul_at, hb, h₂.1], by rw [mul_at, hc, hk]⟩
  apply hG.2
  intro i j k p q s h₁ h₂
  obtain ⟨u,hu,hi,hj,hk⟩ := fromBase i j k h₁
  obtain ⟨v,hv,hp,hq,hs⟩ := fromBase p q s h₂
  exact ⟨v * u⁻¹, G.mul_mem hv (G.inv_mem hu), by rw [mul_at, inv_at hi, hp],
    by rw [mul_at, inv_at hj, hq], by rw [mul_at, inv_at hk, hs]⟩

theorem getRotation (hG : target G) (ht : triple a b c) :
    ∃ r ∈ G, rotates a b c r := by
  obtain ⟨r,hr,he,hc⟩ := hG.1 a b c b c a ht ht.cycle
  rcases he.casesPair ht.1 with h|h
  · exact ⟨r, hr, h.1, h.2, hc⟩
  · exact (noFlip hG ht.cycle.cycle hr hc h.1 h.2).elim

theorem recover (ht : triple a b c) (hD : stab G D (edge a b))
    (hd : stable D (edge a b)) (ho : outside D (edge a b) c)
    (hr : rotates a b c r) (hrG : r ∈ G) (hg : g ∈ G) (hm : meets (edge a b) g) :
    g ∈ ball D r := by
  have hmeet : g a ∈ edge a b ∨ g b ∈ edge a b := by
    obtain ⟨w, hw, hw'⟩ := hm
    rcases hw with rfl|rfl
    · exact Or.inl hw'
    · exact Or.inr hw'
  obtain ⟨l, hl, he⟩ := reach hd ho hr (g.injective.ne ht.1) hmeet
  have hlG := ballSub (D := D) (fun d h => ((hD d).mp h).1) hrG l hl
  have hge : carries g (edge a b) (edge (g a) (g b)) := carries.toEdge rfl rfl
  have hs := (hD (l⁻¹ * g)).mpr ⟨G.mul_mem (G.inv_mem hlG) hg, he.inv.mul hge⟩
  have h := ballRight hl hs
  rw [mul_inv_cancel_left] at h
  exact h

theorem exhaust (X : Type u) : exhaustion X := by
  intro G hG a b c ht
  let D : Subgroup (Perm X) := {
    carrier := {g | g ∈ G ∧ carries g (edge a b) (edge a b)}
    one_mem' := ⟨G.one_mem, carries.id _⟩
    mul_mem' := fun hu hv => ⟨G.mul_mem hu.1 hv.1, hu.2.mul hv.2⟩
    inv_mem' := fun hu => ⟨G.inv_mem hu.1, hu.2.inv⟩ }
  have hD : stab G D (edge a b) := fun _ => Iff.rfl
  have sub : ∀ d ∈ D, d ∈ G := fun d h => ((hD d).mp h).1
  have hd : stable D (edge a b) := fun d h => ((hD d).mp h).2
  have ho : outside D (edge a b) c := by
    intro z hz
    obtain ⟨d,hg,he,hz'⟩ := hG.1 a b c a b z ht ⟨ht.1, hz⟩
    exact ⟨d, (hD d).mpr ⟨hg,he⟩, hz'⟩
  refine ⟨D, hD, getRotation hG ht, ?_⟩
  intro r hrG hr
  have hL := ballSub sub hrG
  have localize (g : Perm X) (hg : g ∈ G) (hm : meets (edge a b) g) : g ∈ ball D r :=
    recover ht hD hd ho hr hrG hg hm
  refine ⟨⟨ht, hd, ho, fun d h => noFlip hG ht (sub d h), hr, ?_⟩, ?_⟩
  · intro u hu v hv
    exact localize _ (G.mul_mem (hL _ hu) (hL _ hv))
  · intro g
    constructor
    · intro hg
      obtain ⟨l,hl,_,hx⟩ := covered hd ho hr (g a)
      exact ⟨l, hl, l⁻¹ * g, localize _ (G.mul_mem (G.inv_mem (hL _ hl)) hg)
        ⟨a, left a b, hx⟩, mul_inv_cancel_left l g⟩
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact G.mul_mem (hL _ hu) (hL _ hv)

end K1169
