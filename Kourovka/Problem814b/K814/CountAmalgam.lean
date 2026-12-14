import K814.Merge
import K814.Ambient

/-!
# Countable amalgams from finitely generated amalgams

Following the ascending-chain construction in Leinen, Proposition 9.2, extend
the two embeddings alternately. A free action on the fixed space of binary
sequences lets each completion contain its predecessor as an actual subgroup.
-/

namespace K814
namespace CountMerge

private theorem countFG (G : Type) [Group G] [fg : Group.FG G] : Countable G := by
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  exact hφ.countable

/-- A finitely generated completion with a chosen series and a free action. -/
private structure Frame where
  H : Subgroup P
  fg : H.FG
  ln : LN H
  free : FreeOn H
  r : H → H → Prop
  series : ISeries r

private theorem makeFrame {W : Type} [Group W] [Group.FG W] (hW : LN W)
    {r : W → W → Prop} (sr : ISeries r)
    (f : W →* P) (hf : Function.Injective f) (free : FreeOn f.range) :
    ∃ (b : Frame) (e : W →* b.H), Function.Injective e ∧
      (∀ x, (e x).val = f x) ∧ ∀ x y, b.r (e x) (e y) ↔ r x y := by
  let e := MonoidHom.ofInjective (f := f) hf
  let b : Frame := ⟨f.range, Group.fg_of_surjective f.rangeRestrict_surjective,
    hW.of_injective e.symm.toMonoidHom e.symm.injective, free, _,
    sr.pull e.symm.toMonoidHom e.symm.injective⟩
  refine ⟨b, e.toMonoidHom, e.injective, fun _ => rfl, ?_⟩
  intro x y
  change r (e.symm (e x)) (e.symm (e y)) ↔ r x y
  rw [e.symm_apply_apply, e.symm_apply_apply]

variable {U V : Type} [Group U] [Group V] {s : U → U → Prop} {t : V → V → Prop}

private structure Leg (s : U → U → Prop) (b : Frame) where
  D : Subgroup U
  fg : D.FG
  f : D →* b.H
  inj : Function.Injective f
  agrees : ∀ x y : D, b.r (f x) (f y) ↔ s x.val y.val

private def Leg.act {b : Frame} (p : Leg s b) : p.D →* P := b.H.subtype.comp p.f

private def Leg.Sub {b c : Frame} (p : Leg s b) (q : Leg s c) : Prop :=
  ∀ x : p.D, ∃ y : q.D, y.val = x.val ∧ q.act y = p.act x

private theorem Leg.trans {a b c : Frame} {p : Leg s a} {q : Leg s b} {w : Leg s c}
    (hp : p.Sub q) (hq : q.Sub w) : p.Sub w := by
  intro x
  obtain ⟨y, hy, fy⟩ := hp x
  obtain ⟨z, hz, fz⟩ := hq y
  exact ⟨z, hz.trans hy, fz.trans fy⟩

private theorem Leg.mem {b c : Frame} {p : Leg s b} {q : Leg s c}
    (hp : p.Sub q) {x : U} (hx : x ∈ p.D) : x ∈ q.D := by
  obtain ⟨y, hy, _⟩ := hp ⟨x, hx⟩
  exact (show y.val = x from hy) ▸ y.property

private structure Span (s : U → U → Prop) (t : V → V → Prop) where
  b : Frame
  l : Leg s b
  r : Leg t b

private def Span.Sub (a b : Span s t) : Prop :=
  a.b.H ≤ b.b.H ∧ a.l.Sub b.l ∧ a.r.Sub b.r

private theorem Span.trans {a b c : Span s t} (hab : a.Sub b) (hbc : b.Sub c) :
    a.Sub c :=
  ⟨hab.1.trans hbc.1, Leg.trans hab.2.1 hbc.2.1, Leg.trans hab.2.2 hbc.2.2⟩

/-- Start with the two images of the overlap. -/
private theorem seed (fa : FiniteAmalgam) (hu : LN U) (hv : LN V)
    (ss : ISeries s) (st : ISeries t) {A : Type} [Group A] [Group.FG A]
    (i : A →* U) (j : A →* V) (hi : Function.Injective i) (hj : Function.Injective j)
    (compat : ∀ x y, s (i x) (i y) ↔ t (j x) (j y)) :
    ∃ a : Span s t, ∀ x : A, ∃ (u : a.l.D) (v : a.r.D),
      u.val = i x ∧ v.val = j x ∧ a.l.act u = a.r.act v := by
  have fi : Group.FG i.range := Group.fg_of_surjective i.rangeRestrict_surjective
  have fj : Group.FG j.range := Group.fg_of_surjective j.rangeRestrict_surjective
  obtain ⟨W, _, _, r, f, g, hw, sr, hf, hg, eq, sf, sg⟩ :=
    fa (hu.of_injective i.range.subtype i.range.subtype_injective)
      (hv.of_injective j.range.subtype j.range.subtype_injective) _ _
      (ss.pull i.range.subtype i.range.subtype_injective)
      (st.pull j.range.subtype j.range.subtype_injective) i.rangeRestrict j.rangeRestrict
      (fun _ _ h => hi (congrArg Subtype.val h)) (fun _ _ h => hj (congrArg Subtype.val h))
      compat
  have : Countable W := countFG W
  obtain ⟨k, hk, free⟩ := initial (G := W)
  obtain ⟨b, e, he, _, se⟩ := makeFrame hw sr k hk free
  let l : Leg s b := ⟨i.range, fi, e.comp f, he.comp hf,
    fun x y => (se _ _).trans (sf x y)⟩
  let m : Leg t b := ⟨j.range, fj, e.comp g, he.comp hg,
    fun x y => (se _ _).trans (sg x y)⟩
  refine ⟨⟨b, l, m⟩, fun x => ⟨i.rangeRestrict x, j.rangeRestrict x, rfl, rfl, ?_⟩⟩
  exact congrArg (b.H.subtype.comp e) (eq x)

/-- Grow the first domain by one generator, carrying the other embedding along. -/
private theorem grow (fa : FiniteAmalgam) (hu : LN U) (ss : ISeries s)
    (a : Span s t) (x : U) : ∃ c : Span s t, a.Sub c ∧ x ∈ c.l.D := by
  let D := a.l.D ⊔ Subgroup.closure ({x} : Set U)
  have old : a.l.D ≤ D := le_sup_left
  have hx : x ∈ D := Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have fg : Group.FG D := a.l.fg.sup ((Subgroup.fg_iff _).mpr ⟨{x}, rfl, by simp⟩)
  let : Group.FG a.l.D := a.l.fg
  let : Group.FG a.b.H := a.b.fg
  obtain ⟨W, _, _, r, f, g, hw, sr, hf, hg, eq, sf, sg⟩ :=
    fa a.b.ln (hu.of_injective D.subtype D.subtype_injective) a.b.r _ a.b.series
      (ss.pull D.subtype D.subtype_injective) a.l.f (Subgroup.inclusion old)
      a.l.inj (Subgroup.inclusion_injective old) a.l.agrees
  have : Countable W := countFG W
  obtain ⟨k, hk, free, keep⟩ := enlarge a.b.free f hf
  obtain ⟨b, e, he, val, se⟩ := makeFrame hw sr k hk free
  have fixed (v : a.b.H) : (e (f v)).val = v.val := (val _).trans (keep v)
  let l : Leg s b := ⟨D, fg, e.comp g, he.comp hg,
    fun u v => (se _ _).trans (sg u v)⟩
  let m : Leg t b := ⟨a.r.D, a.r.fg, (e.comp f).comp a.r.f, (he.comp hf).comp a.r.inj,
    fun u v => (se _ _).trans ((sf _ _).trans (a.r.agrees u v))⟩
  refine ⟨⟨b, l, m⟩, ⟨?_, ?_, fun u => ⟨u, rfl, fixed (a.r.f u)⟩⟩, hx⟩
  · intro z hz
    exact (show (e (f ⟨z, hz⟩)).val = z from fixed ⟨z, hz⟩) ▸ (e (f ⟨z, hz⟩)).property
  · intro u
    refine ⟨Subgroup.inclusion old u, rfl, ?_⟩
    exact (congrArg (b.H.subtype.comp e) (eq u).symm).trans (fixed (a.l.f u))

private def Span.flip (a : Span s t) : Span t s := ⟨a.b, a.r, a.l⟩

/-- Meet one request on each side. -/
private theorem both (fa : FiniteAmalgam) (hu : LN U) (hv : LN V)
    (ss : ISeries s) (st : ISeries t) (a : Span s t) (x : U) (y : V) :
    ∃ c : Span s t, a.Sub c ∧ x ∈ c.l.D ∧ y ∈ c.r.D := by
  obtain ⟨b, hab, hx⟩ := grow fa hu ss a x
  obtain ⟨c, hbc, hy⟩ := grow fa hv st b.flip y
  have h : b.Sub c.flip := ⟨hbc.1, hbc.2.2, hbc.2.1⟩
  exact ⟨c.flip, Span.trans hab h, Leg.mem h.2.1 hx, hy⟩

/-- Exhaust both groups along a single chain of compatible embeddings. -/
private theorem exhaust [Countable U] [Countable V]
    (fa : FiniteAmalgam) (hu : LN U) (hv : LN V)
    (ss : ISeries s) (st : ISeries t) (a : Span s t) :
    ∃ q : ℕ → Span s t, q 0 = a ∧ (∀ n m, n ≤ m → (q n).Sub (q m)) ∧
      (∀ x : U, ∃ n, x ∈ (q n).l.D) ∧ ∀ y : V, ∃ n, y ∈ (q n).r.D := by
  classical
  obtain ⟨w, hw⟩ := exists_surjective_nat (U × V)
  have step (n : ℕ) (p : Span s t) :
      ∃ c : Span s t, p.Sub c ∧ (w n).1 ∈ c.l.D ∧ (w n).2 ∈ c.r.D :=
    both fa hu hv ss st p _ _
  choose next sub left right using step
  let q : ℕ → Span s t := Nat.rec (motive := fun _ => Span s t) a next
  refine ⟨q, rfl, ?_, ?_, ?_⟩
  · intro n m h
    induction h with
    | refl => exact ⟨le_rfl, fun u => ⟨u, rfl, rfl⟩, fun v => ⟨v, rfl, rfl⟩⟩
    | step _ ih => exact Span.trans ih (sub _ (q _))
  · intro x
    obtain ⟨n, hn⟩ := hw (x, 1)
    have hx : (w n).1 ∈ (q (n+1)).l.D := left n (q n)
    rw [hn] at hx
    exact ⟨n+1, hx⟩
  · intro y
    obtain ⟨n, hn⟩ := hw (1, y)
    have hy : (w n).2 ∈ (q (n+1)).r.D := right n (q n)
    rw [hn] at hy
    exact ⟨n+1, hy⟩

/-- At each input choose a stage containing it. Compatibility in any common
later stage gives independence of the choice, multiplicativity and injectivity. -/
private theorem gather (b : ℕ → Frame) (p : ∀ n, Leg s (b n))
    (chain : ∀ n m, n ≤ m → (p n).Sub (p m))
    (full : ∀ x : U, ∃ n, x ∈ (p n).D) (H : Subgroup P)
    (inside : ∀ n, (b n).H ≤ H) :
    ∃ f : U →* H, Function.Injective f ∧
      ∀ n, ∀ x : (p n).D, (f x.val).val = (p n).act x := by
  classical
  choose stage hs using full
  let F : U → P := fun x => (p (stage x)).act ⟨x, hs x⟩
  have agree (n : ℕ) (x : (p n).D) : F x.val = (p n).act x := by
    let m := stage x.val
    obtain ⟨u, hu, fu⟩ := chain n (max n m) (le_max_left _ _) x
    obtain ⟨v, hv, fv⟩ := chain m (max n m) (le_max_right _ _) ⟨x.val, hs x.val⟩
    have h : v = u := Subtype.ext ((show v.val = x.val from hv).trans hu.symm)
    exact fv.symm.trans ((congrArg (p (max n m)).act h).trans fu)
  have together (x y : U) : ∃ n, ∃ u v : (p n).D, u.val = x ∧ v.val = y := by
    let n := max (stage x) (stage y)
    have hx : x ∈ (p n).D := Leg.mem (chain _ n (le_max_left _ _)) (hs x)
    have hy : y ∈ (p n).D := Leg.mem (chain _ n (le_max_right _ _)) (hs y)
    exact ⟨n, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl⟩
  have one : F 1 = 1 := (agree 0 1).trans (map_one (p 0).act)
  have mul (x y : U) : F (x * y) = F x * F y := by
    obtain ⟨n, u, v, rfl, rfl⟩ := together x y
    rw [agree n u, agree n v, ← map_mul]
    exact agree n (u * v)
  let f : U →* P := { toFun := F, map_one' := one, map_mul' := mul }
  have inH (x : U) : f x ∈ H := inside (stage x) ((p (stage x)).f ⟨x, hs x⟩).property
  refine ⟨f.codRestrict H inH, ?_, agree⟩
  intro x y eq
  have he : F x = F y := congrArg Subtype.val eq
  obtain ⟨n, u, v, rfl, rfl⟩ := together x y
  rw [agree n u, agree n v] at he
  exact congrArg Subtype.val ((p n).inj (Subtype.ext he))

end CountMerge
open CountMerge

/-- Leinen Proposition 9.2 for countable groups follows from its finitely
generated case with preservation of the induced series. -/
theorem count_amalgam (fa : FiniteAmalgam) : Amalgamation := by
  intro A U V _ _ _ _ _ _ hu hv s t ss st i j hi hj compat
  obtain ⟨a, common⟩ := seed fa hu hv ss st i j hi hj compat
  obtain ⟨q, start, chain, left, right⟩ := exhaust fa hu hv ss st a
  let C := Set.range fun n => (q n).b.H
  have hd : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨(q (max n m)).b.H, ⟨max n m, rfl⟩,
      (chain _ _ (le_max_left _ _)).1, (chain _ _ (le_max_right _ _)).1⟩
  have ln : LN ↥(sSup C) := by
    apply ln_union C (Set.range_nonempty _) hd
    rintro _ ⟨n, rfl⟩
    exact (q n).b.ln
  have inside (n : ℕ) : (q n).b.H ≤ sSup C := le_sSup ⟨n, rfl⟩
  obtain ⟨f, hf, lf⟩ := gather (fun n => (q n).b) (fun n => (q n).l)
    (fun n m h => (chain n m h).2.1) left (sSup C) inside
  obtain ⟨g, hg, rg⟩ := gather (fun n => (q n).b) (fun n => (q n).r)
    (fun n m h => (chain n m h).2.2) right (sSup C) inside
  refine ⟨↥(sSup C), inferInstance, f, g, ln, hf, hg, ?_⟩
  intro x
  have hx : ∃ (u : (q 0).l.D) (v : (q 0).r.D),
      u.val = i x ∧ v.val = j x ∧ (q 0).l.act u = (q 0).r.act v := by
    rw [start]
    exact common x
  obtain ⟨u, v, eu, ev, eq⟩ := hx
  rw [← eu, ← ev]
  exact Subtype.ext ((lf 0 u).trans (eq.trans (rg 0 v).symm))

end K814
