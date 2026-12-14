import K814.Partial

/-!
# Omitting exactly one level by countable back-and-forth

Each request concerns one domain element and one level in the target.
On the target side only the level has to be reached.
-/

namespace K814

variable {G : Type} [Group G]

private theorem subSelf (q : Part G) : q.Sub q :=
  fun a => ⟨a, rfl, rfl⟩

private theorem subTrans {p q s : Part G} (hpq : p.Sub q) (hqs : q.Sub s) : p.Sub s := by
  intro a
  obtain ⟨b, hb, fb⟩ := hpq a
  obtain ⟨c, hc, fc⟩ := hqs b
  exact ⟨c, hc.trans hb, fc.trans fb⟩

private theorem memOfSub {p q : Part G} (hpq : p.Sub q) {x : G} (hx : x ∈ p.D) :
    x ∈ q.D := by
  obtain ⟨a, ha, _⟩ := hpq ⟨x, hx⟩
  exact (show a.val = x from ha) ▸ a.property

/-- The union of a countable increasing chain of partial embeddings is a total
embedding once every element belongs to some domain. -/
private theorem unionEmbedding (q : ℕ → Part G)
    (chain : ∀ n m, n ≤ m → (q n).Sub (q m))
    (total : ∀ x : G, ∃ n, x ∈ (q n).D) :
    ∃ f : G →* G, Function.Injective f ∧
      ∀ (n : ℕ) (a : (q n).D), f a.val = (q n).f a := by
  classical
  choose stage hs using total
  let F : G → G := fun x => (q (stage x)).f ⟨x, hs x⟩
  have agree (n : ℕ) (a : (q n).D) : F a.val = (q n).f a := by
    let m := stage a.val
    obtain ⟨b, hb, fb⟩ := chain n (max n m) (le_max_left _ _) a
    obtain ⟨c, hc, fc⟩ := chain m (max n m) (le_max_right _ _) ⟨a.val, hs a.val⟩
    have e : c = b := Subtype.ext ((show c.val = a.val from hc).trans hb.symm)
    exact fc.symm.trans ((congrArg (q (max n m)).f e).trans fb)
  have together (x y : G) :
      ∃ n, ∃ a b : (q n).D, a.val = x ∧ b.val = y := by
    let n := max (stage x) (stage y)
    have hx : x ∈ (q n).D := memOfSub (chain _ n (le_max_left _ _)) (hs x)
    have hy : y ∈ (q n).D := memOfSub (chain _ n (le_max_right _ _)) (hs y)
    exact ⟨n, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl⟩
  have hone : F 1 = 1 := (agree 0 1).trans (map_one (q 0).f)
  have hmul (x y : G) : F (x * y) = F x * F y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := together x y
    rw [agree n a, agree n b, ← map_mul]
    exact agree n (a * b)
  let f : G →* G := { toFun := F, map_one' := hone, map_mul' := hmul }
  refine ⟨f, ?_, agree⟩
  intro x y h
  obtain ⟨n, a, b, rfl, rfl⟩ := together x y
  change F a.val = F b.val at h
  rw [agree n a, agree n b] at h
  exact congrArg Subtype.val ((q n).inj h)

/-- Starting from a good partial embedding, realize exactly the levels other
than the level of z while preserving and reflecting every level comparison. -/
theorem go (r : G → G → Prop) [Countable G] (z : G) (p : Part G) (hp : p.Good r z)
    (fo : ∀ q : Part G, q.Good r z → ∀ x : G,
      ∃ q' : Part G, q'.Good r z ∧ q.Sub q' ∧ x ∈ q'.D)
    (ba : ∀ q : Part G, q.Good r z → ∀ t : G, ¬ (r t z ∧ r z t) →
      ∃ q' : Part G, q'.Good r z ∧ q.Sub q' ∧ q'.Hits r t) :
    ∃ f : G →* G, Function.Injective f ∧ (∀ x : p.D, f x.val = p.f x) ∧
      (∀ x y, r (f x) (f y) ↔ r x y) ∧ (∀ x, ¬ (r (f x) z ∧ r z (f x))) ∧
      ∀ t, ¬ (r t z ∧ r z t) → ∃ x, r (f x) t ∧ r t (f x) := by
  classical
  let A := {q : Part G // q.Good r z}
  obtain ⟨e, he⟩ := exists_surjective_nat (G × G)
  have step (n : ℕ) (a : A) :
      ∃ b : A, a.val.Sub b.val ∧ (e n).1 ∈ b.val.D ∧
        (¬ (r (e n).2 z ∧ r z (e n).2) → b.val.Hits r (e n).2) := by
    obtain ⟨c, hc, hac, hx⟩ := fo a.val a.property (e n).1
    by_cases ht : r (e n).2 z ∧ r z (e n).2
    · exact ⟨⟨c, hc⟩, hac, hx, fun h => (h ht).elim⟩
    obtain ⟨d, hd, hcd, hh⟩ := ba c hc (e n).2 ht
    exact ⟨⟨d, hd⟩, subTrans hac hcd, memOfSub hcd hx, fun _ => hh⟩
  choose next hsub hdom hhit using step
  let s : ℕ → A := Nat.rec (motive := fun _ => A) ⟨p, hp⟩ fun n a => next n a
  let q : ℕ → Part G := fun n => (s n).val
  have good (n : ℕ) : (q n).Good r z := (s n).property
  have chain (n m : ℕ) (h : n ≤ m) : (q n).Sub (q m) := by
    induction h with
    | refl => exact subSelf _
    | step _ ih => exact subTrans ih (hsub _ (s _))
  have total (x : G) : ∃ n, x ∈ (q n).D := by
    obtain ⟨n, hn⟩ := he (x, z)
    have hx : (e n).1 ∈ (q (n + 1)).D := hdom n (s n)
    rw [hn] at hx
    exact ⟨n + 1, hx⟩
  obtain ⟨f, inj, agree⟩ := unionEmbedding q chain total
  refine ⟨f, inj, fun a => agree 0 a, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨n, hx⟩ := total x
    obtain ⟨m, hy⟩ := total y
    let a : (q (max n m)).D := ⟨x, memOfSub (chain _ _ (le_max_left _ _)) hx⟩
    let b : (q (max n m)).D := ⟨y, memOfSub (chain _ _ (le_max_right _ _)) hy⟩
    change r (f a.val) (f b.val) ↔ r a.val b.val
    rw [agree _ a, agree _ b]
    exact (good _).1 a b
  · intro x hx
    obtain ⟨n, hn⟩ := total x
    let a : (q n).D := ⟨x, hn⟩
    apply (good n).2
    exact ⟨a, by rw [← agree n a]; exact hx⟩
  · intro t ht
    obtain ⟨n, hn⟩ := he (1, t)
    have hh : ¬ (r (e n).2 z ∧ r z (e n).2) → (q (n + 1)).Hits r (e n).2 :=
      hhit n (s n)
    rw [hn] at hh
    obtain ⟨a, ha⟩ := hh ht
    exact ⟨a.val, by rw [agree (n + 1) a]; exact ha⟩

end K814
