import K2014.Data
import K2014.Statement
import K2014.Transfer

namespace K2014
namespace Ternary

variable {G : Type} [Group G] {s : ℕ → G} {u : Edge → G}

private theorem cm_same (x : G) : cm x x = 1 := by simp [cm]
private theorem cm_one (x : G) : cm x 1 = 1 := by simp [cm]
private theorem one_cm (x : G) : cm 1 x = 1 := by simp [cm]

private theorem coordinate (t : Tests) (p : Presented s u) (e : Edge) :
    ∃ d : G →* t.D, (∀ i, d (s i) ^ 3 = 1) ∧ d (u e) = t.Z ∧
      ∀ a, a ≠ e → d (u a) = 1 := by
  let i := e.val.1
  let j := e.val.2
  have ij : i < j := e.property
  let a : ℕ → t.D := fun k => if k = i then t.X else if k = j then t.Y else 1
  let b : Edge → t.D := fun f => if f = e then t.Z else 1
  have ha : ∀ k, a k ^ 3 = 1 := by
    intro k
    unfold a
    split_ifs <;> simp [t.xc, t.yc]
  have hb : ∀ f : Edge, b f ^ 3 = cm (a f.val.1) (a f.val.2) := by
    intro f
    by_cases h : f = e
    · subst f
      change b e ^ 3 = cm (a i) (a j)
      simp [a, b, ij.ne', t.xy]
    have flt := f.property
    have neq : ¬ (f.val.1 = i ∧ f.val.2 = j) := fun he => h (Subtype.ext (Prod.ext he.1 he.2))
    simp only [b, ite_eq_right h, one_pow]
    unfold a
    split_ifs <;> first | exact (one_cm _).symm | exact (cm_one _).symm | omega
  obtain ⟨d, ds, du⟩ := p.lift t.dl a b ha hb
  refine ⟨d, fun k => by rw [ds, ha], by simp [du, b], ?_⟩
  intro f hf
  simp [du, b, hf]

private theorem expTransfer {A B : Type} [Group A] [Group B] (a : A) (b : B)
    (ha : a ^ 3 = 1) (hne : a ≠ 1) (hb : b ^ 3 = 1)
    (n : ℤ) (hn : a ^ n = 1) : b ^ n = 1 := by
  have red {C : Type} [Group C] (c : C) (hc : c ^ 3 = 1) : c ^ n = c ^ (n % 3) := by
    calc
      c ^ n = c ^ (n % 3 + 3 * (n / 3)) := by congr 1; omega
      _ = c ^ (n % 3) := by
        rw [zpow_add, zpow_mul, show c ^ (3 : ℤ) = 1 by simpa using hc, one_zpow, mul_one]
  rw [red a ha] at hn
  rw [red b hb]
  have cases3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases3 with h | h | h
  · simp [h]
  · exact (hne (by simpa [h] using hn)).elim
  · have sq : a ^ 2 = 1 := by simpa [h] using hn
    rw [show 3 = 2 + 1 from rfl, pow_succ, sq, one_mul] at ha
    exact (hne ha).elim

/-- Delete one edge. Centrality lets its exponent sum be collected independently
of the rest of the word. The map to D reads that same sum modulo three. -/
private theorem erase_one (t : Tests) (p : Presented s u) (e : Edge)
    (f g : G →* G) (fs : ∀ i, f (s i) = g (s i))
    (fu : ∀ a, a ≠ e → f (u a) = g (u a)) (gu : g (u e) = 1)
    (fc : f (u e) ^ 3 = 1) (fz : ∀ y, Commute (f (u e)) y)
    {x : G} (hx : x ^ 3 = 1) : f x = g x := by
  obtain ⟨d, ds, de, du⟩ := coordinate t p e
  have hmem : x ∈ Subgroup.closure (Set.range s ∪ Set.range u) := by
    rw [p.gen]
    exact Subgroup.mem_top _
  have repr : ∃ n : ℤ, d x ^ 3 = (t.Z ^ 3) ^ n ∧ f x = f (u e) ^ n * g x := by
    clear hx
    induction hmem using Subgroup.closure_induction with
    | mem x h =>
      rcases h with ⟨i, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨0, by simp [ds], by simp [fs]⟩
      · by_cases h : a = e
        · subst a
          exact ⟨1, by simp [de], by simp [gu]⟩
        · exact ⟨0, by simp [du a h], by simp [fu a h]⟩
    | one => exact ⟨0, by simp, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨m, da, fa⟩ := ha
      obtain ⟨n, db, fb⟩ := hb
      refine ⟨m + n, ?_, ?_⟩
      · rw [map_mul, t.dc, da, db, zpow_add]
      · rw [map_mul, map_mul, fa, fb, zpow_add, mul_assoc, ← mul_assoc (g a),
          ← ((fz (g a)).zpow_left n).eq, mul_assoc, mul_assoc]
    | inv a _ ha =>
      obtain ⟨m, da, fa⟩ := ha
      refine ⟨-m, ?_, ?_⟩
      · rw [map_inv, inv_pow, da, zpow_neg]
      · rw [map_inv, map_inv, fa, mul_inv_rev, zpow_neg]
        exact ((fz ((g a)⁻¹)).zpow_left m).inv_left.symm.eq
  obtain ⟨n, dn, fn⟩ := repr
  have ord : (t.Z ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact t.dl.ninth _
  have dn' : (t.Z ^ 3) ^ n = 1 := by rw [← dn, ← map_pow, hx, map_one]
  rw [fn, expTransfer _ _ ord t.zn fc n dn', one_mul]

/-- Every element is supported on finitely many edge letters and the vertices. -/
private theorem support (p : Presented s u) (x : G) :
    ∃ l : List Edge, ∀ f : G →* G, (∀ i, f (s i) = 1) →
      (∀ e ∈ l, f (u e) = 1) → f x = 1 := by
  have hmem : x ∈ Subgroup.closure (Set.range s ∪ Set.range u) := by
    rw [p.gen]
    exact Subgroup.mem_top _
  induction hmem using Subgroup.closure_induction with
  | mem x h =>
    rcases h with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨[], fun _ hs _ => hs i⟩
    · exact ⟨[e], fun _ _ hu => hu e (by simp)⟩
  | one => exact ⟨[], fun f _ _ => map_one f⟩
  | mul a b _ _ ha hb =>
    obtain ⟨l, hl⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨l ++ m, ?_⟩
    intro f hs hu
    rw [map_mul, hl f hs (fun e he => hu e (List.mem_append.mpr (.inl he))),
      hm f hs (fun e he => hu e (List.mem_append.mpr (.inr he))), one_mul]
  | inv a _ ha =>
    obtain ⟨l, hl⟩ := ha
    refine ⟨l, ?_⟩
    intro f hs hu
    rw [map_inv, hl f hs hu, inv_one]

private theorem vanish (t : Tests) (p : Presented s u) (f : G →* G)
    (fs : ∀ i, f (s i) = 1) (fc : ∀ e, f (u e) ^ 3 = 1)
    (fz : ∀ e y, Commute (f (u e)) y) {x : G} (hx : x ^ 3 = 1) : f x = 1 := by
  have erase (l : List Edge) : ∃ g : G →* G, (∀ i, g (s i) = 1) ∧
      (∀ a ∈ l, g (u a) = 1) ∧ (∀ a, g (u a) = 1 ∨ g (u a) = f (u a)) ∧ f x = g x := by
    induction l with
    | nil => exact ⟨f, fs, by simp, fun _ => .inr rfl, rfl⟩
    | cons e l ih =>
      obtain ⟨g, gs, gl, gf, fx⟩ := ih
      have gc (a : Edge) : g (u a) ^ 3 = 1 := by
        rcases gf a with h | h
        · rw [h, one_pow]
        · rw [h, fc]
      have gz (a : Edge) (y : G) : Commute (g (u a)) y := by
        rcases gf a with h | h
        · rw [h]; exact Commute.one_left _
        · rw [h]; exact fz _ _
      let b : Edge → G := fun a => if a = e then 1 else g (u a)
      have hb (a : Edge) : b a ^ 3 = cm (1 : G) 1 := by
        unfold b
        split <;> simp [gc, cm]
      obtain ⟨h, hs, hu⟩ := p.lift p.laws (fun _ => 1) b (by simp) hb
      have he : h (u e) = 1 := by simp [hu, b]
      have hn (a : Edge) (ha : a ≠ e) : h (u a) = g (u a) := by simp [hu, b, ha]
      refine ⟨h, hs, ?_, ?_, fx.trans (erase_one t p e g h
        (fun i => (gs i).trans (hs i).symm) (fun a ha => (hn a ha).symm)
        he (gc e) (gz e) hx)⟩
      · intro a ha
        by_cases h : a = e
        · exact h.symm ▸ he
        · rw [hn a h]
          exact gl a ((List.mem_cons.mp ha).resolve_left h)
      · intro a
        by_cases h : a = e
        · subst a; exact .inl he
        · rw [hn a h]; exact gf a
  obtain ⟨l, hl⟩ := support p x
  obtain ⟨g, gs, gl, _, fx⟩ := erase l
  exact fx.trans (hl g gs gl)

private theorem cm_flip (a b : G) : cm a b = (cm b a)⁻¹ := by
  unfold cm
  group

private theorem vertexTriple (p : Presented s u) (i j k : ℕ) : tr (s i) (s j) (s k) = 1 := by
  have forward (a b : ℕ) (h : a < b) : tr (s a) (s b) (s k) = 1 := by
    let e : Edge := ⟨(a,b), h⟩
    change cm (cm (s e.val.1) (s e.val.2)) (s k) = 1
    rw [← p.edge, p.laws.cube, cm_flip, inv_pow, ← p.laws.cube, p.cube, one_cm, inv_one]
  rcases lt_trichotomy i j with h | h | h
  · exact forward i j h
  · subst j
    rw [tr, cm_same, one_cm]
  · rw [p.laws.swap, forward j i h, inv_one]

private def tripleHom (l : Laws G) (y z : G) : G →* G where
  toFun x := tr x y z
  map_one' := by simp [tr, cm]
  map_mul' a b := l.mul a b y z

private theorem extendSlot (t : Tests) (p : Presented s u) {x y z : G}
    (hx : x ^ 3 = 1) (hv : ∀ i, tr (s i) y z = 1) : tr x y z = 1 :=
  vanish t p (tripleHom p.laws y z) hv (fun _ => p.laws.exp _ _ _)
    (fun _ _ => p.laws.cent _ _ _ _) hx

/-- On elements of cube one the triple commutator vanishes identically. -/
theorem cubeTriple (t : Tests) (p : Presented s u) {x y z : G}
    (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (hz : z ^ 3 = 1) : tr x y z = 1 := by
  apply extendSlot t p hx
  intro i
  rw [← p.laws.rot]
  apply extendSlot t p hy
  intro j
  rw [← p.laws.rot]
  exact extendSlot t p hz (fun k => vertexTriple p k i j)

private theorem mapTriple {H : Type} [Group H] (f : G →* H) (x y z : G) :
    f (tr x y z) = tr (f x) (f y) (f z) := by
  simp only [tr, cm, map_mul, map_inv]

end Ternary

open Ternary in
/-- The image in the exponent-three test group witnesses failure of the
three-copy universal property for every subgroup of the presented group. -/
theorem no_three (t : Tests) {G : Type} [Group G] {s : ℕ → G} {u : Edge → G}
    (p : Presented s u) : ¬ Fits G (Fin 3) := by
  rintro ⟨S, ι, universal⟩
  let target (i : ℕ) : t.B := if i = 0 then t.P else if i = 1 then t.Q else t.R
  let b (e : Edge) : t.B := target e.val.1
  obtain ⟨q, _, qu⟩ := p.lift t.bl (fun _ => 1) b (by simp)
    (fun _ => by rw [t.bc, one_cm])
  have hvar : InVar G q.range := image_inVar q
  let edge (i : Fin 3) : Edge := ⟨(i.val, i.val + 1), Nat.lt_succ_self _⟩
  let v (i : Fin 3) : q.range := q.rangeRestrict (u (edge i))
  have vs (i : Fin 3) : q.range.subtype (v i) = target i.val := qu (edge i)
  have vc (i : Fin 3) : v i ^ 3 = 1 := by
    apply Subtype.ext
    exact t.bc (q.range.subtype (v i))
  have give (i : Fin 3) : ∃ f : G →* q.range, f (s 0) = v i := by
    obtain ⟨f, fs, _⟩ := p.lift (p.laws.of_inVar hvar) (fun _ => v i)
      (fun _ => 1) (fun _ => vc i) (fun _ => by rw [one_pow, cm_same])
    exact ⟨f, fs 0⟩
  choose f hf using give
  obtain ⟨φ, hφ, _⟩ := universal q.range hvar f
  let x (i : Fin 3) := ι i (s 0)
  have eval (i : Fin 3) : φ (x i) = v i := by
    change (φ.comp (ι i)) (s 0) = v i
    rw [hφ, hf]
  have cub (i : Fin 3) : (S.subtype (x i)) ^ 3 = 1 := by
    unfold x
    rw [← map_pow, ← map_pow, p.cube, map_one, map_one]
  have zero : tr (x 0) (x 1) (x 2) = 1 := by
    apply Subtype.ext
    exact cubeTriple t p (cub 0) (cub 1) (cub 2)
  have eq := congrArg (q.range.subtype.comp φ) zero
  rw [mapTriple, map_one, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply, eval, eval, eval, vs, vs, vs] at eq
  exact t.bn eq

end K2014
