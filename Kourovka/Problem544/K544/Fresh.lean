import K544.Family

/-! A failed identity can be combined with either marker from a fresh pair. -/

namespace K544
namespace FreshPair

variable {G H K : Type} [Group G] [Group H] [Group K]
variable {T : Set Word} {f : Word}

/-- Reindex the old letters into row zero. The other rows can now be assigned
arbitrarily, without changing the value of the old word. -/
theorem reserveRows (hT : IsTheory T) (hf : f ∈ T) (φ : Word →* G) (v : ℕ → ℕ → G) :
    ∃ (a : Word) (q : ℕ → ℕ → Word) (ψ : Word →* G),
      a ∈ T ∧ ψ a = φ f ∧ ∀ i n, ψ (q i n) = v i n := by
  let vals : ℕ → ℕ → G
    | 0, n => φ (FreeGroup.of n)
    | i + 1, n => v i n
  let xs := fun i n => FreeGroup.of (Nat.pair i n)
  let ψ := FreeGroup.lift (fun k : ℕ => vals k.unpair.1 k.unpair.2)
  have eval : ∀ i n, ψ (xs i n) = vals i n := by
    intro i n
    simp [ψ, xs]
  let σ := FreeGroup.lift (xs 0)
  have agree : ψ.comp σ = φ := by
    apply FreeGroup.ext_hom
    intro n
    simp only [MonoidHom.comp_apply, σ, FreeGroup.lift_apply_of, eval]
    rfl
  refine ⟨σ f, fun i => xs (i + 1), ψ, ?_, DFunLike.congr_fun agree f, ?_⟩
  · apply hT
    intro B _ hB ρ
    exact hB f hf (ρ.comp σ)
  · exact fun i n => eval (i + 1) n

/-- Move a failure into the base. If the projection is nontrivial, its
commutator with a suitably chosen base element is nontrivial. -/
theorem in_base (W : Wreath H) (hT : IsTheory T) (hf : f ∈ T) (φ : Word →* W.G)
    (hne : φ f ≠ 1) :
    ∃ (a : Word) (ψ : Word →* W.G), a ∈ T ∧ W.p (ψ a) = 1 ∧ ψ a ≠ 1 := by
  by_cases hp : W.p (φ f) = 1
  · exact ⟨f, φ, hf, hp, hne⟩
  obtain ⟨b, hb, hmov⟩ := W.shift _ hp
  obtain ⟨a, q, ψ, ha, he, hq⟩ := reserveRows hT hf φ (fun _ _ => b)
  refine ⟨cmt a (q 0 0), ψ, ?_, ?_, ?_⟩
  · apply hT
    intro B _ hB ρ
    rw [map_cmt, hB a ha ρ]
    simp [cmt]
  · rw [map_cmt, hq, map_cmt, hb]
    simp [cmt]
  · rw [map_cmt, he, hq]
    exact hmov

/-- Realize the failed identity and a prescribed marker value under a single
valuation, using separate rows for the four inputs of the marker. -/
theorem with_hit (hT : IsTheory T) (hf : f ∈ T) (φ : Word →* G)
    {i : ℕ} {x : G} (hx : Hit i x) :
    ∃ (a w : Word) (ψ : Word →* G), a ∈ T ∧ Hit i w ∧ ψ a = φ f ∧ ψ w = x := by
  obtain ⟨t, g, r, s, rfl⟩ := hx
  let v : ℕ → ℕ → G
    | 0 => fun _ => t
    | 1 => g
    | 2 => r
    | _ => s
  obtain ⟨a, q, ψ, ha, he, hq⟩ := reserveRows hT hf φ v
  have row : ∀ j, ψ ∘ q j = v j := fun j => funext (hq j)
  refine ⟨a, mark i (q 0 0) (q 1) (q 2) (q 3), ψ, ha, ⟨_, _, _, _, rfl⟩, he, ?_⟩
  rw [map_mark, hq, row, row, row]
  rfl

/-- A new detector with index in a pair above the old bound preserves
admissibility. At its own pair the other index stays silent. -/
theorem enlarge (A : Allowed H) {n i : ℕ} (bound : ∀ j : ℕ, n < j → Silent H j)
    (hi : i = 2*n+1 ∨ i = 2*n+2) (D : Detect i K) : Allowed (H × K) := by
  have silent : ∀ j : ℕ, 0 < j → j ≠ i → Silent H j → Silent (H × K) j := by
    intro j hj hj' h x hx
    exact Prod.ext (h _ (hx.map (MonoidHom.fst H K)))
      (D.off hj hj' (hx.map (MonoidHom.snd H K)))
  constructor
  · intro x
    exact Prod.ext (A.exp x.1) (D.exp x.2)
  · intro j x hj hx
    exact Prod.ext (A.sq hj (hx.map (MonoidHom.fst H K)))
      (D.sq hj (hx.map (MonoidHom.snd H K)))
  · intro j k x y hj hk hx hy
    exact Prod.ext
      (A.comm hj hk (hx.map (MonoidHom.fst H K)) (hy.map (MonoidHom.fst H K)))
      (D.comm hj hk (hx.map (MonoidHom.snd H K)) (hy.map (MonoidHom.snd H K)))
  · intro m
    by_cases hl : 2*m+1 = i
    · exact Or.inr (silent _ (by omega) (by omega) (bound _ (by omega)))
    by_cases hr : 2*m+2 = i
    · exact Or.inl (silent _ (by omega) (by omega) (bound _ (by omega)))
    exact (A.pair m).imp (silent _ (by omega) hl) (silent _ (by omega) hr)
  · exact ⟨2*n+2, fun j hj => silent j (by omega) (by omega) (bound j (by omega))⟩

/-- Lift the detector's witnessing evaluation along the projection to K. -/
theorem active (H : Type) [Group H] {i : ℕ} (D : Detect i K) :
    ∃ x : (wreath (H × K)).G, Hit i x ∧ ((wreath (H × K)).p x).2 ≠ 1 := by
  obtain ⟨_, ⟨t, g, r, s, rfl⟩, hne⟩ := D.on
  let W := wreath (H × K)
  choose u hu using fun k : K => W.onto ((1 : H), k)
  let p := (MonoidHom.snd H K).comp W.p
  have sec : ∀ k, p (u k) = k := fun k => congrArg Prod.snd (hu k)
  refine ⟨mark i (u t) (u ∘ g) (u ∘ r) (u ∘ s), ⟨_, _, _, _, rfl⟩, ?_⟩
  change p (mark i (u t) (u ∘ g) (u ∘ r) (u ∘ s)) ≠ 1
  simpa only [map_mark, Function.comp_def, sec] using hne

theorem pow16 {x : G} (h : x ^ 3 = 1) : x ^ 16 = x := by
  rw [show (16 : ℕ) = 3 * 5 + 1 by decide, pow_succ, pow_mul, h, one_pow, one_mul]

end FreshPair

open FreshPair in
theorem fresh (supply : Supply) (T : Set Word) (hT : IsTheory T) (f : Word)
    (hf : f ∈ T) (hfail : f ∉ parcel) :
    ∃ n : ℕ, ∀ i : ℕ, (i = 2*n+1 ∨ i = 2*n+2) →
      ∃ a w : Word, a ∈ T ∧ Hit i w ∧ cmt (a^16) w ∉ parcel := by
  have failure : ∃ (H : Type) (_ : Group H), Allowed H ∧
      ∃ φ : Word →* (wreath H).G, φ f ≠ 1 := by
    by_contra no
    apply hfail
    intro H inst A φ
    exact by_contra fun h => no ⟨H, inst, A, φ, h⟩
  obtain ⟨H, instH, A, φ, hφ⟩ := failure
  obtain ⟨b, ρ, hb, hp, hne⟩ := in_base (wreath H) hT hf φ hφ
  obtain ⟨n, bound⟩ := A.bound
  refine ⟨n, ?_⟩
  intro i hi
  obtain ⟨K, instK, D⟩ := supply i (by omega)
  obtain ⟨ι, move⟩ := extendWreath (H := H) (K := K)
  obtain ⟨x, hx, hx'⟩ := active H D
  obtain ⟨a, w, ψ, ha, hw, he, hw'⟩ := with_hit hT hb (ι.comp ρ) hx
  refine ⟨a, w, ha, hw, ?_⟩
  intro law
  have e := law (H × K) (enlarge A bound hi D) ψ
  rw [map_cmt, map_pow, he, hw', MonoidHom.comp_apply, ← map_pow,
    pow16 ((wreath H).cube _ hp)] at e
  exact move _ hp hne x hx' e

theorem parcel_ne (supply : Supply) : parcel ≠ Set.univ := by
  obtain ⟨K, instK, D⟩ := supply 1 (by decide)
  have A : Allowed K :=
    { exp := D.exp
      sq := D.sq
      comm := D.comm
      pair := fun n => Or.inr (fun _ h => D.off (by omega) (by omega) h)
      bound := ⟨1, fun _ hj _ h => D.off (by omega) (by omega) h⟩ }
  obtain ⟨y, _, hy⟩ := D.on
  obtain ⟨x, hx⟩ := (wreath K).onto y
  intro hall
  have law : FreeGroup.of (0 : ℕ) ∈ parcel := hall.symm ▸ Set.mem_univ _
  have h1 : x = 1 := by simpa using law K A (FreeGroup.lift (fun _ : ℕ => x))
  apply hy
  rw [← hx, h1, map_one]

end K544
