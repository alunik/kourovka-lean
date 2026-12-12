import K131.Defs

open Equiv Function
noncomputable section

namespace K131
namespace GreedyAux

variable {X I : Type} [DecidableEq I]

/-- The action of H on one coordinate is independent of the other coordinates. -/
structure Split (H : PG X) (G : PG (I → X)) (i : I) : Prop where
  restrict : ∀ g ∈ G, ∃ f ∈ H, (∀ v, g v i = f (v i)) ∧
    ∀ v x, g (update v i x) = update (g v) i (f x)
  alone : ∀ f ∈ H, ∃ g ∈ G, ∀ v, g v = update v i (f (v i))

variable {H : PG X} {G : PG (I → X)} {i : I}

/-- A type occurring exactly once forces its coordinate to be preserved. -/
theorem unique_coord (A : PG X) (x : X) (v : I → X) (i : I) (hi : v i = x)
    (hu : ∀ j, v j ∈ Orb A x → j = i) :
    Split (stab A x) (stab (W A I) v) i := by
  constructor
  · rintro g ⟨⟨σ, f, hf, he⟩, hgv⟩
    have e : f i (v (σ i)) = x :=
      (he v i).symm.trans ((congrFun hgv i).trans hi)
    have hs : σ i = i :=
      hu _ ⟨(f i)⁻¹, A.inv_mem (hf i), (f i).symm_apply_eq.mpr e.symm⟩
    refine ⟨f i, ⟨hf i, by simpa [hs, hi] using e⟩, ?_, ?_⟩
    · intro w
      rw [he, hs]
    · intro w t
      funext j
      by_cases hji : j = i
      · subst j
        rw [he, hs, update_self, update_self]
      · have hσ : σ j ≠ i := by
          intro eq
          exact hji (σ.injective (eq.trans hs.symm))
        rw [update_of_ne hji, he, he, update_of_ne hσ]
  · rintro f ⟨hf, hfx⟩
    let b : I → Perm X := fun j => if j = i then f else 1
    have hb : ∀ j, b j ∈ A := by
      intro j
      by_cases hji : j = i
      · simpa [b, hji] using hf
      · simp [b, hji]
    have he : ∀ w, act 1 b w = update w i (f (w i)) := by
      intro w
      funext j
      change b j (w j) = _
      by_cases hji : j = i
      · subst j
        simp [b]
      · simp [b, hji]
    refine ⟨act 1 b, ⟨act_mem 1 hb, ?_⟩, he⟩
    have eq : f (v i) = v i := by rw [hi, hfx]
    rw [he, eq, update_eq_self]

/-- The two actions still split after fixing another point. -/
theorem Split.fix (s : Split H G i) (v : I → X) :
    Split (stab H (v i)) (stab G v) i := by
  constructor
  · rintro g ⟨hg, hgv⟩
    obtain ⟨f, hf, hp, he⟩ := s.restrict g hg
    exact ⟨f, ⟨hf, (hp v).symm.trans (congrFun hgv i)⟩, hp, he⟩
  · rintro f ⟨hf, hfv⟩
    obtain ⟨g, hg, he⟩ := s.alone f hf
    exact ⟨g, ⟨hg, by rw [he, hfv, update_eq_self]⟩, he⟩

/-- Move the rest of an array and prescribe the coordinate independently. -/
theorem Split.replace (s : Split H G i) {v w : I → X} {x t : X}
    (hw : w ∈ Orb G v) (ht : t ∈ Orb H x) :
    update w i t ∈ Orb G (update v i x) := by
  obtain ⟨g, hg, rfl⟩ := hw
  obtain ⟨f, hf, rfl⟩ := ht
  obtain ⟨b, hb, _, he⟩ := s.restrict g hg
  obtain ⟨k, hk, ek⟩ := s.alone (f * b⁻¹) (H.mul_mem hf (H.inv_mem hb))
  refine ⟨k * g, G.mul_mem hk hg, ?_⟩
  rw [Perm.mul_apply, he, ek, update_self, Perm.mul_apply, Perm.inv_def,
    Equiv.symm_apply_apply, update_idem]

variable [Fintype X] [Fintype I]

/-- Changing the selected coordinate to one with a larger orbit cannot decrease
the size of the whole orbit. Embed the old coordinate orbit into the new one. -/
theorem Split.compare (s : Split H G i) (v : I → X) (x : X)
    (h : wt H (v i) ≤ wt H x) : wt G v ≤ wt G (update v i x) := by
  classical
  have hp : ∀ w : Orb G v, w.val i ∈ Orb H (v i) := by
    rintro ⟨w, g, hg, rfl⟩
    obtain ⟨f, hf, he, _⟩ := s.restrict g hg
    exact ⟨f, hf, (he v).symm⟩
  let p : Orb G v → Orb H (v i) := fun w => ⟨w.val i, hp w⟩
  unfold wt at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let u : Orb G v → Orb G (update v i x) := fun w =>
    ⟨update w.val i (e (p w)).val, s.replace w.property (e (p w)).property⟩
  apply Nat.card_le_card_of_injective u
  intro w z hwz
  have he : update w.val i (e (p w)).val = update z.val i (e (p z)).val :=
    congrArg Subtype.val hwz
  have hi : e (p w) = e (p z) := by
    apply Subtype.ext
    simpa only [update_self] using congrFun he i
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    exact congrArg Subtype.val (e.injective hi)
  · simpa only [update_of_ne hj] using congrFun he j

theorem Split.lower (s : Split H G i) (v : I → X) : wt H (v i) ≤ wt G v := by
  let u : Orb H (v i) → Orb G v := fun t => ⟨update v i t.val, by
    obtain ⟨f, hf, he⟩ := t.property
    obtain ⟨g, hg, he'⟩ := s.alone f hf
    exact ⟨g, hg, by rw [he', he]⟩⟩
  apply Nat.card_le_card_of_injective u
  intro t z eq
  have he : update v i t.val = update v i z.val := congrArg Subtype.val eq
  apply Subtype.ext
  simpa only [update_self] using congrFun he i

theorem Split.long (s : Split H G i) {n : ℕ} (h : Long H n) : Long G n := by
  induction n generalizing H G with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x, hwt, hx, hn⟩ := h
    have hu : (Finset.univ : Finset (I → X)).Nonempty :=
      ⟨fun _ => x, Finset.mem_univ _⟩
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (wt G) hu
    refine ⟨update v i x, ?_, ?_, ?_⟩
    · apply lt_of_lt_of_le _ (s.lower _)
      rw [update_self]
      exact hwt
    · intro w
      exact (hv w (Finset.mem_univ _)).trans (s.compare v x (hx (v i)))
    · have sf := s.fix (update v i x)
      rw [update_self] at sf
      exact ih sf hn

end GreedyAux

theorem lift_long {X : Type} [Fintype X] (H : PG X) (a : X) (ha : ∀ g ∈ H, g a = a)
    {n : ℕ} (h : Long H n) {l m : ℕ} (z : Fin l → X) (k : Fin l) (hk : z k = a)
    (huniq : ∀ j, z j = a → j = k) (y : Fin m → Fin l → X) (i : Fin m) (hi : y i = z)
    (hu : ∀ j, y j ∈ Orb (W H (Fin l)) z → j = i) :
    Long (stab (W (W H (Fin l)) (Fin m)) y) n := by
  apply (GreedyAux.unique_coord (W H (Fin l)) z y i hi hu).long
  have hz : ∀ j, z j ∈ Orb H a → j = k := by
    rintro j ⟨g, hg, he⟩
    exact huniq j (he.symm.trans (ha g hg))
  apply (GreedyAux.unique_coord H a z k hk hz).long
  have eq : stab H a = H := by
    ext g
    exact ⟨fun hg => (mem_stab.mp hg).1, fun hg => ⟨hg, ha g hg⟩⟩
  rw [eq]
  exact h

end K131
