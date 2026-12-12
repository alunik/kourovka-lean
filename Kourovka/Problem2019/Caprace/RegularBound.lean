import Caprace.ProbeBound

/-! Restrict the alphabet of each regularity test to the finite set of
letters occurring in its word. This preserves reduction and all actions. -/

noncomputable section
open scoped Classical
open Finset
namespace Caprace.Probe
open Schreier

variable {n R k N L : ℕ} {σ : ℕ → Bool}

def QueryFailure (n R : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {k N : ℕ} {σ : ℕ → Bool}
    (Q : Query I n R k σ) (u : List (Signed I)), Red u → u ≠ [] → u.length ≤ N →
    uProb (fun D : Forest n R => Rates.R (n+1) N * Rates.β (n+1)^k <
      uProb (fun x => readPerm (Q.law D) u x = x)) ≤
        (((n+1 : ℕ) : ℝ)⁻¹) ^ (64*N^2)

private theorem lift_letters {I J : Type*} (f : I → J) (u : List (Signed J))
    (hf : ∀ z ∈ u, ∃ a, f a = z.1) :
    ∃ v : List (Signed I), v.map (fun z => (f z.1,z.2)) = u := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons z u ih =>
    obtain ⟨a, ha⟩ := hf z List.mem_cons_self
    obtain ⟨v, hv⟩ := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
    exact ⟨(a,z.2)::v, by rw [List.map_cons, hv]; simp [ha]⟩

private theorem lift_read {I : Type*} (Q : Query I n R k σ) (D : Forest n R)
    (v : List (Signed I)) :
    readPerm (Q.law D) v =
      readPerm (action σ D k) (v.map (fun z => (Q.root z.1,z.2))) := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    obtain ⟨a,b⟩ := z
    rw [List.map_cons, readPerm, readPerm, ih]

theorem prob_of_query (h : QueryFailure n R) (σ : ℕ → Bool) (k : ℕ)
    (u : List (Signed (Letter n (σ 0)))) (hr : Red u) (hne : u ≠ []) (hl : u.length ≤ N)
    (hb : ∀ z ∈ u, z.1.height + k ≤ R+1) :
    uProb (fun D : Forest n R => Rates.R (n+1) N * Rates.β (n+1)^k <
      uProb (fun x => readPerm (action σ D k) u x = x)) ≤
        (((n+1 : ℕ) : ℝ)⁻¹) ^ (64*N^2) := by
  let S := (u.map Prod.fst).toFinset
  let Q : Query ↥S n R k σ := {
    root := Subtype.val
    inj := Subtype.val_injective
    bound := by
      intro i
      obtain ⟨z, hz, he⟩ := List.mem_map.mp (List.mem_toFinset.mp i.property)
      rw [← he]
      exact hb z hz }
  have hf : ∀ z ∈ u, ∃ i, Q.root i = z.1 := by
    intro z hz
    exact ⟨⟨z.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)⟩,rfl⟩
  obtain ⟨v, hv⟩ := lift_letters Q.root u hf
  have hvred : Red v := by
    rw [← hv] at hr
    simpa only [Red, List.isChain_map, Q.inj.eq_iff] using hr
  have hvne : v ≠ [] := by
    intro he
    exact hne (by rw [← hv,he]; rfl)
  have hvlen : v.length ≤ N := by rw [← hv, List.length_map] at hl; exact hl
  have hread (D : Forest n R) : readPerm (Q.law D) v = readPerm (action σ D k) u := by
    rw [lift_read, hv]
  simpa only [hread] using h Q v hvred hvne hvlen


theorem test_prob_of_query (h : QueryFailure n R) (x : RegularTest n N) :
    uProb (bad (R := R) x) ≤ (((n+1 : ℕ) : ℝ)⁻¹) ^ (64*N^2) := by
  by_cases hx : ∃ D : Forest n R, bad x D
  · obtain ⟨_, hr, hne, _, hb, _⟩ := hx
    refine le_trans ?_
      (prob_of_query h (signs x.src x.signs) x.signs.length x.word hr hne x.length hb)
    exact uProb_mono (fun _ hbad => hbad.2.2.2.2)
  · have hnone : bad (R := R) x = fun _ => False :=
      funext fun D => propext ⟨fun hbad => hx ⟨D,hbad⟩, False.elim⟩
    rw [hnone]
    simp only [uProb, ↓reduceIte, sum_const_zero, zero_div]
    positivity

theorem regular_prob_of_query (hn : 401 ≤ n+1) (h : QueryFailure n R) (L : ℕ) :
    (1 : ℝ) / 2 ≤ uProb (fun D : Forest n R => Regular D L) :=
  regular_prob_of_tests hn (fun _ _ => test_prob_of_query h)

theorem regular_card_of_query (hn : 401 ≤ n+1) (h : QueryFailure n R) (L : ℕ) :
    Fintype.card (Forest n R) ≤ 2 * (regular n R L).card :=
  regular_card_of_prob (regular_prob_of_query hn h L)

end Caprace.Probe

