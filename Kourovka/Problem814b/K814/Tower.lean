import Mathlib

/-!
An abstract substitute for the recursion on countable ordinals.
A maximal chain adds a fresh level at every proper comparison.
If all its levels had countably many representatives, its union would
either be a member or be covered by countably many members.
-/
namespace K814

variable {M : Type} [Group M]

def Covers (L : Subgroup M → M → M → Prop) (H : Subgroup M) : Prop :=
  ∃ S : Set M, S ⊆ H ∧ S.Countable ∧ ∀ x ∈ H, ∃ y ∈ S, L H x y

def Adds (L : Subgroup M → M → M → Prop) (H K : Subgroup M) : Prop :=
  H ≤ K ∧ ∃ x ∈ K, ∀ y ∈ H, ¬ L K x y

theorem tower (Q : Subgroup M → Prop) (L : Subgroup M → M → M → Prop)
    (h₀ : ∃ H, Q H ∧ Countable ↥H)
    (hrefl : ∀ H, Q H → ∀ x ∈ H, L H x x)
    (href : ∀ H K, Q H → Q K → H ≤ K → ∀ x ∈ H, ∀ y ∈ H, L K x y → L H x y)
    (hunion : ∀ C : Set (Subgroup M), C.Nonempty → DirectedOn (· ≤ ·) C →
      (∀ H ∈ C, Q H) → Q (sSup C))
    (hext : ∀ H, Q H → Countable ↥H → ∃ K, Q K ∧ Countable ↥K ∧ Adds L H K) :
    ∃ U, Q U ∧ ¬ Covers L U := by
  classical
  let V := {H : Subgroup M // Q H ∧ Countable ↥H}
  obtain ⟨B, hB⟩ := h₀
  let b : V := ⟨B,hB⟩
  let r : V → V → Prop := fun H K => Adds L H.val K.val
  have hs : IsChain r {b} := by simp [IsChain]
  obtain ⟨D, hmax, hb⟩ := hs.exists_maxChain
  let C := Subtype.val '' D
  have hC : C.Nonempty := ⟨B, b, hb (Set.mem_singleton b), rfl⟩
  have hprop : ∀ H ∈ C, Q H ∧ Countable ↥H := by
    rintro _ ⟨H, _, rfl⟩
    exact H.property
  have hc : IsChain (Adds L) C := by
    rintro _ ⟨H,hH,rfl⟩ _ ⟨K,hK,rfl⟩ hne
    exact hmax.1 hH hK (fun e => hne (congrArg Subtype.val e))
  have hd : DirectedOn (· ≤ ·) C := by
    intro H hH K hK
    by_cases e : H = K
    · exact ⟨K, hK, e.le, le_rfl⟩
    rcases hc hH hK e with h|h
    · exact ⟨K,hK,h.1,le_rfl⟩
    · exact ⟨H,hH,le_rfl,h.1⟩
  let U := sSup C
  have hu : Q U := hunion C hC hd (fun H hH => (hprop H hH).1)
  have hmem : ∀ x : M, x ∈ U ↔ ∃ H ∈ C, x ∈ H :=
    fun _ => Subgroup.mem_sSup_of_directedOn hC hd
  refine ⟨U,hu,?_⟩
  rintro ⟨S,hS,hct,hcov⟩
  have hcount : Countable ↥U := by
    let := hct.to_subtype
    choose K hk hx using fun s : S => (hmem s.val).mp (hS s.property)
    by_cases hco : ∀ H ∈ C, ∃ s : S, H ≤ K s
    · have hc' : (⋃ s : S, (K s : Set M)).Countable :=
        Set.countable_iUnion fun s => Set.countable_coe_iff.mp (hprop _ (hk s)).2
      apply (Set.countable_coe_iff (s := (U : Set M))).mpr
      apply hc'.mono
      intro x h
      obtain ⟨H,hH,hxH⟩ := (hmem x).mp h
      obtain ⟨s,h⟩ := hco H hH
      exact Set.mem_iUnion.mpr ⟨s,h hxH⟩
    push Not at hco
    obtain ⟨H,hH,hno⟩ := hco
    have hSH : S ⊆ H := by
      intro s hs
      let t : S := ⟨s,hs⟩
      exact ((hc hH (hk t) (fun e => hno t e.le)).resolve_left
        (fun h => hno t h.1)).1 (hx t)
    have hle : U ≤ H := by
      apply sSup_le
      intro T ht
      by_cases e : H = T
      · exact e.ge
      rcases hc hH ht e with h|h
      · obtain ⟨le,x,hxT,hn⟩ := h
        obtain ⟨y,hy,hxy⟩ := hcov x (le_sSup ht hxT)
        exact False.elim (hn y (hSH hy)
          (href T U (hprop _ ht).1 hu (le_sSup ht) x hxT y (le (hSH hy)) hxy))
      · exact h.1
    have heq : U = H := le_antisymm hle (le_sSup hH)
    exact heq.symm ▸ (hprop _ hH).2
  obtain ⟨K,hK,hKc,hUK,x,hx,hn⟩ := hext U hu hcount
  let k : V := ⟨K,hK,hKc⟩
  have hchain : IsChain r (insert k D) :=
    hmax.1.insert fun H hH _ => Or.inr (show Adds L H.val K from by
      have hlu : H.val ≤ U := le_sSup (show H.val ∈ C from ⟨H,hH,rfl⟩)
      exact ⟨hlu.trans hUK,x,hx,fun y hy => hn y (hlu hy)⟩)
  have hk : k ∈ D := by
    rw [hmax.2 hchain (Set.subset_insert _ _)]
    exact Set.mem_insert _ _
  have hKU : K ≤ U := le_sSup (show K ∈ C from ⟨k,hk,rfl⟩)
  exact hn x (hKU hx) (hrefl K hK x hx)

end K814
