import K957.Statement
import Mathlib.Order.Preorder.Finite

/-! Extraction of an essential diamond of normal subgroups. -/

namespace K957

variable {G : Type} [Group G]

private theorem modInf (X : Subgroup G) {N Y : Subgroup G} [N.Normal] (h : N ≤ Y) :
    (X ⊔ N) ⊓ Y = (X ⊓ Y) ⊔ N := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx.1
    have hyY : y ∈ Y := by
      simpa using Y.mul_mem hx.2 (Y.inv_mem (h hz))
    exact Subgroup.mul_mem_sup ⟨hy, hyY⟩ hz
  · exact sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      (le_inf le_sup_right h)

private theorem crossInf {A B D P T : Subgroup G} [D.Normal] [P.Normal]
    (hab : A ⊓ B = T) (hd : D ≤ A) (ht : T ≤ D) (hp : P ≤ B ⊔ D) :
    (A ⊔ P) ⊓ (B ⊔ D) = D ⊔ P := by
  rw [modInf A hp, inf_comm A, modInf B hd, inf_comm B, hab, sup_eq_right.mpr ht]

private theorem supReduce {A D : Subgroup G} (P : Subgroup G) (h : D ≤ A) :
    A ⊔ (D ⊔ P) = A ⊔ P := by rw [← sup_assoc, sup_eq_left.mpr h]

private theorem supPair (a b T : Subgroup G) :
    (a ⊔ T) ⊔ (b ⊔ T) = a ⊔ b ⊔ T := by
  rw [sup_assoc, sup_left_comm T b, sup_idem, sup_assoc]

private def Separated (T A B C : Subgroup G) : Prop :=
  A ⊓ B = T ∧ A ⊓ C = T ∧ B ⊓ C = T

private def Admissible (a b c T : Subgroup G) : Prop :=
  T.Normal ∧ ¬ a ⊔ b ≤ T ∧ Separated T (a ⊔ T) (b ⊔ T) (c ⊔ T)

private theorem seed {a b c : Subgroup G} [a.Normal] [b.Normal] [c.Normal]
    (hab : a ⊓ b = ⊥) (hlt : c < a ⊔ b) :
    Admissible a b c ((a ⊓ c) ⊔ (b ⊓ c)) := by
  let D := a ⊓ c
  let P := b ⊓ c
  have hd : D ≤ a := inf_le_left
  have hp : P ≤ b := inf_le_left
  have hc : D ⊔ P ≤ c := sup_le inf_le_right inf_le_right
  have hb : b ⊔ (D ⊔ P) = b ⊔ D := by rw [sup_comm D P, supReduce D hp]
  change Admissible a b c (D ⊔ P)
  refine ⟨inferInstance, fun h => hlt.not_ge (h.trans hc), ?_⟩
  unfold Separated
  rw [supReduce P hd, hb, sup_eq_left.mpr hc]
  refine ⟨crossInf hab hd bot_le (hp.trans le_sup_left), ?_, ?_⟩
  · exact modInf a (show P ≤ c from inf_le_right)
  · rw [modInf b (show D ≤ c from inf_le_right), sup_comm D P]

/-- Maximality expressed using the three subgroups already enlarged by T. -/
private def MaxSep (T A B C : Subgroup G) : Prop :=
  ∀ W : Subgroup G, W.Normal → T ≤ W → ¬ A ⊔ B ≤ W →
    Separated W (A ⊔ W) (B ⊔ W) (C ⊔ W) → W ≤ T

private theorem atomFirst {A B C T : Subgroup G} [B.Normal] [C.Normal]
    (h : Separated T A B C) (heq : A ⊔ B = A ⊔ C)
    (hne : ¬ A ⊔ B ≤ T) (hm : MaxSep T A B C) : AtomOver T A := by
  obtain ⟨hab, hac, hbc⟩ := h
  have hta : T ≤ A := hab.symm.le.trans inf_le_left
  have htb : T ≤ B := hab.symm.le.trans inf_le_right
  have htc : T ≤ C := hac.symm.le.trans inf_le_right
  refine ⟨lt_of_le_not_ge hta ?_, ?_⟩
  · intro ha
    have hB : A ⊔ B ≤ B := sup_le (ha.trans htb) le_rfl
    have hC : A ⊔ B ≤ C := heq.le.trans (sup_le (ha.trans htc) le_rfl)
    exact hne ((le_inf hB hC).trans hbc.le)
  · intro D hD ht hd
    let P := B ⊓ (C ⊔ D)
    have hp : P ≤ B := inf_le_left
    have hp' : P ≤ C ⊔ D := inf_le_right
    have hda : (D ⊔ P) ⊓ A = D := by
      rw [sup_comm D P, modInf P hd]
      apply sup_eq_right.mpr
      exact (le_inf inf_le_right (inf_le_left.trans hp)).trans (hab.le.trans ht.le)
    apply le_antisymm hd
    by_contra hnot
    have hproper : ¬ A ⊔ B ≤ D ⊔ P := by
      intro hw
      exact hnot ((le_inf (le_sup_left.trans hw) le_rfl).trans hda.le)
    have hw := hm (D ⊔ P) inferInstance (ht.le.trans le_sup_left) hproper
    apply ht.not_ge
    refine le_sup_left.trans (hw ?_)
    have hB : B ⊔ (D ⊔ P) = B ⊔ D := by rw [sup_comm D P, supReduce D hp]
    have hC : C ⊔ (D ⊔ P) = C ⊔ D := by rw [← sup_assoc, sup_eq_left.mpr hp']
    unfold Separated
    rw [supReduce P hd, hB, hC]
    refine ⟨crossInf hab hd ht.le (hp.trans le_sup_left), crossInf hac hd ht.le hp', ?_⟩
    rw [modInf B (show D ≤ C ⊔ D from le_sup_right), sup_comm D P]

private theorem liftInf {A B T N : Subgroup G} [B.Normal] [N.Normal]
    (hab : A ⊓ B = T) (ht : T ≤ N) (hn : N ⊓ (A ⊔ B) ≤ T) :
    (A ⊔ N) ⊓ (B ⊔ N) = N := by
  have hB : (B ⊔ N) ⊓ (A ⊔ B) ≤ B := by
    rw [sup_comm B N, modInf N (show B ≤ A ⊔ B from le_sup_right)]
    exact sup_le (hn.trans (hab.symm.le.trans inf_le_right)) le_rfl
  rw [modInf A (show N ≤ B ⊔ N from le_sup_right)]
  apply sup_eq_right.mpr
  have hx : A ⊓ (B ⊔ N) ≤ B :=
    (le_inf inf_le_right (inf_le_left.trans le_sup_left)).trans hB
  exact (le_inf inf_le_left hx).trans (hab.le.trans ht)

private theorem diagramOfMax {A B C T : Subgroup G} [A.Normal] [B.Normal] [C.Normal]
    (h : Separated T A B C) (jac : A ⊔ B = A ⊔ C) (jbc : A ⊔ B = B ⊔ C)
    (hne : ¬ A ⊔ B ≤ T) (hm : MaxSep T A B C) : Diagram T A B C := by
  refine ⟨h.1, h.2.1, h.2.2, jac, jbc, atomFirst h jac hne hm, ?_, ?_, ?_⟩
  · have hba : B ⊔ A = A ⊔ B := sup_comm _ _
    have h' : Separated T B A C := ⟨(inf_comm _ _).trans h.1, h.2.2, h.2.1⟩
    refine atomFirst h' (hba.trans jbc) (fun p => hne (hba.ge.trans p)) ?_
    intro W hw ht hp hs
    exact hm W hw ht (fun p => hp (hba.le.trans p))
      ⟨(inf_comm _ _).trans hs.1, hs.2.2, hs.2.1⟩
  · have hca : C ⊔ A = A ⊔ B := (sup_comm _ _).trans jac.symm
    have h' : Separated T C A B :=
      ⟨(inf_comm _ _).trans h.2.1, (inf_comm _ _).trans h.2.2, h.1⟩
    refine atomFirst h' (hca.trans (jbc.trans (sup_comm _ _))) (fun p => hne (hca.ge.trans p)) ?_
    intro W hw ht hp hs
    exact hm W hw ht (fun p => hp (hca.le.trans p))
      ⟨hs.2.2, (inf_comm _ _).trans hs.1, (inf_comm _ _).trans hs.2.1⟩
  · intro N hN ht
    have htV : T ≤ A ⊔ B := h.1.symm.le.trans (inf_le_left.trans le_sup_left)
    refine lt_of_le_not_ge (le_inf ht.le htV) ?_
    intro hn
    have hp : ¬ A ⊔ B ≤ N := fun p => hne ((le_inf p le_rfl).trans hn)
    have hnac : N ⊓ (A ⊔ C) ≤ T := by rw [← jac]; exact hn
    have hnbc : N ⊓ (B ⊔ C) ≤ T := by rw [← jbc]; exact hn
    exact ht.not_ge (hm N hN ht.le hp
      ⟨liftInf h.1 ht.le hn, liftInf h.2.1 ht.le hnac, liftInf h.2.2 ht.le hnbc⟩)

/-- Enlarge the three kernels by a maximal common normal subgroup preserving
their pairwise intersections and keeping their common join nontrivial. -/
theorem extract {G : Type} [Group G] [Finite G] (a b c : Subgroup G)
    [a.Normal] [b.Normal] [c.Normal] (hab : a ⊓ b = ⊥)
    (hac : a ⊔ b = a ⊔ c) (hbc : a ⊔ b = b ⊔ c) (hlt : c < a ⊔ b) :
    ∃ T : Subgroup G, T.Normal ∧ ¬ a ⊔ b ≤ T ∧ Diagram T (a ⊔ T) (b ⊔ T) (c ⊔ T) := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let s : Set (Subgroup G) := {T | Admissible a b c T}
  obtain ⟨T, ht, hmax⟩ := s.toFinite.exists_maximal ⟨_, seed hab hlt⟩
  change Admissible a b c T at ht
  obtain ⟨hT, hne, hs⟩ := ht
  refine ⟨T, hT, hne, diagramOfMax hs ?_ ?_ ?_ ?_⟩
  · rw [supPair, supPair, hac]
  · rw [supPair, supPair, hbc]
  · rw [supPair]
    exact fun h => hne (le_sup_left.trans h)
  · intro W hw htW hp h
    refine hmax (show Admissible a b c W from ⟨hw, ?_, ?_⟩) htW
    · rw [supPair] at hp
      exact fun habW => hp (sup_le habW htW)
    · simp only [sup_assoc, sup_eq_right.mpr htW] at h
      exact h

end K957
