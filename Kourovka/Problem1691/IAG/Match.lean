import IAG.Core
import IAG.MaChain

/-!
## Back-and-forth for rich automorphisms

Keep a permutation on the entire basis but require agreement only on a
closed domain. This lets all changes of coordinates use actual permutations.
-/

set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup Set Cardinal
universe u
variable {X : Type u} {a b : Aut X}
namespace Match

def Good (a b : Aut X) (m : Piece X) : Prop :=
  Cl a m.D ∧ ∀ x ∈ m.D, b (of (m.p x)) = ren m.p (a (of x))

private theorem rename_eq {p q : Equiv.Perm X} {S : Set X} {w : FreeGroup X}
    (h : EqOn p q S) (hw : w ∈ span S) : ren p w = ren q w := by
  have hag : Ag (ren p) (ren q) S := by
    intro x hx
    rw [ren_of, ren_of, h hx]
  exact hag.word hw

private theorem rename_comp (p q : Equiv.Perm X) (w : FreeGroup X) :
    ren (p.trans q) w = ren q (ren p w) :=
  DFunLike.congr_fun (freeGroupCongr_trans p q).symm w

def rev (m : Piece X) : Piece X := ⟨m.p '' m.D, m.p.symm⟩

variable {m n : Piece X}

theorem Good.rev (h : Good a b m) : Good b a (rev m) := by
  constructor
  · apply (h.1.renamed m.p).ag
    rintro _ ⟨x, hx, rfl⟩
    rw [h.2 x hx, MulAut.mul_apply, MulAut.mul_apply, ren_inv_of, Equiv.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    change a (of (m.p.symm (m.p x))) = ren m.p.symm (b (of (m.p x)))
    rw [Equiv.symm_apply_apply, h.2 x hx]
    exact ((ren m.p).symm_apply_apply (a (of x))).symm

theorem Good.limit {I : Type u} (F : I → Piece X) (p : Equiv.Perm X)
    (hf : ∀ i, Good a b (F i)) (hp : ∀ i, EqOn p (F i).p (F i).D) :
    Good a b ⟨⋃ i, (F i).D, p⟩ := by
  constructor
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have inc := subset_iUnion (fun j => (F j).D) i
    exact ⟨mono inc ((hf i).1 x hi).1, mono inc ((hf i).1 x hi).2⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    change b (of (p x)) = ren p (a (of x))
    rw [hp i hi, (hf i).2 x hi, rename_eq (hp i) ((hf i).1 x hi).1]

variable [Infinite X]

/-- Patch the prescribed finite renaming onto the identity on the old range. -/
private theorem patch {B Y : Set X} (hs : Small B) (hf : Y.Finite)
    (r : Equiv.Perm X) (hfix : ∀ z ∈ Y ∩ B, r z = z)
    (hd : Disjoint (r '' (Y \ B)) B) :
    ∃ t : Equiv.Perm X, (∀ z ∈ B, t z = z) ∧ EqOn t r Y := by
  classical
  let f (x : X) := if x ∈ B then x else r x
  have hB {x : X} (hx : x ∈ B) : f x = x := ite_eq_left hx
  have hY {x : X} (hx : x ∈ Y) : f x = r x := by
    by_cases hb : x ∈ B
    · exact (hB hb).trans (hfix _ ⟨hx, hb⟩).symm
    · exact ite_eq_right hb
  have avoid {x : X} (hx : x ∈ B ∪ Y) (hn : x ∉ B) : f x ∉ B :=
    fun h => disjoint_left.mp hd ⟨x, ⟨hx.resolve_left hn, hn⟩, (hY (hx.resolve_left hn)).symm⟩ h
  have hinj : InjOn f (B ∪ Y) := by
    intro x hx y hy he
    by_cases u : x ∈ B
    · by_cases v : y ∈ B
      · exact (hB u).symm.trans (he.trans (hB v))
      · exact (avoid hy v ((he.symm.trans (hB u)).symm ▸ u)).elim
    · by_cases v : y ∈ B
      · exact (avoid hx u ((he.trans (hB v)).symm ▸ v)).elim
      · exact r.injective ((hY (hx.resolve_left u)).symm.trans
          (he.trans (hY (hy.resolve_left v))))
  obtain ⟨t, ht⟩ := (hs.union (small_fin hf)).extend hinj
  exact ⟨t, fun z hz => (ht (Or.inl hz)).trans (hB hz),
    fun z hz => (ht (Or.inr hz)).trans (hY hz)⟩

/-- The two restrictions have equal action on the overlap. Their quotient
is the required finite pattern relative to the old range. -/
private theorem transport {B Y : Set X} {c : Aut X}
    (hc : IA c) (hB : Cl c B) (hY : Cl c Y) (hs : Small B) (hf : Y.Finite)
    (hb : Rich b) :
    ∃ t : Equiv.Perm X, (∀ z ∈ B, t z = z) ∧
      ∀ z ∈ Y \ B, b (of (t z)) = ren t (c (of z)) := by
  obtain ⟨v, hv, hvc, hiv⟩ := restrictAut hY
  obtain ⟨w, hw, hwc, hiw⟩ := restrictAut (hY.inter hB)
  have hag : Ag v w (Y ∩ B) := fun z hz =>
    (hvc z hz.1).trans (hwc z hz).symm
  have fix : ∀ z ∈ Y ∩ B, (v * w⁻¹) (of z) = of z := by
    intro z hz
    exact (hag.word (hw.1 z hz).2).trans (w.apply_symm_apply (of z))
  have su : Supp (v * w⁻¹) ((Y ∩ B) ∪ (Y \ B)) := by
    rw [inter_union_sdiff]
    exact hv.mul (hw.inv.mono inter_subset_left)
  let p : Pattern X :=
    { P := Y ∩ B
      L := Y \ B
      fp := hf.subset inter_subset_left
      fl := hf.subset sdiff_subset
      dis := disjoint_left.mpr fun _ h k => k.2 h.2
      a := v * w⁻¹
      ia := (hiv hc).mul (hiw hc).inv
      su := su
      fixP := fix }
  obtain ⟨r, hd, hr, hr'⟩ := hb.2.2 p B hs
  obtain ⟨t, ht, ht'⟩ := patch hs hf r hr hd
  refine ⟨t, ht, ?_⟩
  intro z hz
  have hz' : z ∉ Y ∩ B := fun hz' => hz.2 hz'.2
  have he : (v * w⁻¹) (of z) = c (of z) := by
    rw [MulAut.mul_apply, hw.inv.2 z hz', hvc z hz.1]
  rw [ht' hz.1, hr' z hz, rename_eq ht' (hY z hz.1).1]
  exact congrArg (ren r) he

private theorem forward (ha : Rich a) (hb : Rich b) (hm : Good a b m)
    (hs : Small m.D) (x : X) :
    ∃ n : Piece X, Good a b n ∧ Ext m n ∧ x ∈ n.D ∧ (n.D \ m.D).Finite := by
  obtain ⟨Y, hf, hx, _, hy⟩ := ha.2.1 x (mem_univ x)
  have hsize : Small (m.p '' m.D) := mk_image_le.trans_lt hs
  obtain ⟨t, ht, hnew⟩ := transport (ha.1.conj (ren m.p)) (hm.1.renamed m.p)
    (hy.renamed m.p) hsize (hf.image _) hb
  let p := m.p.trans t
  have he : EqOn p m.p m.D := fun z hz => ht _ ⟨z, hz, rfl⟩
  refine ⟨⟨m.D ∪ Y, p⟩, ⟨hm.1.union hy, ?_⟩, ⟨subset_union_left, he⟩, Or.inr hx,
    hf.subset ?_⟩
  · intro z hz
    change b (of (p z)) = ren p (a (of z))
    by_cases h : z ∈ m.D
    · rw [he h, hm.2 z h, rename_eq he (hm.1 z h).1]
    have hnot : m.p z ∉ m.p '' m.D := by
      rintro ⟨y, hy', eq⟩
      exact h (m.p.injective eq ▸ hy')
    have hh := hnew (m.p z) ⟨⟨z, hz.resolve_left h, rfl⟩, hnot⟩
    rw [MulAut.mul_apply, MulAut.mul_apply, ren_inv_of, Equiv.symm_apply_apply] at hh
    exact hh.trans (rename_comp m.p t _).symm
  · exact fun z hz => hz.1.resolve_left hz.2

omit [Infinite X] in
/-- Reversing a larger reverse match gives a larger forward match, and
only finitely many new letters if that was true on the reverse side. -/
private theorem reverse_ext (h : Ext (rev m) n) (hf : (n.D \ (rev m).D).Finite) :
    Ext m (rev n) ∧ ((rev n).D \ m.D).Finite := by
  have he (x : X) (hx : x ∈ m.D) : n.p (m.p x) = x :=
    (h.2 (show m.p x ∈ (rev m).D from ⟨x, hx, rfl⟩)).trans (m.p.symm_apply_apply x)
  constructor
  · constructor
    · exact fun x hx => ⟨m.p x, h.1 ⟨x, hx, rfl⟩, he x hx⟩
    · intro x hx
      exact (n.p.symm_apply_eq.mpr (he x hx).symm)
  · apply (hf.image n.p).subset
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rintro ⟨y, hy, rfl⟩
    exact hn ((he y hy).symm ▸ hy)

theorem step (ha : Rich a) (hb : Rich b) (m : Piece X) (hm : Good a b m)
    (hs : Small m.D) (x : X) :
    ∃ n : Piece X, Good a b n ∧ Ext m n ∧ x ∈ n.D ∧ x ∈ n.p '' n.D ∧
      (n.D \ m.D).Finite := by
  obtain ⟨n, hn, hmn, hx, hf⟩ := forward ha hb hm hs x
  have hnsmall : Small n.D := by
    have hi : n.D ⊆ m.D ∪ (n.D \ m.D) := by
      intro z hz
      by_cases h : z ∈ m.D
      · exact Or.inl h
      · exact Or.inr ⟨hz,h⟩
    exact (mk_le_mk_of_subset hi).trans_lt (hs.union (small_fin hf))
  have hrsmall : Small (rev n).D := mk_image_le.trans_lt hnsmall
  obtain ⟨t, ht, hnt, hy, hg⟩ := forward hb ha hn.rev hrsmall x
  obtain ⟨hnr, hfin⟩ := reverse_ext hnt hg
  refine ⟨rev t, ht.rev, hmn.trans hnr, hnr.1 hx, ?_, ?_⟩
  · exact ⟨t.p x, ⟨x, hy, rfl⟩, t.p.symm_apply_apply x⟩
  · apply (hf.union hfin).subset
    intro z hz
    by_cases h : z ∈ n.D
    · exact Or.inl ⟨h, hz.2⟩
    · exact Or.inr ⟨hz.1, h⟩

end Match

/-- The extension property and local finite closed sets determine one
orbit of automorphisms under basis permutations, in every infinite rank. -/
theorem matching [Infinite X] (a b : Aut X) (ha : Rich a) (hb : Rich b) :
    ∃ p : Equiv.Perm X, b = ren p * a * (ren p)⁻¹ := by
  obtain ⟨p, hp⟩ := Match.total (Match.Good a b) (Match.step ha hb) Match.Good.limit
  refine ⟨p, ?_⟩
  have hh : b.toMonoidHom = (ren p * a * (ren p)⁻¹).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro z
    change b (of z) = (ren p * a * (ren p)⁻¹) (of z)
    rw [MulAut.mul_apply, MulAut.mul_apply, ren_inv_of]
    have h : b (of (p (p.symm z))) = ren p (a (of (p.symm z))) :=
      hp.2 _ (mem_univ _)
    rwa [Equiv.apply_symm_apply] at h
  have e := DFunLike.congr_fun hh
  exact MulEquiv.ext e

end IAG
