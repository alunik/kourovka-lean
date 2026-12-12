import K2180.TransportTargets

/-! Local recognition of an adjacent marker and the sign at the gap
midpoint, with the left and right slots read in site coordinates. -/
namespace K2180.Transport
open Set Local K2179.Recurrence K2179.Selectors
open K2179.Localized (Site shift chart)
open K2179.LocalRules (doubled)
noncomputable section

def opposite (p : Site) : Site := (p.1,!p.2)

theorem opposite_label {p q : Site} {s : ℕ} (h : label s p = label s q) :
    label s (opposite p) = label s (opposite q) := by
  have hf (p : Site) (k : ℤ) :
      sign ternary (doubled (opposite p)) k = !sign ternary (doubled p) (-k) := by
    rcases p with ⟨n,_|_⟩ <;> simp [opposite,sign,doubled,sub_eq_add_neg]
  refine word_eq.mpr ⟨(word_eq.mp h).1,?_⟩
  intro k hk
  rw [hf,hf,(word_eq.mp h).2 (-k) (by omega)]

def offset (p q : Site) : ℤ := if p.2 then q.1 - p.1 else p.1 - q.1

theorem offset_shift (p : Site) (k : ℤ) : offset p (shift k p) = k := by
  rcases p with ⟨n,_|_⟩ <;> simp [offset,shift]

theorem shift_offset (p q : Site) :
    (shift (offset p q) p).1 = q.1 := by
  rcases p with ⟨n,_|_⟩ <;> simp [offset,shift]


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P)

theorem marker_mem (p : Site) :
    p ∈ shifted P.U.T (-P.k) ↔ ∃ i, M.mark i = p := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := M.u.surjective ⟨shift (-(-P.k)) p,h⟩
    exact ⟨i,by rw [M.at_u,hi]; exact K2179.Localized.shift_cancel p (-P.k)⟩
  rintro ⟨i,rfl⟩
  exact (mem_shifted (-P.k)).mpr (M.u i).property

def look (s : ℕ) : ℕ := 2*M.bound.natAbs + (2*(-P.k).natAbs + P.U.radius + s)

theorem seen {i j : ℤ} {s : ℕ} (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j))
    (u : ℤ) (hu : (offset (M.mark i) (M.mark u)).natAbs ≤ M.bound.natAbs) :
    ∃ v, offset (M.mark i) (M.mark u) = offset (M.mark j) (M.mark v) ∧
      (M.dir i = M.dir u ↔ M.dir j = M.dir v) ∧ label s (M.mark u) = label s (M.mark v) := by
  let k := offset (M.mark i) (M.mark u)
  let b := 2*(-P.k).natAbs + P.U.radius
  have h' := shifted_label (k := k) (s := b+s) h (by unfold look; dsimp only [b,k]; omega)
  have transfer (p : Site) (e : label (b+s) (M.mark u) = label (b+s) p) :
      ∃ v, M.mark v = p ∧ label s (M.mark u) = label s (M.mark v) := by
    have inU := (M.marker_mem (M.mark u)).mpr ⟨u,rfl⟩
    have inP := (shifted_rule P.U.rule (-P.k) _ _ (word_shrink e (by unfold b; omega))).mp inU
    obtain ⟨v,hv⟩ := (M.marker_mem p).mp inP
    exact ⟨v,hv,by rw [hv]; exact word_shrink e (by omega)⟩
  by_cases eq : M.dir i = M.dir u
  · have hu' : shift k (M.mark i) = M.mark u := Prod.ext (shift_offset _ _) eq
    rw [hu'] at h'
    obtain ⟨v,hv,e⟩ := transfer _ h'
    refine ⟨v,?_,?_,e⟩
    · rw [hv,offset_shift]
    exact iff_of_true eq (congrArg Prod.snd hv).symm
  have ne : (!(M.mark i).2) = (M.mark u).2 := by
    unfold dir at eq
    cases hi : (M.mark i).2 <;> cases hu : (M.mark u).2 <;> simp [hi,hu] at eq ⊢
  have hu' : opposite (shift k (M.mark i)) = M.mark u := Prod.ext (shift_offset _ _) ne
  have e' := opposite_label h'
  rw [hu'] at e'
  obtain ⟨v,hv,e⟩ := transfer _ e'
  refine ⟨v,?_,?_,e⟩
  · rw [hv]
    exact (offset_shift _ _).symm
  refine iff_of_false eq ?_
  unfold dir
  rw [hv]
  change (M.mark j).2 ≠ !(M.mark j).2
  cases (M.mark j).2 <;> decide

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P)

def neighbor (slot : Bool) (i : ℤ) : ℤ := if M.dir i = slot then i-1 else i+1

def step (slot : Bool) (i : ℤ) : ℤ := offset (M.mark i) (M.mark (M.neighbor slot i))

theorem step_signed (slot : Bool) (i : ℤ) :
    (if slot then M.step slot i < 0 else 0 < M.step slot i) ∧
      (M.step slot i).natAbs ≤ M.bound.natAbs := by
  have a := M.gap (i-1)
  rw [sub_add_cancel] at a
  have b := M.gap i
  have c := M.increasing (show i-1 < i by omega)
  have d := M.increasing (show i < i+1 by omega)
  unfold step offset neighbor dir
  unfold pos at a b c d
  cases slot <;> cases h : (M.mark i).2 <;> simp <;> omega

theorem nearest (slot : Bool) (i u : ℤ)
    (h : if slot then offset (M.mark i) (M.mark u) < 0 else 0 < offset (M.mark i) (M.mark u)) :
    (M.step slot i).natAbs ≤ (offset (M.mark i) (M.mark u)).natAbs := by
  have left (e : M.pos u < M.pos i) : M.pos u ≤ M.pos (i-1) :=
    M.increasing.monotone (by have := M.increasing.lt_iff_lt.mp e; omega)
  have right (e : M.pos i < M.pos u) : M.pos (i+1) ≤ M.pos u :=
    M.increasing.monotone (by have := M.increasing.lt_iff_lt.mp e; omega)
  have a := M.increasing (show i-1 < i by omega)
  have b := M.increasing (show i < i+1 by omega)
  unfold pos at left right a b
  unfold step neighbor dir
  unfold offset at h ⊢
  cases slot <;> cases hd : (M.mark i).2 <;> simp [hd] at h ⊢ <;> omega

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {i j : ℤ} {s : ℕ}

theorem step_le (slot : Bool) (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) :
    (M.step slot j).natAbs ≤ (M.step slot i).natAbs := by
  obtain ⟨v,hv,_⟩ := M.seen h (M.neighbor slot i) (M.step_signed slot i).2
  have he : M.step slot i = offset (M.mark j) (M.mark v) := hv
  rw [he]
  apply M.nearest
  rw [← he]
  exact (M.step_signed slot i).1

theorem step_eq (slot : Bool) (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) :
    M.step slot i = M.step slot j := by
  have a := M.step_le slot h
  have b := M.step_le slot h.symm
  have c := (M.step_signed slot i).1
  have d := (M.step_signed slot j).1
  cases slot <;> simp at c d <;> omega

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {i j : ℤ} {s : ℕ}

theorem adjacent (slot : Bool) (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) :
    (M.dir i = M.dir (M.neighbor slot i) ↔ M.dir j = M.dir (M.neighbor slot j)) ∧
    label s (M.mark (M.neighbor slot i)) = label s (M.mark (M.neighbor slot j)) := by
  obtain ⟨v,hv,z⟩ := M.seen h (M.neighbor slot i) (M.step_signed slot i).2
  have e : offset (M.mark j) (M.mark v) = offset (M.mark j) (M.mark (M.neighbor slot j)) :=
    hv.symm.trans (M.step_eq slot h)
  have eq : v = M.neighbor slot j := by
    apply M.increasing.injective
    unfold pos
    unfold offset at e
    split at e <;> omega
  exact eq ▸ z

theorem own_iff (slot : Bool) (i : ℤ) :
    Seam.owner M.tag (Seam.atEnd M.dir slot i) = i ↔
      sign ternary (doubled (M.mark i)) (M.step slot i) = slot := by
  unfold Seam.owner Seam.atEnd tag step neighbor dir offset pos
  cases slot <;> cases h : (M.mark i).2 <;> simp [h,sign,doubled] <;>
    ring_nf

end Markers


namespace Markers
variable {U : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair U D r}
variable (M : Markers P) {i j : ℤ} {s : ℕ}

theorem owns (slot : Bool) (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) :
    Seam.owner M.tag (Seam.atEnd M.dir slot i) = i ↔
    Seam.owner M.tag (Seam.atEnd M.dir slot j) = j := by
  rw [M.own_iff,M.own_iff,M.step_eq slot h]
  have bound : (M.step slot j).natAbs ≤ M.look s := by
    have := (M.step_signed slot j).2
    unfold look
    omega
  rw [(word_eq.mp h).2 _ bound]

theorem shrink (h : label (M.look s) (M.mark i) = label (M.look s) (M.mark j)) :
    label s (M.mark i) = label s (M.mark j) :=
  word_shrink h (by unfold look; omega)

end Markers

#print axioms Markers.adjacent
#print axioms Markers.owns

end
end K2180.Transport
