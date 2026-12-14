import K814.Input
import K814.Tower
import K814.Reflect
import K814.Ambient

namespace K814

noncomputable section
open Classical
def pick (H : Subgroup P) (x : P) : H := if h : x ∈ H then ⟨x,h⟩ else 1

@[simp] theorem pick_coe {H : Subgroup P} (x : H) : pick H x.val = x := by
  simp [pick]

theorem pick_val {H : Subgroup P} {x : P} (hx : x ∈ H) : (pick H x).val = x := by
  simp [pick,hx]

theorem inc_pick {H K : Subgroup P} (l : H ≤ K) {x : P} (hx : x ∈ H) :
    Subgroup.inclusion l (pick H x) = pick K x := by
  apply Subtype.ext
  exact (pick_val hx).trans (pick_val (l hx)).symm

theorem res {H K : Subgroup P} (h : Closed H) (k : Closed K) (l : H ≤ K)
    {x y : P} (hx : x ∈ H) (hy : y ∈ H) :
    R (pick K x) (pick K y) ↔ R (pick H x) (pick H y) := by
  simpa only [inc_pick l hx, inc_pick l hy] using
    R_reflect h k.1 (Subgroup.inclusion l) (Subgroup.inclusion_injective l) (pick H x) (pick H y)

def Level (a : P) (H : Subgroup P) (x y : P) : Prop :=
  R (pick H a) (pick H x) → Same (pick H x) (pick H y)

theorem level_res {H K : Subgroup P} (h : Closed H) (k : Closed K) (l : H ≤ K)
    {a x y : P} (ha : a ∈ H) (hx : x ∈ H) (hy : y ∈ H) :
    Level a K x y ↔ Level a H x y := by
  unfold Level Same
  rw [res h k l ha hx, res h k l hx hy, res h k l hy hx]

structure Region (B : Subgroup P) (b : P) (H : Subgroup P) : Prop where
  sub : B ≤ H
  free : FreeOn H
  closed : Closed H
  above : ∀ x ∈ H, ∃ y ∈ B, Level b H x y

theorem region_union {B : Subgroup P} {b : P} (hb : b ∈ B)
    (C : Set (Subgroup P)) (hn : C.Nonempty) (hd : DirectedOn (· ≤ ·) C)
    (hc : ∀ H ∈ C, Region B b H) : Region B b (sSup C) := by
  have hu := closed_union C hn hd (fun H h => (hc H h).closed)
  obtain ⟨T,ht⟩ := hn
  refine ⟨(hc T ht).sub.trans (le_sSup ht), ?_, hu, ?_⟩
  · intro g hg
    obtain ⟨H,hH,hh⟩ := (Subgroup.mem_sSup_of_directedOn ⟨T,ht⟩ hd).mp hg
    exact (hc H hH).free g hh
  · intro x hx
    obtain ⟨H,hH,hh⟩ := (Subgroup.mem_sSup_of_directedOn ⟨T,ht⟩ hd).mp hx
    have q := hc H hH
    obtain ⟨y,hy,he⟩ := q.above x hh
    exact ⟨y,hy,(level_res q.closed hu (le_sSup hH) (q.sub hb) hh (q.sub hy)).mpr he⟩

theorem small_of_region {B : Subgroup P} [Countable B] {b : P} {H : Subgroup P}
    (h : Region B b H) : Small (pick H b) := by
  refine ⟨Set.range (Subgroup.inclusion h.sub), Set.countable_range _, ?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := h.above x x.property
  refine ⟨pick H y, ⟨⟨y,hy⟩,Subtype.ext (pick_val (h.sub hy)).symm⟩, ?_⟩
  rw [Level, pick_coe] at he
  exact he hx

theorem cover_of_small {a : P} {H : Subgroup P} (h : Small (pick H a)) :
    Covers (Level a) H := by
  obtain ⟨S,hs,hc⟩ := h
  refine ⟨insert 1 (Subtype.val '' S), ?_, (hs.image _).insert 1, ?_⟩
  · rintro _ (rfl|⟨z,_,rfl⟩)
    · exact H.one_mem
    · exact z.property
  intro x hx
  by_cases ht : R (pick H a) (pick H x)
  · obtain ⟨y,hy,hyx⟩ := hc _ ht
    refine ⟨y,Set.mem_insert_of_mem _ ⟨y,hy,rfl⟩,fun _ => ?_⟩
    rw [pick_coe]
    exact hyx
  exact ⟨1,Set.mem_insert _ _,fun h' => (ht h').elim⟩

end
end K814
