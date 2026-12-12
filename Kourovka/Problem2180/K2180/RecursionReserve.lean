import K2180.RecursionWords

/-!
# Countable lists of arrows suffice for controller enlargement
-/
namespace K2180.Recursion
open Set
noncomputable section

namespace Record
variable {α β : Type*}

def charts (a : Record α β) : Set Chart :=
  range a.f.E ∪ range a.f.t ∪ range a.f.c ∪ {a.f.b}

def lines (a : Record α β) : Set Line :=
  range a.p ∪ {a.q} ∪ {a.K} ∪ {a.M} ∪ {a.f.S}

theorem charts_small [Countable α] [Countable β] (a : Record α β) :
    a.charts.Countable :=
  (((countable_range _).union (countable_range _)).union (countable_range _)).union
    (countable_singleton _)

theorem lines_small [Countable β] (a : Record α β) : a.lines.Countable :=
  ((((countable_range _).union (countable_singleton _)).union (countable_singleton _)).union
    (countable_singleton _)).union (countable_singleton _)

theorem raise (a : Record α β) (L : Enlargement)
    (hc : ∀ c ∈ a.charts, ∃ c' : Chart, L.maps c c')
    (hl : ∀ f ∈ a.lines, ∃ f' : Line, L.maps f f') :
    ∃ a' : Record α β, Lift a a' L := by
  choose E hE using fun i => hc (a.f.E i) (Or.inl (Or.inl (Or.inl ⟨i,rfl⟩)))
  choose t ht using fun j => hc (a.f.t j) (Or.inl (Or.inl (Or.inr ⟨j,rfl⟩)))
  choose c hk using fun i => hc (a.f.c i) (Or.inl (Or.inr ⟨i,rfl⟩))
  obtain ⟨b,hb⟩ := hc a.f.b (Or.inr rfl)
  choose p hp using fun j => hl (a.p j) (Or.inl (Or.inl (Or.inl (Or.inl ⟨j,rfl⟩))))
  obtain ⟨q,hq⟩ := hl a.q (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
  obtain ⟨K,hK⟩ := hl a.K (Or.inl (Or.inl (Or.inr rfl)))
  obtain ⟨M,hM⟩ := hl a.M (Or.inl (Or.inr rfl))
  obtain ⟨S,hS⟩ := hl a.f.S (Or.inr rfl)
  exact ⟨a.transport L hE ht hS hb hk p q K M,⟨hE,ht,hS,hb,hk,hp,hq,hK,hM⟩⟩

end Record

namespace Access
variable {ι : Type*} {α β : ι → Type*} {A : ∀ i, Record (α i) (β i)}
    {I O Y : ι → Chart} {W U C : Line}

def keptCharts (A : ∀ i, Record (α i) (β i)) (I O Y : ι → Chart) : Set Chart :=
  range I ∪ range O ∪ range Y ∪ ⋃ i, (A i).charts

def keptLines (A : ∀ i, Record (α i) (β i)) : Set Line := ⋃ i, (A i).lines

theorem charts_small [Countable ι] [∀ i, Countable (α i)] [∀ i, Countable (β i)]
    (A : ∀ i, Record (α i) (β i)) (I O Y : ι → Chart) :
    (keptCharts A I O Y).Countable :=
  (((countable_range _).union (countable_range _)).union (countable_range _)).union
    (countable_iUnion fun i => (A i).charts_small)

theorem lines_small [Countable ι] [∀ i, Countable (β i)] (A : ∀ i, Record (α i) (β i)) :
    (keptLines A).Countable :=
  countable_iUnion fun i => (A i).lines_small


theorem Controller.reserve (h : Controller I O Y A W U C)
    (L : Enlargement) (hc : ∀ c ∈ keptCharts A I O Y, ∃ c' : Chart, L.maps c c')
    (hl : ∀ f ∈ keptLines A, ∃ f' : Line, L.maps f f')
    {W' U' C' : Line} (hw : L.maps W W') (hu : L.maps U U') (hk : L.maps C C')
    (hg : ∀ F, IsOpen F → EqOn U id F → EqOn U' id (L.π ⁻¹' F)) :
    ∃ (I' O' Y' : ι → Chart) (A' : ∀ i, Record (α i) (β i)),
      (∀ i, L.maps (I i) (I' i)) ∧
      (∀ i, L.maps (O i) (O' i)) ∧
      (∀ i, L.maps (Y i) (Y' i)) ∧
      (∀ i, Record.Lift (A i) (A' i) L) ∧
      Controller I' O' Y' A' W' U' C' := by
  choose I' hi using fun i => hc (I i) (Or.inl (Or.inl (Or.inl ⟨i,rfl⟩)))
  choose O' ho using fun i => hc (O i) (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩)))
  choose Y' hy using fun i => hc (Y i) (Or.inl (Or.inr ⟨i,rfl⟩))
  choose A' ha using fun i => (A i).raise L
    (fun c e => hc c (Or.inr (mem_iUnion.mpr ⟨i,e⟩)))
    (fun f e => hl f (mem_iUnion.mpr ⟨i,e⟩))
  exact ⟨I',O',Y',A',hi,ho,hy,ha,h.lift hi ho hy ha hw hu hk hg⟩

#print axioms Controller.reserve
end Access
end
end K2180.Recursion
