import K2180.RecursionPhysical

/-!
# The exact correction ratio and coherent transport
-/
namespace K2180.Recursion.Record
open Set
noncomputable section
variable {α β : Type*} {a : Record α β}

/-- Changing selected terminals leaves the original parameter unchanged
at every other point, including arbitrary previous blowups. -/
theorem Good.local_change (h : a.Good) (p' : β → Line) {x : ℝ}
    (hx : ∀ w j y, slot a.f.E a.f.t (w,j) y = x → p' j = a.p j) :
    (a.assign p').q x = a.q x :=
  change_only a.f.tower.toSetup p' h.stores.toSolution hx

theorem Good.same_off_band (h : a.Good) (p' : β → Line) {x : ℝ}
    (hx : x ∉ range a.f.b) : (a.assign p').K x = a.K x := by
  change a.f.tower.entry (a.f.ratio a.p p') (a.K x) = a.K x
  apply a.f.tower.entry_off
  rintro ⟨i,y,hy⟩
  have hb : a.f.b (a.f.c i y) = a.K x := (a.f.first i y).symm.trans hy
  refine hx ⟨a.M.symm (a.f.c i y),a.K.injective ?_⟩
  rw [h.readout,OrderIso.apply_symm_apply,hb]

/-- The internal and external changes agree as genuine total maps,
including at points outside all lifted chart images. -/
theorem Good.correspond (h : a.Good) (p' : β → Line) :
    (a.assign p').K * a.K⁻¹ = a.f.b.put ((a.assign p').M * a.M⁻¹) := by
  ext x
  by_cases hx : x ∈ range a.f.b
  · obtain ⟨y,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := a.M.surjective y
    rw [Chart.put_on,← h.readout z]
    change (a.assign p').K (a.K.symm (a.K (a.f.b z))) =
      a.f.b ((a.assign p').M (a.M.symm (a.M z)))
    rw [OrderIso.symm_apply_apply,OrderIso.symm_apply_apply]
    exact (h.terminal_change p').readout z
  rw [Chart.put_off _ _ hx]
  change (a.assign p').K (a.K.symm x) = x
  have ha : a.K.symm x ∉ range a.f.b := by
    rintro ⟨y,hy⟩
    refine hx ⟨a.M y,?_⟩
    rw [← h.readout,hy,OrderIso.apply_symm_apply]
  rw [h.same_off_band p' ha,OrderIso.apply_symm_apply]

theorem initial_read (f : Frame α β) (p : β → Line) :
    (start f p).K = f.b.put (start f p).M := by
  ext x
  by_cases hx : x ∈ range f.b
  · obtain ⟨y,rfl⟩ := hx
    rw [Chart.put_on]
    exact (start_good f p).readout y
  rw [Chart.put_off _ _ hx]
  apply f.tower.entry_off
  rintro ⟨i,y,hy⟩
  exact hx ⟨f.c i y,(f.first i y).symm.trans hy⟩

/-- A simultaneous lift of the real arrows determines a new record.
No additional tower or recovery identities are required. -/
def transport (a : Record α β) (L : Enlargement)
    {e' : ℕ × α → Chart} {t' : β → Chart} {S' : Line} {b' : Chart} {c' : α → Chart}
    (he : ∀ i, L.maps (a.f.E i) (e' i)) (ht : ∀ j, L.maps (a.f.t j) (t' j))
    (hs : L.maps a.f.S S') (hb : L.maps a.f.b b') (hc : ∀ i, L.maps (a.f.c i) (c' i))
    (p' : β → Line) (q' K' M' : Line) : Record α β where
  f := ⟨e',t',S',b',c',Enlargement.tower he ht hs a.f.tower,
    Enlargement.sep hc a.f.sep,
    fun i => Enlargement.agree (he (0,i)) (L.comp hb (hc i)) (a.f.first i)⟩
  p := p'
  q := q'
  K := K'
  M := M'

theorem transport_step (a : Record α β) (L : Enlargement)
    {e' : ℕ × α → Chart} {t' : β → Chart} {S' : Line} {b' : Chart} {c' : α → Chart}
    (he : ∀ i, L.maps (a.f.E i) (e' i)) (ht : ∀ j, L.maps (a.f.t j) (t' j))
    (hs : L.maps a.f.S S') (hb : L.maps a.f.b b') (hc : ∀ i, L.maps (a.f.c i) (c' i))
    {p' : β → Line} {q' K' M' : Line}
    (hp : ∀ j, L.maps (a.p j) (p' j)) (hq : L.maps a.q q') (hk : L.maps a.K K')
    (hm : L.maps a.M M') : Step a (a.transport L he ht hs hb hc p' q' K' M') :=
  Step.lift (L := L) ⟨he,ht,hs,hb,hc,hp,hq,hk,hm⟩

end
end K2180.Recursion.Record
