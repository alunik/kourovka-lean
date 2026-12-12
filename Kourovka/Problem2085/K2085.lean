import K2085.Pure
import K2085.Minimal
import K2085.Reduction
import K2085.Series
import K2085.Regular
import K2085.Attach
import K2085.Voltage
import K2085.Joined
import K2085.Tree

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085

/-- A shortest representative satisfying the least-return test is quadratic. -/
theorem twice {α : Type} [Fintype α] [Nontrivial α] (w : Word α)
    (hcy : FreeGroup.IsCyclicallyReduced w) (hs : Short w) (h : Tame (FreeGroup.mk w)) :
    ∀ a, occ w a = 2 := by
  have hr := Tame.root _ h
  have hw : (FreeGroup.mk w).toWord = w := by
    rw [FreeGroup.toWord_mk, ← FreeGroup.isReduced_iff_reduce_eq]
    exact hcy.1
  have hd : ∀ a, 2 ≤ occ w a := by
    intro a
    simpa only [hw] using support _ h a
  have hne : w ≠ [] := by
    intro he
    have h0 := hd (Classical.arbitrary α)
    rw [he, Quadratic.occ_cnt, Quadratic.cnt_nil] at h0
    omega
  have hc := Whitehead.cuts w hne hs
  intro a
  by_contra ha
  have hb : ∃ x, 2 < occ w x := ⟨a,lt_of_le_of_ne (hd a) (Ne.symm ha)⟩
  obtain ⟨V,fV,⟨S⟩⟩ := seed_exists w hne hcy hr hc hd hb
  have hg := full_good w hne hcy hc hd
  obtain ⟨U,I,fU,fI,⟨R⟩⟩ := rich_of_regular w hne hg S (has_regular w hne hcy hr)
  obtain ⟨X,fX,Y,hY⟩ := join_tracks w R
  obtain ⟨o,H,n,ht,hgood,hh,hn,hm,hleast,hi⟩ := joined_witness w hne Y hY
  have bad := obstruction w hne hcy Y.p o ht hgood H hh n hn hm hleast
  exact (h.2 H n hn hm hleast).elim bad hi

/-- Kourovka 20.85 under the authors' ambient nonprimitivity convention.
Every tame almost primitive element has a basis description by disjoint
square and commutator blocks, with each basis letter used in one block. -/
theorem no_other_tame {α : Type} [Fintype α] [Nontrivial α] (g : FreeGroup α)
    (h : Tame g) : Surface g := by
  obtain ⟨w,e,hw,hcy,hs⟩ := short_exists g
  have hwg : FreeGroup.mk w = e g := by rw [hw, FreeGroup.mk_toWord]
  have ht : Tame (FreeGroup.mk w) := hwg.symm ▸ Tame.auto g h e
  have hf : ∀ f : FreeGroup α ≃* FreeGroup α, ∀ a, 2 ≤ occ (f (FreeGroup.mk w)).toWord a :=
    fun f => support _ (Tame.auto _ ht f)
  obtain ⟨f,bs,hbs,hnames⟩ := quadratic_surface w (twice w hcy hs ht) hf
  rw [hwg] at hbs
  exact ⟨e.trans f,bs,hbs,hnames⟩

/-- Under the nonprimitivity convention of Fine, Moldenhauer, Rosenberger and
Wienke, no further basis orbits occur, even allowing arbitrary subgroups in
the least-return condition. -/
theorem classification {α : Type} [Fintype α] [Nontrivial α] (g : FreeGroup α)
    (h : Tame g) : PureSurface g :=
  purify g (no_other_tame g h)

end K2085
