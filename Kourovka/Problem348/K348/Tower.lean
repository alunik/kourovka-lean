import K348.Sums
import K348.Sound
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Algebra.Group.TransferInstance

set_option autoImplicit false
universe u
namespace K348
open Cardinal

noncomputable section

/-- All presentations on a fixed choice of carrier for each cardinal, with a size cutoff. -/
private abbrev Index (X : Cls.{u}) (k : Cardinal.{u}) :=
  Σ c : Set.Iic k, {g : Group c.val.out // @X c.val.out g}

private def present {X : Cls.{u}} {k : Cardinal.{u}} (i : Index X k) : Table.{u} :=
  @Table.mk i.1.val.out i.2.val

private def extendIndex {X : Cls.{u}} {k l : Cardinal.{u}} (h : k ≤ l) :
    Index X k ↪ Index X l where
  toFun i := ⟨⟨i.1.val, le_trans i.1.property h⟩, i.2⟩
  inj' := by
    rintro ⟨⟨a, ha⟩, ga⟩ ⟨⟨b, hb⟩, gb⟩ he
    have hab : a = b := congrArg (fun i : Index X l => i.1.val) he
    subst b
    have hg : ga = gb := eq_of_heq (Sigma.mk.inj he).2
    subst gb
    rfl

private def coord (X : Cls.{u}) (k : Cardinal.{u}) (i : Shrink.{u} (Index X k)) : Table.{u} :=
  present ((equivShrink.{u} (Index X k)).symm i)

private def universal (X : Cls.{u}) (k : Cardinal.{u}) : Table.{u} :=
  sumTable (coord X k)

private theorem universal_mem {X : Cls.{u}} (hx : Radical X) (k : Cardinal.{u}) :
    X (universal X k) :=
  sum_mem hx (coord X k) (fun i => ((equivShrink.{u} (Index X k)).symm i).2.property)

private theorem universal_onto {X : Cls.{u}} (hx : Radical X) {k : Cardinal.{u}}
    (G : Type u) [Group G] (hG : X G) (hle : #G ≤ k) :
    Onto (universal X k) G := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_out (#G))
  let g := e.group
  let m : @MulEquiv (#G).out G g.toMul _ := e.mulEquiv
  have h : @X (#G).out g := hx.image m.symm.toMonoidHom m.symm.surjective hG
  let j : Index X k := ⟨⟨#G, hle⟩, ⟨g, h⟩⟩
  have ep := sum_onto (coord X k) ((equivShrink.{u} (Index X k)) j)
  have hj : coord X k (equivShrink.{u} (Index X k) j) = present j := by
    unfold coord
    rw [Equiv.symm_apply_apply]
  rw [hj] at ep
  obtain ⟨f, hf⟩ := ep
  exact ⟨m.toMonoidHom.comp f, m.surjective.comp hf⟩

private theorem universal_proj (X : Cls.{u}) {k l : Cardinal.{u}} (h : k ≤ l) :
    Onto (universal X l) (universal X k) := by
  let a := equivShrink.{u} (Index X k)
  let b := equivShrink.{u} (Index X l)
  let e := a.symm.toEmbedding.trans ((extendIndex h).trans b.toEmbedding)
  apply sum_proj (coord X k) (coord X l) e
  intro i
  change present (b.symm (b (extendIndex h (a.symm i)))) = present (a.symm i)
  rw [Equiv.symm_apply_apply]
  rfl

private def level (X Y : Cls.{u}) (k : Cardinal.{u}) : Vertex.{u} :=
  ⟨universal X k, universal Y k⟩

private theorem level_mono (X Y : Cls.{u}) {k l : Cardinal.{u}} (h : k ≤ l) :
    Above (level X Y l) (level X Y k) :=
  ⟨universal_proj X h, universal_proj Y h⟩

theorem cover_of_product {X Y R : Cls.{u}} (hx : Radical X) (hy : Radical Y)
    (nx : Nonunit X) (ny : Nonunit Y) (he : ProdCls X Y = R) :
    ∃ C : Set Vertex.{u}, Cover R C := by
  obtain ⟨U, _, nu, hu⟩ := nx
  obtain ⟨V, _, nv, hv⟩ := ny
  let k₀ := max (#U) (#V)
  refine ⟨{v | ∃ k ≥ k₀, v = level X Y k}, ?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨_, hU⟩ := universal_onto hx U hu ((le_max_left _ _).trans hk)
    obtain ⟨_, hV⟩ := universal_onto hy V hv ((le_max_right _ _).trans hk)
    exact safe_of_product hx hy he _ hU.nontrivial hV.nontrivial
      (universal_mem hx k) (universal_mem hy k)
  · rintro _ ⟨k, _, rfl⟩ _ ⟨l, _, rfl⟩
    exact (le_total k l).imp (level_mono X Y) (level_mono X Y)
  · intro G inst hG
    rw [← he] at hG
    obtain ⟨N, hn, hN, hQ⟩ := hG
    let k := max k₀ (max (#N) (#(G ⧸ N)))
    refine ⟨level X Y k, ⟨k, le_max_left _ _, rfl⟩, N, hn, ?_, ?_⟩
    · exact universal_onto hx N hN ((le_max_left _ _).trans (le_max_right _ _))
    · exact universal_onto hy (G ⧸ N) hQ ((le_max_right _ _).trans (le_max_right _ _))

end
end K348
