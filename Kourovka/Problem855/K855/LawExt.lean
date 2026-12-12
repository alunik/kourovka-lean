import K855.LawPattern
import K855.LawCollisions
import K855.Product

noncomputable section
namespace K855
universe u v
open scoped Classical
open FreeGroup

namespace Word

/-- Substitution on pairwise disjoint alphabets. -/
def composed (w v : FreeGroup ℕ) : FreeGroup ℕ :=
  lift (fun i => FreeGroup.map (Nat.pair i) v) w

theorem eval_composed (w v : FreeGroup ℕ) {G : Type u} [Group G] (f : ℕ → G) :
    lift f (composed w v) = lift (fun i => lift (fun j => f (Nat.pair i j)) v) w := by
  unfold composed
  rw [lift_comp]
  simp only [map_eq_lift, lift_comp, Function.comp_apply, lift_apply_of]

theorem composed_law {A B : Cls.{u}} {w v : FreeGroup ℕ} (h : Law A w) (k : Law B v) :
    Law (Ext A B) (composed w v) := by
  rintro G _ ⟨Y,_,f,hK,hY⟩ g
  let u : ℕ → f.ker := fun i => ⟨lift (fun j => g (Nat.pair i j)) v, by
    rw [MonoidHom.mem_ker, lift_comp]
    exact k _ hY _⟩
  rw [eval_composed]
  have he : f.ker.subtype (lift u w) = 1 := by rw [h _ hK, _root_.map_one]
  rw [lift_comp] at he
  exact he

theorem composed_ne {P : Type u} [Group P] {g : ℕ → P} {w v : FreeGroup ℕ}
    (hw : w ≠ 1) (hv : v ≠ 1) (h : lift g v = 1)
    (hn : ((tagged g 1 v.toWord).map Prod.fst).Nodup) : composed w v ≠ 1 := by
  obtain ⟨z,hz⟩ := test_surjects hv h hn (FreeGroup ℕ)
  choose f hf using (fun i : ℕ => hz (of i))
  let k : ℕ → FreeGroup ℕ ≀ᵣ P := fun n => f n.unpair.1 n.unpair.2
  intro e
  have he : lift (fun i => lift (f i) v) w = 1 := by
    have h' : lift k (composed w v) = 1 := by rw [e, _root_.map_one]
    rw [eval_composed] at h'
    simpa only [k, Nat.unpair_pair] using h'
  let π := (RegularWreathProduct.rightHom : FreeGroup ℕ ≀ᵣ P →* P)
  let u : ℕ → π.ker := fun i => ⟨lift (f i) v,(hf i).1⟩
  have hu : lift u w = 1 := by
    apply Subtype.ext
    change π.ker.subtype (lift u w) = 1
    rw [lift_comp]
    exact he
  let p : π.ker →* FreeGroup ℕ :=
    { toFun := fun a => a.1.left z
      map_one' := rfl
      map_mul' := by
        intro a b
        have ha : a.1.right = 1 := a.property
        simp [ha] }
  have hp : p (lift u w) = 1 := by rw [hu, _root_.map_one]
  rw [lift_comp, show (fun i => p (u i)) = of from funext (fun i => (hf i).2),
    lift_of_apply] at hp
  exact hw hp

end Word
open Word

theorem small_ext {A B : Cls.{u}} (hA : Small A) (hB : Small B) : Small (Ext A B) := by
  obtain ⟨w,hw,h⟩ := hA
  obtain ⟨v,hv,k,e⟩ := grade_spec hB
  obtain ⟨P,_,g,hg,_⟩ := exact_exists B
  exact ⟨composed w v, composed_ne hw hv ((hg v).mpr k) (tagged_nodup hg e 1),
    composed_law h k⟩

theorem pattern_of_small {D : QVar.{u}} (h : Small D) : Pattern D := by
  obtain ⟨w,hw,h,e⟩ := grade_spec h
  obtain ⟨P,_,g,hg,hP⟩ := exact_qvar D
  exact pattern_aux hP hw h (tagged_nodup hg e 1)

theorem grade_right {A B : QVar.{u}}
    (ha : ∃ (X : Type u) (_ : Group X), A X ∧ Nontrivial X)
    (hA : Small A) (hB : Small B) : grade B < grade (Ext A B) := by
  obtain ⟨w,hw,h,e⟩ := grade_spec (small_ext hA hB)
  have k : Law B w := fun G _ hG => h G (ext_right A hG)
  by_contra! le
  have eB := le_antisymm (e.trans_le le) (grade_le hw k)
  obtain ⟨P,_,g,hg,hP⟩ := exact_qvar B
  obtain ⟨X,_,hX,_⟩ := ha
  obtain ⟨x,hx⟩ := exists_ne (1 : X)
  obtain ⟨z,hz⟩ := test_surjects hw (k P hP g) (tagged_nodup hg eB 1) X
  obtain ⟨f,_,hf⟩ := hz x
  rw [h _ (ext_wreath hX hP)] at hf
  exact hx hf.symm

end K855
