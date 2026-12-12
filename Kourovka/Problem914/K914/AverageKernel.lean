import K914.AverageGroup
import K914.AverageCover

/-! The first use of finite matched pairs. Their commutators centralize
the normal joint kernel of the three complementary blocks. -/

set_option autoImplicit false

namespace K914.Average
open scoped commutatorElement
open PairOps
universe u
variable {G : Type u} [Group G] {ι : Type} {π : Set ℕ} {F : ι → Subgroup G}
variable {i j k : ι} {p : ℕ}
variable {R : Type*} [NonUnitalCommRing R]

/-- Precisely the triple kernel properties used by the finite action. -/
structure Triple (p : ℕ) (A B C : Subgroup G) : Prop where
  localQ : LocalPi {p}ᶜ (jointProd {p}ᶜ A B C)
  normalized : A ⊔ B ≤ Subgroup.normalizer (jointProd {p}ᶜ A B C)
  factors : ∀ w ∈ jointProd {p}ᶜ A B C, ∃ c ∈ jointKer {p}ᶜ C A B,
    ∃ a ∈ jointKer {p}ᶜ A B C, ∃ b ∈ jointKer {p}ᶜ B A C, w = c*(a*b)

variable (h : Reduced π F)
variable (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))

include h laws in
private theorem split_local (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (T : Triple p (F i) (F j) (F k))
    {x y u : G} (hx : PairKer {p} (F i) (F j) x) (hy : PairKer {p} (F j) (F i) y)
    (hu : u ∈ jointProd {p}ᶜ (F i) (F j) (F k)) (hc : Commute (x*y) u) :
    Commute x u ∧ Commute y u := by
  obtain ⟨c,hc',a,ha,b,hb,rfl⟩ := T.factors u hu
  have ha' := ((h.mem_jointKer laws _ hij hik).mp ha).1
  have hb' := ((h.mem_jointKer laws _ hij.symm hjk).mp hb).1
  have hx' : Commute x (a*b) := (h.ab i _ hx.1 _ ha'.1).mul_right
    ((laws i j hij).opposite hx hb' disjoint_compl_right)
  have hy' : Commute y (a*b) := ((laws j i hij.symm).opposite hy ha'
    disjoint_compl_right).mul_right (h.ab j _ hy.1 _ hb'.1)
  have hc'' := ((h.mem_jointKer laws _ hik.symm hjk.symm).mp hc').1.1
  obtain ⟨s,t⟩ := centralizer_split h hij hik hx.1 hy.1 hc''
    (stabilizer_cancel (hx'.mul_left hy') hc)
  exact ⟨s.mul_right hx', t.mul_right hy'⟩

variable (hP : LocalPi {p} (⨆ i, parts (F i) {p} (h.ab i)))
variable (C : PairChart (F i) (F j) R)

include h hP in
theorem local_p {X : Subgroup G} (hx : X ≤ F i) (hpx : ∀ x ∈ X, PiElem {p} x) :
    LocalPi {p} X := by
  apply hP.mono
  intro x hx'
  exact (le_iSup (fun i => parts (F i) {p} (h.ab i)) i) ⟨hx hx', hpx x hx'⟩

variable [Fact p.Prime]

include h laws hP in
private theorem product_commutes (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (T : Triple p (F i) (F j) (F k)) {c : G}
    (hc : c ∈ jointKer {p}ᶜ (F k) (F i) (F j))
    (x : R) (hx : x ∈ pRing R p) (y : R) (hy : y ∈ pRing R p) :
    Commute (C.emb (Multiplicative.ofAdd (x*y))) c := by
  obtain ⟨X,Y,hl,hr,fx,fy,hs,hx',hy',ux,vy⟩ := cover h C le_rfl hx hy
  have hXY : LocalPi {p} (X ⊔ Y) := by
    apply hP.mono
    apply sup_le
    · exact fun x hx => (le_iSup (fun i => parts (F i) {p} (h.ab i)) i)
        ⟨hl hx, (ux x hx).1.2.1⟩
    · exact fun y hy => (le_iSup (fun i => parts (F i) {p} (h.ab i)) j)
        ⟨hr hy, (vy y hy).1.2.1⟩
  have hU : c ∈ jointProd {p}ᶜ (F i) (F j) (F k) :=
    (le_sup_left : jointKer {p}ᶜ (F k) (F i) (F j) ≤ jointProd {p}ᶜ (F i) (F j) (F k)) hc
  have he := local_coprime
    (fun x hx y hy => h.ab i x (hl hx) y (hl hy))
    (fun x hx y hy => h.ab j x (hr hx) y (hr hy))
    hs hXY T.localQ ((sup_le_sup hl hr).trans T.normalized)
    (fun x hx y hy _ hu => split_local h laws hij hik hjk T (ux _ hx).1 (vy _ hy).1 hu)
    hx' hy' hU
  rw [← C.emb_mul] at he
  change Commute (C.emb ((Multiplicative.ofAdd (x*y))⁻¹)) c at he
  rw [map_inv] at he
  simpa only [inv_inv] using he.inv_left

include h laws hP in
theorem square_commutes (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (T : Triple p (F i) (F j) (F k)) {c : G}
    (hc : c ∈ jointKer {p}ᶜ (F k) (F i) (F j))
    {z : R} (hz : z ∈ square (pRing R p)) :
    Commute (C.a z : G) c := by
  have he : Commute (C.emb (Multiplicative.ofAdd z)) c := by
    refine square_induction (P := fun t => Commute (C.emb (Multiplicative.ofAdd t)) c)
      (product_commutes h laws hP C hij hik hjk T hc) ?_ ?_ ?_ hz
    · change Commute (C.emb 1) c
      rw [map_one]
      exact Commute.one_left _
    · intro x y hx hy
      change Commute (C.emb (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) c
      rw [map_mul]
      exact hx.mul_left hy
    · intro x hx
      change Commute (C.emb (Multiplicative.ofAdd x)⁻¹) c
      rw [map_inv]
      exact hx.inv_left
  rw [C.lift] at he
  exact (centralizer_split h hij hik (C.a z).property ((F j).inv_mem (C.b z).property)
    (((h.mem_jointKer laws _ hik.symm hjk.symm).mp hc).1.1) he).1

end K914.Average
