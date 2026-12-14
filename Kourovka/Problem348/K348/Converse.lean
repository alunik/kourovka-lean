import K348.Base

set_option autoImplicit false
universe u

namespace K348

variable {R : Cls.{u}} {C : Set Vertex.{u}}

/-- An epimorphism admits an injective set-theoretic section. -/
private theorem fits_step {A B G : Type u} [Group A] [Group B]
    (h : Onto A B) (e : Nonempty (G ↪ B)) : Nonempty (G ↪ A) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨i⟩ := e
  exact ⟨i.trans ⟨_, Function.injective_surjInv hf⟩⟩

private theorem fits_above {w v : Vertex.{u}} {G : Type u}
    (h : Above w v) (hg : Fits v G) : Fits w G :=
  hg.imp (fits_step h.1) (fits_step h.2)

/-- A deduction persists when the vertex and the source table are enlarged. -/
private theorem mark_above {w v : Vertex.{u}} {S T : Table.{u}}
    (h : Above w v) (hp : Onto T S) {G : Type u} [Group G] {x : G}
    (hx : Mark R v S x) : Mark R w T x := by
  induction hx with
  | seed x =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨y, rfl⟩ := hf x
    exact .image f hf (.seed y)
  | one hr hg => exact .one hr (fits_above h hg)
  | div _ _ ih ik => exact .div ih ik
  | image f hf _ ih => exact .image f hf ih
  | up hn hr hg _ ih => exact .up hn hr (fits_above h hg) ih
  | down hn _ ih => exact .down hn ih

private theorem full_above {w v : Vertex.{u}} {S T : Table.{u}}
    (h : Above w v) (hp : Onto T S) {G : Type u} [Group G]
    (hx : Full R v S G) : Full R w T G :=
  ⟨hx.1, fun x => mark_above h hp (hx.2 x)⟩

/-- The class fully marked from one coordinate somewhere on the chain. -/
private def recovered (R : Cls.{u}) (C : Set Vertex.{u}) (p : Vertex.{u} → Table.{u}) :
    Cls.{u} := fun G _ => ∃ v ∈ C, Full R v (p v) G

private theorem recovered_radical (hr : Radical R) (hb : Bounded C)
    (p : Vertex.{u} → Table.{u}) (hp : ∀ {w v}, Above w v → Onto (p w) (p v)) :
    Radical (recovered R C p) := by
  constructor
  · intro G H _ _ f hf hG
    obtain ⟨v, hv, hR, hm⟩ := hG
    refine ⟨v, hv, hr.image f hf hR, ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact .image f hf (hm y)
  · intro G _ N hn hG
    obtain ⟨v, hv, hR, hm⟩ := hG
    exact ⟨v, hv, hr.normal N hn hR, fun x => .down hn (hm x)⟩
  · intro G _ hG
    -- The upper transfer rule applies inside R, so first establish membership of G.
    have hR : R G := by
      apply hr.join
      intro M hM
      apply hG M
      intro N hn hN
      obtain ⟨v, _, hfull⟩ := hN
      exact hM N hn hfull.1
    let I := {N : Subgroup G // N.Normal ∧ recovered R C p N}
    have witness (i : I) : ∃ v ∈ C, Full R v (p v) i.val := i.property.2
    choose s hs hfull using witness
    obtain ⟨w, hw, hf, ha⟩ := hb I s hs G
    let M : Subgroup G := Subgroup.ofDiv {x : G | Mark R w (p w) x}
      ⟨1, Mark.one hR hf⟩ (by
        intro x hx y hy
        change Mark R w (p w) (x * y⁻¹)
        rw [← div_eq_mul_inv]
        exact .div hx hy)
    have htop : M = ⊤ := by
      apply hG
      intro N hn hN x hx
      let i : I := ⟨N, hn, hN⟩
      have ht : Full R w (p w) N := full_above (ha i) (hp (ha i)) (hfull i)
      exact Mark.up hn hR hf (ht.2 ⟨x, hx⟩)
    refine ⟨w, hw, hR, ?_⟩
    intro x
    change x ∈ M
    rw [htop]
    exact Subgroup.mem_top x

private theorem full_from_onto (hr : Radical R) (v : Vertex.{u}) (S : Table.{u})
    (hs : R S) {G : Type u} [Group G] (h : Onto S G) : Full R v S G := by
  obtain ⟨f, hf⟩ := h
  refine ⟨hr.image f hf hs, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := hf x
  exact .image f hf (.seed y)

private theorem common_vertex (hb : Bounded C) {v t : Vertex.{u}}
    (hv : v ∈ C) (ht : t ∈ C) (D : Type u) :
    ∃ w ∈ C, Fits w D ∧ Above w v ∧ Above w t := by
  let s : ULift.{u} Bool → Vertex.{u} := fun i => if i.down then v else t
  have hs (i) : s i ∈ C := by
    unfold s
    split
    · exact hv
    · exact ht
  obtain ⟨w, hw, hf, ha⟩ := hb _ s hs D
  exact ⟨w, hw, hf, ha ⟨true⟩, ha ⟨false⟩⟩

theorem decompose_of_cover {R : Cls.{u}} (hr : Radical R) {C : Set Vertex.{u}}
    (hc : Cover R C) (hb : Bounded C) :
    ∃ X Y : Cls.{u}, Radical X ∧ Radical Y ∧ Nonunit X ∧ Nonunit Y ∧ ProdCls X Y = R := by
  obtain ⟨v, hv, _⟩ := hb PEmpty (fun i => i.elim) (fun i => i.elim) PUnit
  obtain ⟨hna, hnb, hra, hrb, _⟩ := hc.safe v hv
  refine ⟨recovered R C Vertex.A, recovered R C Vertex.B,
    recovered_radical hr hb Vertex.A (fun h => h.1),
    recovered_radical hr hb Vertex.B (fun h => h.2),
    ⟨v.A, inferInstance, hna, v, hv, hra, fun x => Mark.seed x⟩,
    ⟨v.B, inferInstance, hnb, v, hv, hrb, fun x => Mark.seed x⟩, ?_⟩
  funext G inst
  apply propext
  constructor
  · rintro ⟨N, hn, ⟨a, ha, hA⟩, ⟨b, hb', hB⟩⟩
    obtain ⟨w, hw, hf, hwa, hwb⟩ := common_vertex hb ha hb' G
    exact (hc.safe w hw).2.2.2.2 G hf N hn
      (full_above hwa hwa.1 hA) (full_above hwb hwb.2 hB)
  · intro hG
    obtain ⟨w, hw, N, hn, hA, hB⟩ := hc.labels G hG
    obtain ⟨_, _, hwA, hwB, _⟩ := hc.safe w hw
    exact ⟨N, hn, ⟨w, hw, full_from_onto hr w w.A hwA hA⟩,
      ⟨w, hw, full_from_onto hr w w.B hwB hB⟩⟩

end K348
