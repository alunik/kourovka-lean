import K814.Region
import K814.Over

namespace K814
open Classical

def Local (H : Subgroup P) : Prop :=
  ∀ x y z : H, ∃ A : Subgroup P, A ≤ H ∧ Countable ↥A ∧ Closed A ∧
    x.val ∈ A ∧ y.val ∈ A ∧ z.val ∈ A

theorem local_self (H : Subgroup P) (c : Closed H) (d : Countable ↥H) : Local H :=
  fun x y z => ⟨H, le_rfl, d, c, x.property, y.property, z.property⟩

theorem local_union (C : Set (Subgroup P)) (hn : C.Nonempty) (hd : DirectedOn (· ≤ ·) C)
    (hc : ∀ H ∈ C, Local H) : Local (sSup C) := by
  intro x y z
  obtain ⟨H,hH,h⟩ := finite_stage C hn hd {x,y,z} (by simp)
  obtain ⟨A,l,d,c,hx,hy,hz⟩ := hc H hH ⟨x,h x (by simp)⟩ ⟨y,h y (by simp)⟩ ⟨z,h z (by simp)⟩
  exact ⟨A,l.trans (le_sSup hH),d,c,hx,hy,hz⟩

def CountLaws := ∀ (G : Type) [Group G] [Countable G], Closed G → Laws G
def CountOmit := ∀ (G : Type) [Group G] [Countable G], Closed G → Omit G

theorem local_laws (h : CountLaws) {H : Subgroup P} (ch : Closed H) (lh : Local H) : Laws H := by
  have triple (x y z : H) :
      (R x y → R y z → R x z) ∧ (R x y ∨ R y x) ∧
      (R x z → R y z → R (x*y) z) ∧ R x⁻¹ x ∧ R 1 x ∧ R x x := by
    obtain ⟨A,l,d,c,hx,hy,hz⟩ := lh x y z
    let := d
    have L := h A c
    let i := Subgroup.inclusion l
    have hh := R_reflect c ch.1 i (Subgroup.inclusion_injective l)
    suffices ∀ a b t : A,
        (R (i a) (i b) → R (i b) (i t) → R (i a) (i t)) ∧
        (R (i a) (i b) ∨ R (i b) (i a)) ∧
        (R (i a) (i t) → R (i b) (i t) → R (i a * i b) (i t)) ∧
        R (i a)⁻¹ (i a) ∧ R 1 (i a) ∧ R (i a) (i a) from
      this ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
    intro a b t
    rw [← map_mul, ← map_inv, ← map_one i]
    simp only [hh]
    exact ⟨fun u v => L.trans u v, L.total _ _, fun u v => L.mul u v, L.inv a,L.bot a,L.refl a⟩
  exact ⟨fun x => (triple x x x).2.2.2.2.2, fun {x y z} => (triple x y z).1,
    fun x y => (triple x y y).2.1, fun {x y z} => (triple x y z).2.2.1,
    fun x => (triple x x x).2.2.2.1, fun x => (triple x x x).2.2.2.2.1⟩

theorem fresh_ext (law : CountLaws) (om : CountOmit) {B H : Subgroup P}
    (bc : Closed B) (a b : B) (hab : R a b) (hba : ¬R b a)
    (q : Region B b H) (d : Countable ↥H) :
    ∃ K, (Region B b K ∧ Local K) ∧ Countable ↥K ∧ Adds (Level a) H K := by
  let := d
  have hr := res bc q.closed q.sub a.property b.property
  have hs := res bc q.closed q.sub b.property a.property
  rw [pick_coe, pick_coe] at hr hs
  obtain ⟨f,z,inj,haz,hn,hbz⟩ := om H q.closed _ _ (hr.mpr hab) (mt hs.mp hba)
  obtain ⟨K,l,d',hf,hc,i,hi,⟨w,hw,hw'⟩,cov⟩ :=
    extend_free q.free q.closed _ _ f inj z haz hn hbz
  have he : i = Subgroup.inclusion l := by
    apply MonoidHom.ext; intro x; apply Subtype.ext
    exact hi x
  subst i
  let := d'
  have L := law K hc
  refine ⟨K,⟨⟨q.sub.trans l,hf,hc,?_⟩,local_self K hc d'⟩,d',l,w,w.property,?_⟩
  · intro x hx
    by_cases hz : R (pick K b.val) (pick K x)
    · rw [inc_pick l (q.sub b.property)] at cov
      obtain ⟨y,hy,hy'⟩ := cov _ hz
      obtain ⟨v,hv,ht⟩ := q.above y y.property
      have hl := (level_res q.closed hc l (q.sub b.property) y.property (q.sub hv)).mpr ht
      have hye : pick K y.val = Subgroup.inclusion l y := Subtype.ext (pick_val (l y.property))
      rw [Level,hye] at hl
      have h := hl (L.trans hz hy)
      exact ⟨v,hv,fun _ => ⟨L.trans hy h.1,L.trans h.2 hy'⟩⟩
    exact ⟨b,b.property,fun hb => (hz hb).elim⟩
  · intro y hy h
    rw [inc_pick l (q.sub a.property)] at hw
    rw [Level,pick_coe,← inc_pick l hy] at h
    exact hw' (pick H y) ⟨(h hw).2,(h hw).1⟩

def Seed : Prop := ∃ (G : Type) (_ : Group G) (_ : Countable G),
  Closed G ∧ ∃ a b : G, a ≠ 1 ∧ R a b ∧ ¬ R b a

def Counterexample : Prop := ∃ (G : Type) (_ : Group G),
    ExistentiallyClosed G ∧ ∃ N : Subgroup G, N ≠ ⊥ ∧ N ≠ ⊤ ∧ N.Characteristic

/-- Passage from the countable omission theorem to Kegel's counterexample.
The maximal chain argument avoids choosing a presentation for each limit. -/
theorem assemble (law : CountLaws) (om : CountOmit) (start : Seed) :
    Counterexample := by
  obtain ⟨G,g,c,h,x,y,hx,hxy,hyx⟩ := start
  obtain ⟨B,d,f,hB,a,b,ha,hab,hba⟩ := initial_free h x y hx hxy hyx
  have bl := law B hB
  let Q := fun H => Region B b.val H ∧ Local H
  have qB : Q B := by
    refine ⟨⟨le_rfl,f,hB,?_⟩,local_self B hB d⟩
    exact fun t ht => ⟨t,ht,fun _ => ⟨bl.refl _,bl.refl _⟩⟩
  obtain ⟨U,⟨hu,lu⟩,unc⟩ := tower Q (Level a.val) ⟨B,qB,d⟩
    (fun H q t _ _ => ⟨(local_laws law q.1.closed q.2).refl _,
      (local_laws law q.1.closed q.2).refl _⟩)
    (fun H K q q' l _ hx' _ hy' =>
      (level_res q.1.closed q'.1.closed l (q.1.sub a.property) hx' hy').mp)
    (fun C hn hd hc => ⟨region_union b.property C hn hd (fun _ u => (hc _ u).1),
      local_union C hn hd (fun _ u => (hc _ u).2)⟩)
    (fun H q dH => fresh_ext law om hB a b hab hba q.1 dH)
  have la := local_laws law hu.closed lu
  have na : pick U a.val ≠ 1 := by
    intro he
    apply ha
    apply Subtype.ext
    exact (pick_val (hu.sub a.property)).symm.trans (congrArg Subtype.val he)
  have nb : pick U b.val ≠ 1 := by
    intro he
    apply hba
    have eq := (res hB hu.closed hu.sub b.property a.property)
    rw [pick_coe,pick_coe,he] at eq
    exact eq.mp (la.bot _)
  exact ⟨U, inferInstance, hu.closed.existentiallyClosed,
    cut la _ _ na nb (fun h' => unc (cover_of_small h')) (small_of_region hu)⟩

end K814
