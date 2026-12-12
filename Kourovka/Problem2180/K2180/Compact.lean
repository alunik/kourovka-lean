import K2180.Windows

/-! A version of transport that records where the static words act.
The extra information lets us prove uniformity for the prescribed parameters. -/
namespace K2180.Transport
open Set
open K2179.Localized (Site Separated Placed Supported region chart)
open K2179.DyadicPL (supported_chart)
noncomputable section
variable {G : Type*} [Group G] {a : G →* Line} {D E A B : Box} {T : Set Site} {l r : ℝ}
def Stays (a : G →* Line) (T : Set Site) (l r : ℝ) (u : G) :=
  ∃ f, Placed T (Ioo l r) f (a u)

theorem Stays.inv {u : G} (h : Stays a T l r u) : Stays a T l r u⁻¹ := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.symm,by rw [map_inv]; exact hf.inv⟩

theorem Window.scopedShift (w : Window a T l r) (hA : A.In l r) (hB : B.In l r) :
    ∃ (s c : G) (Z : Box) (F : Set ℝ), Z.In A.lo A.hi ∧ IsClosed F ∧
      F ⊆ region T A.inner ∧ Supported F (a s) ∧ Stays a T l r s ∧ Stays a T l r c ∧
      ∀ {b : G →* Line} {π : ℝ → ℝ}, Lift π a b →
        Wanders (b s) (target π T Z) ∧ MapsTo (b c) (target π T B) (target π T Z) := by
  obtain ⟨U,_,hu,_,_⟩ := A.split
  obtain ⟨Z,V,hz,hv,hgap⟩ := U.split
  have hu' := hu.trans hA
  have hz' := hz.trans hu'
  obtain ⟨f,hf,hs,h⟩ := supported_chart Z.left Z.right V.left V.right Z.proper V.proper
    hz.1 hz.2 hv.1 hv.2
  obtain ⟨s,pl⟩ := w.place f hf (supported_mono hs hu'.sub')
  obtain ⟨c,g,pg,hg⟩ := w.chart hB hz'
  have hmove : Wanders (a s) (region T Z.closed) := by
    apply wanders_placed pl w.sep hz'.sub
    intro x hx y hy
    have hlow : V.lo ≤ f y := (h.maps hy).1
    exact (hx.2.trans_lt hgap).trans_le hlow
  refine ⟨s,c,Z,closure (region T U.inner),hz.trans hu,isClosed_closure,
    closure_inside T hu, supported_mono (pl.shrink hu'.sub' hs).outside subset_closure,⟨f,pl⟩,⟨g,pg⟩,?_⟩
  intro b π hl
  exact ⟨hl.wanders hmove,hl.target_map hB pg hg⟩

theorem Window.scopedPrepare (w : Window a T l r) (hD : D.In l r) (hE : E.In l r)
    (hB : B.In l r) (n : ℕ) :
    ∃ (v : G) (s c : Fin n → G) (I Z : Fin n → Box),
      Stays a T l r v ∧ (∀ i, Stays a T l r (s i)) ∧ (∀ i, Stays a T l r (c i)) ∧
      (∀ i, (I i).In l r) ∧ (∀ i, (Z i).In l r) ∧
      ∀ {b : G →* Line} {π : ℝ → ℝ}, Lift π a b →
      ∀ H : Fin n → Line, (∀ i, Supported (target π T B) (H i)) →
        ∃ U : Line, Carries π T D E U ∧ (∀ W : Line, EqOn W U (band π T D) →
          ∀ i, fetch W (b v) (b (s i)) (b (c i)) = H i) ∧
          (∀ i, ∃ F : Set ℝ, IsClosed F ∧ Supported F (b (s i)) ∧
            MapsTo (b v).symm F (band π T D)) ∧
          ∀ ρ, LocalData ρ (fun i => band π T (I i)) (fun i => target π T (Z i))
            (b v) (fun i => b (s i)) (fun i => b (c i)) H → Compatible ρ U := by
  obtain ⟨v,f,hv,hf⟩ := w.chart hD hE
  obtain ⟨A,hA,hd⟩ := E.slots n
  choose s c Z F hZ hclosed hsmall hs ss cs hu using fun i => w.scopedShift ((hA i).trans hE) hB
  refine ⟨v,s,c,A,Z,⟨f,hv⟩,ss,cs,fun i => (hA i).trans hE,
    fun i => (hZ i).trans ((hA i).trans hE),?_⟩
  intro b π hl H hh
  have hR := hl.carries hD hE hv hf
  have ds : Pairwise (fun i j => Disjoint (band π T (A i)) (band π T (A j))) := by
    intro i j ne
    have hsub (k : Fin n) : (A k).inner ⊆ (A k).closed := Ioo_subset_Icc_self
    have h := region_disjoint w.sep ((hA i).trans hE).sub' ((hA j).trans hE).sub'
      ((hd ne).mono (hsub i) (hsub j))
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp h hx hy
  have small (i : Fin n) : band π T (A i) ⊆ band π T E :=
    preimage_mono (region_mono T (hA i).sub')
  have small' (i : Fin n) : target π T (Z i) ⊆ band π T (A i) :=
    preimage_mono (region_mono T (hZ i).sub)
  have supp (i : Fin n) : Supported (band π T (A i)) (b (s i)) :=
    supported_mono (hl.support (hclosed i) (hs i)) (preimage_mono (hsmall i))
  obtain ⟨P,hP,he,hlocal⟩ := local_simultaneous hR.back ds small small' supp
    (fun i => (hu i hl).1) (fun i => (hu i hl).2) hh
  refine ⟨P * b v,hR.post hl.mono hl.onto w.sep hE hP,he,?_,hlocal⟩
  intro i
  refine ⟨π ⁻¹' F i,(hclosed i).preimage (hl.mono.continuous_of_surjective hl.onto),
    hl.support (hclosed i) (hs i),?_⟩
  exact fun x hx => hR.back (small i (show x ∈ band π T (A i) from hsmall i hx))

#print axioms Window.scopedPrepare
end
end K2180.Transport
