import K62.Principal
import K62.Extension
import K62.Iso
import K62.Universal

/-! All groups in 6.2, construction from the data, recognition and isomorphism. -/
set_option autoImplicit false
namespace K62

theorem recognition.{u} {G Q A : Type u} [Group G] [Group Q] [CommGroup A]
    {N : Q → Set Q} {f : Q → Q → A} (hf : Fits N f) (m : Model G f) :
    Sublattice G ↔ Test N := by
  obtain ⟨π,r⟩ := graphMap_of_model hf m
  exact ⟨r.separate hf.2.1, r.join_of_test⟩

/-- Antonov and Sesekin, Kourovka 6.2. There are no rank, order or chain conditions. -/
theorem kourovka_6_2.{u} :
    (∀ (G : Type u) [Group G], Sublattice G ↔ Classified G) ∧
    (∀ (Q A : Type u) [Group Q] [CommGroup A] (N : Q → Set Q) (f : Q → Q → A),
      Fits N f → Test N → ∃ (G : Type u) (_ : Group G), Model G f ∧ Sublattice G) ∧
    (∀ (G Q A : Type u) [Group G] [Group Q] [CommGroup A] (N : Q → Set Q) (f : Q → Q → A),
      Fits N f → Model G f → (Sublattice G ↔ Test N) ∧ (Finite Q → (Sublattice G ↔ Vertex N))) ∧
    (∀ (G T Q A R B : Type u) [Group G] [Group T] [Group Q] [CommGroup A] [Group R] [CommGroup B]
      (N : Q → Set Q) (M : R → Set R) (f : Q → Q → A) (k : R → R → B),
      Fits N f → Fits M k → Model G f → Model T k → (Nonempty (G ≃* T) ↔ Equivalent f k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    constructor
    · intro h
      obtain ⟨Q,A,i,j,N,f,hf,m⟩ := extract G
      exact ⟨Q,A,i,j,N,f,hf,(recognition hf m).mp h,m⟩
    · rintro ⟨Q,A,i,j,N,f,hf,ht,m⟩
      exact (recognition hf m).mpr ht
  · intro Q A _ _ N f hf ht
    obtain ⟨G,i,m⟩ := build f hf.1
    exact ⟨G,i,m,(recognition hf m).mpr ht⟩
  · intro G Q A _ _ _ N f hf m
    refine ⟨recognition hf m, ?_⟩
    intro hfin
    exact (recognition hf m).trans (test_finite_iff hf)
  · intro G T Q A R B _ _ _ _ _ _ N M f k hf hk mg mt
    exact iso_iff hf hk mg mt

end K62
