import K1252.Finish

/-! S. McCleary, Kourovka Notebook 12.52. The answer is affirmative for every
finite rank, including zero and one. Freeness and endomorphisms are in the
full variety of lattice-ordered groups. -/
set_option autoImplicit false
namespace K1252

theorem hopfian {ι G : Type} [Finite ι] [Group G] [Lattice G]
    [MulLeftMono G] [MulRightMono G] {x : ι → G} (hx : FreeOn x) : Hopfian G :=
  hopfian_of_directFinite hx (direct_finite ι)

end K1252

#print K1252.hopfian
#print axioms K1252.hopfian
