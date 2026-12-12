import K1537.Core
import K1537.Soluble
import K1537.Hyper
import K1537.Acc

namespace K1537

/-- F. O. Wagner's question, Kourovka Notebook 15.37, both conclusions. -/
theorem notebook_15_37 {G : Type*} [Group G] (mc : MC G) {X : Set G} (hx : Invar X) (he : Engel X) :
    LN (Subgroup.closure X) ∧ Hyper (Subgroup.closure X) :=
  reduction (@soluble_nil) (@nil_acc) mc hx he (ln_hyper mc)

end K1537
