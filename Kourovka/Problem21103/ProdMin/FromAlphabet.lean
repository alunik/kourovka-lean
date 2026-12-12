import ProdMin.Statement
import ProdMin.Connect
import ProdMin.Words
import ProdMin.Algebra
import ProdMin.Factor
import ProdMin.Product

namespace ProdMin

theorem from_tower (D : Tower) : Counterexample :=
  ⟨D.G, fun _ => inferInstance, fun _ => inferInstance,
    fun n => ⟨inferInstance, inferInstance, inferInstance, raikov_of_locallyCompact (D.G n),
      D.minimal n⟩, D.product_not_minimal⟩

theorem from_alphabet (A : Alphabet) : Counterexample :=
  from_tower ((groups A (reduction A)).tower (mixed A))

end ProdMin
