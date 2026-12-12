import Caprace.TreeStats

set_option autoImplicit false
namespace Caprace.ExcTree
abbrev Decor := Bool × List ExcTree × List ExcTree

def wrap (t : ExcTree) (p : Decor) := node p.1 (p.2.1 ++ t :: p.2.2)
def chain (t : ExcTree) (xs : List Decor) := xs.foldl wrap t

def Low (k : ℕ) (p : Decor) := maxHeight p.2.1 < k ∧ maxHeight p.2.2 < k

theorem height_wrap {t : ExcTree} {p : Decor} (hl : Low t.height p) :
    (wrap t p).height = t.height + 1 := by
  simp only [wrap, height_node, maxHeight_append, maxHeight_cons,
    max_eq_left hl.2.le, max_eq_right hl.1.le]

@[simp] theorem chain_nil (t : ExcTree) : chain t [] = t := rfl
@[simp] theorem chain_cons (t : ExcTree) (p : Decor) (xs : List Decor) :
    chain t (p::xs) = chain (wrap t p) xs := rfl

@[simp] theorem chain_concat (t : ExcTree) (xs : List Decor) (p : Decor) :
    chain t (xs ++ [p]) = wrap (chain t xs) p := by
  simp [chain, List.foldl_append]
end Caprace.ExcTree
