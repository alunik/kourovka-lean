import Mathlib.Data.List.Chain

namespace Caprace

/-- Candidate parses, before consulting any permutations. -/
inductive ExcTree
  | bstep (orientation : Bool)
  | node (s : Bool) (interior : List ExcTree)
  deriving Inhabited

namespace ExcTree

mutual

/-- The literal signed word. Letters false and true denote a and b. -/
def word : ExcTree → List (Bool × Bool)
  | .bstep r => [(true,r)]
  | .node s ts => (false,s) :: (words ts ++ [(false,!s)])

def words : List ExcTree → List (Bool × Bool)
  | [] => []
  | t::ts => t.word ++ words ts

end

@[simp] theorem word_bstep (r : Bool) : (bstep r).word = [(true,r)] := rfl

@[simp] theorem word_node (s : Bool) (ts : List ExcTree) :
    (node s ts).word = (false,s) :: (words ts ++ [(false,!s)]) := rfl

@[simp] theorem words_nil : words [] = [] := rfl

@[simp] theorem words_cons (t : ExcTree) (ts : List ExcTree) :
    words (t::ts) = t.word ++ words ts := rfl

@[simp] theorem words_append (ts us : List ExcTree) :
    words (ts ++ us) = words ts ++ words us := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

end ExcTree
end Caprace
