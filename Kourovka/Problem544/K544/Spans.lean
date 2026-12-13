import K544.Family

namespace K544

def spanAt (i : ℕ) : Subgroup Word :=
  Subgroup.closure {d | ∃ a w : Word, Hit i w ∧ cmt (a^16) w = d}

def avg (v x : Word) : Word := x * (v*x*v⁻¹)

def sweep (l : List Word) (x : Word) : Word :=
  l.foldl (fun a v => avg v a) x

def InBase (x : Word) : Prop :=
  ∀ (H : Type) [Group H], Allowed H → ∀ f : Word →* (wreath H).G, (wreath H).p (f x) = 1

end K544
