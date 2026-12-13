import K1715.Base

namespace K1715

variable {n : ℕ}

private theorem denoteCons (t : ℤ × List (Fin n)) (p : Raw n) :
    denote (t :: p) =
      MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod + denote p := by
  simp [denote]

private theorem denoteAppend (p q : Raw n) :
    denote (p ++ q) = denote p + denote q := by
  simp [denote]

private def termTimes (t : ℤ × List (Fin n)) (q : Raw n) : Raw n :=
  q.map fun u => (t.1 * u.1, t.2 ++ u.2)

private theorem denoteTermTimes (t : ℤ × List (Fin n)) (q : Raw n) :
    denote (termTimes t q) =
      (MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod) * denote q := by
  induction q with
  | nil => simp [termTimes, denote]
  | cons u q ih =>
    change denote ((t.1 * u.1, t.2 ++ u.2) :: termTimes t q) = _
    rw [denoteCons, denoteCons u q, ih, mul_add]
    simp only [map_mul, List.map_append, List.prod_append]
    ring

private def timesRaw (p q : Raw n) : Raw n :=
  p.flatMap fun t => termTimes t q

private theorem denoteTimesRaw (p q : Raw n) :
    denote (timesRaw p q) = denote p * denote q := by
  induction p with
  | nil => simp [timesRaw, denote]
  | cons t p ih =>
    change denote (termTimes t q ++ timesRaw p q) = _
    rw [denoteAppend, denoteTermTimes, ih, denoteCons, add_mul]

private def subTerm (a : Vec n) (c : ℤ) (v : List (Fin n)) : Raw n :=
  v.foldr (fun i p => timesRaw (a i) p) [(c, [])]

private theorem denoteSubTerm (a : Vec n) (c : ℤ) (v : List (Fin n)) :
    denote (subTerm a c v) =
      subst a (MvPolynomial.C c * (v.map MvPolynomial.X).prod) := by
  induction v with
  | nil => simp [subTerm, denote, subst]
  | cons i v ih =>
    change denote (timesRaw (a i) (subTerm a c v)) = _
    rw [denoteTimesRaw, ih, List.map_cons, List.prod_cons,
      mul_left_comm (MvPolynomial.C c) (MvPolynomial.X i), map_mul]
    simp [subst]

/-- Simultaneous substitution by distributive expansion of the raw monomials. -/
def rawSub (a : Vec n) (p : Raw n) : Raw n :=
  p.flatMap fun t => subTerm a t.1 t.2

theorem denote_rawSub (a : Vec n) (p : Raw n) :
    denote (rawSub a p) = subst a (denote p) := by
  induction p with
  | nil => simp [rawSub, denote]
  | cons t p ih =>
    change denote (subTerm a t.1 t.2 ++ rawSub a p) = _
    rw [denoteAppend, denoteSubTerm, ih, denoteCons, map_add]

theorem denote_surj (n : ℕ) : Function.Surjective (@denote n) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨[(c, [])], by simp [denote]⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x ++ y, denoteAppend x y⟩
  | mul_X p i hp =>
    obtain ⟨x, rfl⟩ := hp
    exact ⟨timesRaw x [(1, [i])], by rw [denoteTimesRaw]; simp [denote]⟩

private def listVec (l : List (Raw n)) : Vec n :=
  fun i => l[i.val]?.getD []

private theorem listVec_ofFn (a : Vec n) : listVec (List.ofFn a) = a := by
  funext i
  simp [listVec, i.isLt]

/-- Decode a pair of substitution tables, using zero for missing entries. -/
def pairs (n : ℕ) (s : ℕ) : Vec n × Vec n :=
  let p := (Encodable.decode s : Option (List (Raw n) × List (Raw n))).getD ([], [])
  (listVec p.1, listVec p.2)

theorem pairs_surj (n : ℕ) : Function.Surjective (pairs n) := by
  rintro ⟨a, b⟩
  refine ⟨Encodable.encode (List.ofFn a, List.ofFn b), ?_⟩
  rw [pairs, Encodable.encodek]
  exact Prod.ext (listVec_ofFn a) (listVec_ofFn b)

end K1715
