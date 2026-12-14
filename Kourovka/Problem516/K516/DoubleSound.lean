import K516.DoubleRead
import K516.DoubleWalk

/-! Transport of reduced words in the zero-index subgroup detects walks in the
incidence graph of the progression rules. -/

noncomputable section
namespace K516.Double

variable {P : Progressions}

/-- Coordinates of a prefix at a vertex of a walk, with initial label X. -/
def address (X : ℤ) (s : Bool) (x : ℤ) : D :=
  if s then pos X (-code x) else pos (X-code x) 0

def allowed (P : Progressions) (X : ℤ) (z : (Tag P × ℤ) × Bool) : Prop :=
  z.1.2 = delta P (pos X 0) z.1.1

theorem addr_first {X x : ℤ} {i : I P} {s t : Bool}
    (h : delta P (address X s x) (i,t) = delta P (pos X 0) (i,t)) : t = s := by
  cases s <;> cases t <;> simp [address, pos, delta, code] at h ⊢ <;> omega

theorem addr_move {X x : ℤ} {a : Tile P} (ha : a.proper)
    (h : delta P (address X a.s x * a.move) a.finish = delta P (pos X 0) a.finish) :
    a.t = (!a.s) ∧ ∃ y, edge P a.i a.s x y ∧
      address X a.s x * a.move = address X (!a.s) y := by
  have hne : a.t ≠ a.s := by
    intro ht
    have he : a.finish = a.start := Prod.ext rfl ht
    have hs : delta P (address X a.s x) a.start = delta P (pos X 0) a.start := by
      cases eq : a.s <;> simp [address, Tile.start, eq, pos, delta]
    rw [he, ← hs] at h
    exact a.ne_ends ha (address X a.s x) (Prod.ext he.symm (by rw [he]; exact h.symm))
  obtain ⟨i,s,t,k⟩ := a
  change t ≠ s at hne
  cases s <;> cases t
  · exact (hne rfl).elim
  · simp [Tile.finish, Tile.forward, delta, address, pos] at h
    have hx : x = source P i false k := by unfold code at h; omega
    refine ⟨rfl, source P i true k, ⟨k,hx,rfl⟩, ?_⟩
    rw [Tile.forward]
    apply Multiplicative.toAdd.injective
    ext <;> simp [address, pos, hx]
  · simp [Tile.finish, Tile.backward, delta, address, pos] at h
    have hx : x = source P i true (-k) := by unfold code at h; omega
    refine ⟨rfl, source P i false (-k), ⟨-k,hx,rfl⟩, ?_⟩
    rw [Tile.backward]
    apply Multiplicative.toAdd.injective
    ext <;> simp [address, pos, hx, sub_eq_add_neg]
  · exact (hne rfl).elim

theorem read_walk {s : Bool} {prev : Option (I P)} {x z X : ℤ} {l : List (Tile P)}
    (hn : normal (prev.map (fun i => (i,s))) l)
    (ha : ∀ p ∈ trace (address X s x) l, allowed P X p)
    (he : stop (address X s x) l = address X false z) :
    Walk P s x prev z l.length := by
  induction l generalizing s x prev with
  | nil =>
    have h := congrArg Multiplicative.toAdd he
    cases s with
    | false =>
      simp [stop, address, pos, code] at h
      have hx : x = z := by omega
      subst z
      exact Walk.nil
    | true =>
      simp [stop, address, pos, code] at h
      omega
  | cons a l ih =>
    simp only [trace, List.forall_mem_cons] at ha
    have hs : a.s = s := addr_first (P := P) (i := a.i) ha.1
    subst s
    obtain ⟨ht, y, hy, hm⟩ := addr_move (X := X) (x := x) hn.2.1 ha.2.1
    have hp : prev ≠ some a.i := by
      intro eq
      apply hn.1
      rw [eq]; rfl
    refine Walk.cons hy hp (ih ?_ ?_ ?_)
    · change normal (some (a.i,!a.s)) l
      rw [← ht]
      exact hn.2.2
    · rw [← hm]
      exact ha.2.2
    · rw [← hm]
      exact he

theorem walk_connected {s x prev y n} (h : Walk P s x prev y n) :
    Relation.EqvGen P.step x y := by
  induction h with
  | nil => exact .refl _
  | @cons s x y z prev i n h _ _ ih =>
    obtain ⟨k,rfl,rfl⟩ := h
    refine Relation.EqvGen.trans _ _ _ ?_ ih
    cases i with
    | none => exact .refl _
    | some i =>
      cases s
      · exact .rel _ _ ⟨i,k,rfl,rfl⟩
      · exact .symm _ _ (.rel _ _ ⟨i,k,rfl,rfl⟩)

end K516.Double
