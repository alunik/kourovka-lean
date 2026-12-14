import K516.DoubleDef

/-! A passage along a single rule has an entry tag, an exit tag and an integer.
Matching endpoints concatenate by adding the integer parameters. -/
noncomputable section
namespace K516.Double

variable (P : Progressions)

abbrev Words := FreeGroup (Tag P)

structure Tile where
  i : I P
  s : Bool
  t : Bool
  k : ℤ

def pitch (i : I P) : D := Multiplicative.ofAdd
  (code (source P i false 1) - code (source P i false 0),
   code (source P i true 0) - code (source P i true 1))

def gate (i : I P) (s : Bool) : D :=
  if s then Multiplicative.ofAdd (code (source P i false 0), -code (source P i true 0))
  else 1

def port (i : I P) (s : Bool) : Words P := if s then FreeGroup.of (i,true) else 1

variable {P}

def Tile.start (a : Tile P) : Tag P := (a.i, a.s)
def Tile.finish (a : Tile P) : Tag P := (a.i, a.t)
def Tile.proper (a : Tile P) : Prop := a.s = a.t → a.k ≠ 0

def Tile.word (a : Tile P) : Words P :=
  (port P a.i a.s)⁻¹ * (FreeGroup.of (a.i,false))^a.k * port P a.i a.t

def Tile.move (a : Tile P) : D :=
  (gate P a.i a.s)⁻¹ * (pitch P a.i)^a.k * gate P a.i a.t

def Tile.merge (a b : Tile P) : Tile P := ⟨a.i,a.s,b.t,a.k + b.k⟩

theorem Tile.merge_word {a b : Tile P} (h : a.finish = b.start) :
    (a.merge b).word = a.word * b.word := by
  obtain ⟨i,s,t,k⟩ := a
  obtain ⟨j,u,v,l⟩ := b
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  simp [word, merge, zpow_add, mul_assoc]

theorem Tile.improper {a : Tile P} (h : ¬ a.proper) : a.word = 1 := by
  unfold proper at h
  push Not at h
  simp [word, h.1, h.2]

def normal (prev : Option (Tag P)) : List (Tile P) → Prop
  | [] => True
  | a::l => prev ≠ some a.start ∧ a.proper ∧ normal (some a.finish) l

def word : List (Tile P) → Words P
  | [] => 1
  | a::l => a.word * word l

theorem normal.forget {prev : Option (Tag P)} {l : List (Tile P)}
    (h : normal prev l) : normal none l := by
  cases l with
  | nil => trivial
  | cons a l => exact ⟨by simp, h.2⟩

theorem prepend (a : Tile P) {l : List (Tile P)} (h : normal none l) :
    ∃ r, normal none r ∧ word r = a.word * word l := by
  by_cases ha : a.proper
  · cases l with
    | nil => exact ⟨[a], ⟨by simp, ha, trivial⟩, rfl⟩
    | cons b l =>
      by_cases he : a.finish = b.start
      · have hend : (a.merge b).finish = b.finish := by
          change (a.i, b.t) = (b.i,b.t)
          exact Prod.ext (Prod.mk.inj he).1 rfl
        rw [word, ← mul_assoc, ← Tile.merge_word he]
        by_cases hm : (a.merge b).proper
        · refine ⟨a.merge b :: l, ⟨by simp, hm, ?_⟩, rfl⟩
          rw [hend]
          exact h.2.2
        · exact ⟨l, h.2.2.forget, by rw [Tile.improper hm, one_mul]⟩
      · exact ⟨a::b::l, ⟨by simp, ha, by simpa using he, h.2⟩, rfl⟩
  · exact ⟨l, h, by rw [Tile.improper ha, one_mul]⟩

theorem normalize_mul (l : List (Tile P)) {r : List (Tile P)} (hr : normal none r) :
    ∃ t, normal none t ∧ word t = word l * word r := by
  induction l with
  | nil => exact ⟨r,hr, by simp [word]⟩
  | cons a l ih =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨t, ht, hte⟩ := prepend a hu
    exact ⟨t, ht, by rw [hte, he, word, mul_assoc]⟩

theorem normalize (z : Words P) : ∃ l, normal none l ∧ word l = z := by
  induction z using FreeGroup.induction_on with
  | one => exact ⟨[], trivial, rfl⟩
  | of a =>
    obtain ⟨i,s⟩ := a
    let t : Tile P := ⟨i,false,s,if s then 0 else 1⟩
    obtain ⟨l,hl,he⟩ := prepend t (l := []) trivial
    exact ⟨l, hl, by rw [he]; cases s <;> simp [word, t, Tile.word, port]⟩
  | inv_of a _ =>
    obtain ⟨i,s⟩ := a
    let t : Tile P := ⟨i,s,false,if s then 0 else -1⟩
    obtain ⟨l,hl,he⟩ := prepend t (l := []) trivial
    exact ⟨l, hl, by rw [he]; cases s <;> simp [word, t, Tile.word, port]⟩
  | mul x y hx hy =>
    obtain ⟨l,_,rfl⟩ := hx
    obtain ⟨r,hr,rfl⟩ := hy
    exact normalize_mul l hr

variable (P)

theorem embed_port (i : I P) (s : Bool) :
    embed P (port P i s) =
      letter P (i,false) * SemidirectProduct.inr (gate P i s) * (letter P (i,s))⁻¹ := by
  cases s
  · simp [port, gate]
  · simp only [port, ite_true, embed, FreeGroup.lift_apply_of, gen]
    rfl

theorem embed_power (i : I P) (k : ℤ) :
    embed P ((FreeGroup.of (i,false))^k) =
      letter P (i,false) * SemidirectProduct.inr (pitch P i ^ k) * (letter P (i,false))⁻¹ := by
  have e : embed P (FreeGroup.of (i,false)) =
      MulAut.conj (letter P (i,false)) (SemidirectProduct.inr (pitch P i)) := by
    rw [embed, FreeGroup.lift_apply_of]; rfl
  rw [map_zpow, e, ← map_zpow, ← map_zpow, MulAut.conj_apply]

variable {P}

theorem Tile.embed_word (a : Tile P) :
    embed P a.word =
      letter P a.start * SemidirectProduct.inr a.move * (letter P a.finish)⁻¹ := by
  rw [word, map_mul, map_mul, map_inv, embed_port, embed_power, embed_port]
  simp only [move, start, finish, map_mul, map_inv]
  group

end K516.Double
