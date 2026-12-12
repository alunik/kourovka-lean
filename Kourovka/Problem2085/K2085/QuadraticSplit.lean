import K2085.QuadraticCount

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Quadratic
variable {α : Type}

/-- A square can be extracted, two opposite pairs cross, or an adjacent
inverse pair could be removed. The first repeated name suffices. -/
inductive Shape : Word α → Prop where
  | square (u : Word α) (x : Letter α) (v d : Word α) :
      Shape (u ++ [x] ++ v ++ [x] ++ d)
  | crossing (u : Word α) (x y : Letter α) (b c d : Word α) (hne : x.1 ≠ y.1) :
      Shape (u ++ [x] ++ [y] ++ b ++ [bar x] ++ c ++ [bar y] ++ d)
  | cancel (u : Word α) (x : Letter α) (d : Word α) :
      Shape (u ++ [x] ++ [bar x] ++ d)

theorem sign_cases (x y : Letter α) (h : x.1 = y.1) : y = x ∨ y = bar x := by
  rcases x with ⟨a,p⟩
  rcases y with ⟨b,q⟩
  change a = b at h
  subst b
  cases p <;> cases q <;> simp [bar]

def Repeat (w : Word α) (n : ℕ) : Prop :=
  ∃ (u : Word α) (x : Letter α) (v : Word α) (z : Letter α) (d : Word α),
    w = u ++ [x] ++ v ++ [z] ++ d ∧ x.1 = z.1 ∧ n = u.length + 1 + v.length

theorem first_repeat (w : Word α) (hne : w ≠ [])
    (h : ∀ a, cnt w a = 0 ∨ cnt w a = 2) : ∃ n, Repeat w n := by
  rcases w with _|⟨x,w⟩
  · exact (hne rfl).elim
  specialize h x.1
  rw [cnt_cons,ite_eq_left rfl] at h
  obtain ⟨v,z,d,hw,hz⟩ := cnt_split w x.1 (by omega)
  exact ⟨1 + v.length, [], x, v, z, d, by simp [hw], hz.symm, rfl⟩

theorem of_first (u : Word α) (x y : Letter α) (b d : Word α)
    (h : ∀ a, cnt (u ++ [x] ++ (y :: b) ++ [bar x] ++ d) a = 0 ∨
      cnt (u ++ [x] ++ (y :: b) ++ [bar x] ++ d) a = 2)
    (hmin : ∀ n, Repeat (u ++ [x] ++ (y :: b) ++ [bar x] ++ d) n →
      u.length + 1 + (y :: b).length ≤ n) :
    Shape (u ++ [x] ++ (y :: b) ++ [bar x] ++ d) := by
  have hxy : x.1 ≠ y.1 := by
    intro he
    specialize h y.1
    simp only [cnt_app,cnt_cons,cnt_nil,bar,he,↓reduceIte] at h
    omega
  have hu : cnt u y.1 = 0 := by
    by_contra hn
    obtain ⟨a,z,c,he,hz⟩ := cnt_split u y.1 hn
    have le := hmin (a.length + 1 + (c ++ [x]).length)
      ⟨a,z,c ++ [x],y,b ++ [bar x] ++ d,by simp [he,List.append_assoc],hz,rfl⟩
    simp [he] at le
    omega
  have hb : cnt b y.1 = 0 := by
    by_contra hn
    obtain ⟨a,z,c,he,hz⟩ := cnt_split b y.1 hn
    have le := hmin ((u ++ [x]).length + 1 + a.length)
      ⟨u ++ [x],y,a,z,c ++ [bar x] ++ d,by simp [he,List.append_assoc],hz.symm,rfl⟩
    simp [he] at le
    omega
  specialize h y.1
  simp only [cnt_app,cnt_cons,cnt_nil,bar,hxy,hu,hb,↓reduceIte] at h
  obtain ⟨c,z,t,hd,hz⟩ := cnt_split d y.1 (by omega)
  subst d
  rcases sign_cases y z hz.symm with hz' | hz' <;> subst z
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      Shape.square (u ++ [x]) y (b ++ [bar x] ++ c) t
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      Shape.crossing u x y b c t hxy

theorem shape (w : Word α) (hne : w ≠ []) (h : ∀ a, cnt w a = 0 ∨ cnt w a = 2) :
    Shape w := by
  have hex := first_repeat w hne h
  have hmin := fun n (hn : Repeat w n) => Nat.find_min' hex hn
  obtain ⟨u,x,v,z,d,hw,hxz,hn⟩ := Nat.find_spec hex
  rw [hn] at hmin
  subst w
  rcases sign_cases x z hxz with rfl|rfl
  · exact Shape.square _ _ _ _
  rcases v with _|⟨y,b⟩
  · simpa only [List.append_nil] using Shape.cancel u x d
  exact of_first u x y b d h hmin

end K2085.Quadratic
