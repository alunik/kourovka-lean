import Mader.Tests

set_option autoImplicit false
universe u
namespace Mader
variable {A : Type u} [AddCommGroup A]

private abbrev Rows (A : Type u) [AddCommGroup A] :=
  (Seq A × Seq A) ⊕ (Op A × Seq A) ⊕ {r : Seq A // Small r}

private def relations : Rows A → List (Seq A × Op A)
  | .inl (r,t) => [(r+t, AddMonoidHom.id A), (r, -AddMonoidHom.id A), (t, -AddMonoidHom.id A)]
  | .inr (.inl (g,r)) =>
      [(fun i => g.comp (r i), AddMonoidHom.id A), (r, -g)]
  | .inr (.inr r) => [(r.val, AddMonoidHom.id A)]

theorem matrix_of_slender (hs : EndoSlender A) (P : A → Prop) (Z : Op A → Prop)
    (hz : Z 0) : MatrixTest P Z := by
  refine ⟨Seq A, Rows A, oneSeq A, relations, fun n r => r n, ?_, ?_, ?_⟩
  · intro y _ hy
    have ya : ∀ r t, y (r+t) = y r + y t := by
      intro r t
      have h := hy (.inl (r,t))
      simp [relations, row] at h
      exact (eq_neg_of_add_eq_zero_left h).trans (by simp [add_comm])
    let f : Map A :=
      { toFun := y
        map_zero' := by simpa using (ya 0 0).symm
        map_add' := ya }
    have he : Equivariant f := by
      intro g r
      have h := hy (.inr (.inl (g,r)))
      simp [relations,row] at h
      exact eq_of_sub_eq_zero (by simpa [f, sub_eq_add_neg] using h)
    obtain ⟨N,hN⟩ := hs f he
    intro r
    let b : Seq A := fun i => if i < N then r i else 0
    have hb : Small b := ⟨N, fun i hi => by simp [b,Nat.not_lt.mpr hi]⟩
    have hz' := hy (.inr (.inr ⟨b,hb⟩))
    simp [relations,row] at hz'
    have ht : Tail N (r-b) := fun i hi => by simp [b,hi]
    have hh := hN _ ht
    rw [map_sub, sub_eq_zero] at hh
    exact hh.trans hz'
  · intro n
    simpa [oneSeq] using hz
  · rintro (⟨r,t⟩|⟨g,r⟩|⟨r,hr⟩)
    · refine ⟨0, fun n _ => ?_⟩
      have hx : opRow (relations (Sum.inl (r,t))) (fun x => x n) = 0 := by
        ext a
        simp [relations,opRow,add_assoc]
      rw [hx]
      exact hz
    · refine ⟨0, fun n _ => ?_⟩
      have hx : opRow (relations (.inr (.inl (g,r)))) (fun x => x n) = 0 := by
        ext a
        simp [relations,opRow]
      rw [hx]
      exact hz
    · obtain ⟨N,hN⟩ := hr
      refine ⟨N, fun n hn => ?_⟩
      simpa [relations,opRow,hN n hn] using hz

private theorem commute_row {I : Type u} (h : Map A) (he : Equivariant h)
    (l : List (I × Op A)) (s : ℕ → I → Op A) :
    row l (fun i => h (fun n => s n i)) = h (fun n => opRow l (s n)) := by
  induction l with
  | nil =>
    change (0:A) = h 0
    rw [map_zero]
  | cons x xs ih =>
    rcases x with ⟨i,g⟩
    simp only [row,opRow,ih,← he g (fun n => s n i)]
    exact (map_add h _ _).symm

theorem not_trace {P : A → Prop} {Z : Op A → Prop}
    (hz : Z 0) (hm : MatrixTest P Z) : ¬ Trace P Z := by
  rintro ⟨h,he,hp,hn,hs,hz'⟩
  obtain ⟨I,J,d,T,s,hinj,hd,hT⟩ := hm
  have kill : ∀ x : Seq A, (∃ N, ∀ n ≥ N, Z (x n)) → h x = 0 := by
    rintro x ⟨N,hN⟩
    let y : Seq A := fun n => if n < N then 0 else x n
    have hy : h y = 0 := by
      apply hz'
      intro i
      dsimp [y]
      split
      · exact hz
      · exact hN _ (by omega)
    have hx : Small (x-y) := ⟨N, fun n hn => by simp [y, Nat.not_lt.mpr hn]⟩
    simpa [map_sub,hy] using hs _ hx
  apply hn
  have hd' : h ((fun n => s n d) - oneSeq A) = 0 := hz' _ hd
  rw [map_sub,sub_eq_zero] at hd'
  rw [← hd']
  apply hinj (fun i => h (fun n => s n i)) (fun i => hp _)
  intro j
  rw [commute_row h he]
  exact kill _ (hT j)

end Mader
