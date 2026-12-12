import K2180.RecursionControlAssign
import K2180.Program

/-! Change and lift interfaces for the installed controller. -/
namespace K2180.Recursion.Child.Control
open Local Arena History Set
open K2179.Selectors
noncomputable section

variable {A : Base.Alphabet} {U C V : Sites} {α κ : Type} {z z' : State A C α}
    {s : U.T ⊆ C.T} {w u v k : Word A.d}
    (D : Control z s κ w u v k)

theorem regular_pi {ι : Type} [Finite ι] {x : U.T → ι → Line}
    (h : ∀ j, Regular (C := U) (fun i => x i j)) : Regular (C := U) x := by
  classical
  let _ := Fintype.ofFinite ι
  choose n e using h
  refine ⟨Finset.univ.sup n,?_⟩
  intro p q eq
  funext j
  exact e j p q (word_shrink eq (Finset.le_sup (f := n) (Finset.mem_univ j)))

theorem terminal_regular {x : U.T → Term → Line}
    (hn : Regular (C := U) (fun i => x i none))
    (hs : ∀ j, Regular (C := U) (fun i => x i (some j))) :
    Regular (C := U) x :=
  regular_pi (by rintro (_ | j); exact hn; exact hs j)

theorem over_normal [Countable κ] {L : Cover} {B' : Normal z' s (ℕ × κ)}
    (e : Normal.Above D.B B' L) (h : D.reserve.Lifted L) :
    ∃ D' : Control z' s κ w u v k, D'.B = B' ∧ D.Above D' L := by
  obtain ⟨_,hk⟩ := combined h
  obtain ⟨Y',hy⟩ := hk.1 D.Y (mem_insert _ _)
  choose a' ha using fun i => (D.a i).raise L.toEnlargement
    (fun c hc => hk.1 c (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hc⟩)))
    (fun f hf => hk.2 f (mem_iUnion.mpr ⟨i,hf⟩))
  obtain ⟨D',eq,_,_,h'⟩ := D.moved e ha hy
  exact ⟨D',eq,h'⟩

theorem transports {i o : Word A.d} (t : D.B.Transports i o) (p : U.T → Term → Line)
    (hp : Regular (C := U) p)
    (hi : eval (D.next p hp).m.s i = eval z.m.s i)
    (ho : eval (D.next p hp).m.s o = eval z.m.s o) :
    (D.normal p hp).Transports i o where
  incoming j x := by rw [hi]; exact t.incoming j x
  outgoing j x := by rw [ho]; exact t.outgoing j x

theorem frozen {i : Word A.d} (hw : z.read w)
    (h : Windows.Frozen (A := A) V w i) (sv : V.T ⊆ C.T) (hd : Disjoint U.T V.T)
    {p : U.T → Term → Line} {hp : Regular (C := U) p} (ha : (D.next p hp).read w) :
    eval (D.next p hp).m.s i = eval z.m.s i :=
  h.alter_eq z s (D.program p) (D.program_regular hp) sv hd hw ha

theorem frozenFree {i : Word A.d} (hw : z.read w)
    (h : Windows.Frozen (A := A) V w i) (sv : V.T ⊆ C.T) (hd : Disjoint U.T V.T)
    {r : U.T → Line} {hr : Regular (C := U) r} (ha : (D.B.binding.next r hr).read w) :
    eval (D.B.binding.next r hr).m.s i = eval z.m.s i :=
  h.alter_eq z s (D.B.binding.program r) (D.B.binding.program_regular hr) sv hd hw ha

#print axioms over_normal
#print axioms terminal_regular
end
end K2180.Recursion.Child.Control
