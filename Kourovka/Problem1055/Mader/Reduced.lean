import Mader.Tests
import Mathlib.Tactic.Abel
set_option autoImplicit false
universe u
namespace Mader
variable {A : Type u} [AddCommGroup A] {p : ℕ}

private def part (t : ℕ → Seq A) (x : Seq A) : ℕ → Seq A
  | 0 => 0
  | n+1 => part t x n + fun j => (x n).comp (t n j - t (n+1) j)

private theorem part_add (t : ℕ → Seq A) (x y : Seq A) (n : ℕ) :
    part t (x+y) n = part t x n + part t y n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    simp only [part, ih]
    ext j a
    simp only [Pi.add_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
    abel

private theorem part_eq (t : ℕ → Seq A) (x : Seq A) (g : Op A) (n j : ℕ) :
    part t (fun i => g.comp (x i)) n j = g.comp (part t x n j) := by
  induction n with
  | zero => ext a; simp [part]
  | succ n ih =>
    ext a
    simp [part,ih]

private def assemble (t : ℕ → Seq A) : Seq A →+ Seq A where
  toFun x j := part t x (j+1) j
  map_zero' := by
    have he := part_add t 0 0
    funext j
    have hh : part t 0 (j+1) = 0 := by simpa using (he (j+1)).symm
    rw [hh]
  map_add' x y := by funext j; rw [part_add]; rfl

private theorem part_end (t : ℕ → Seq A) (x : Seq A) (j N : ℕ)
    (hc : ∀ n ≥ N, x n = 0 ∨ (t n j = 0 ∧ t (n+1) j = 0))
    (m : ℕ) (hm : N ≤ m) : part t x m j = part t x N j := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    ext a
    rcases hc m hm with hx|⟨ht,ht'⟩
    · simp [part,ih,hx]
    · simp [part,ih,ht,ht']

private theorem assemble_small (t : ℕ → Seq A) (ht : ∀ n, Tail n (t n))
    (x : Seq A) (N : ℕ) (hx : ∀ n ≥ N, x n = 0) : assemble t x = part t x N := by
  funext j
  change part t x (j+1) j = _
  rcases le_total N (j+1) with hl|hl
  · exact part_end t x j N (fun n hn => Or.inl (hx n hn)) _ hl
  · exact (part_end t x j (j+1) (fun n hn =>
      Or.inr ⟨ht n j (by omega), ht _ j (by omega)⟩) _ hl).symm

private theorem assemble_one (t : ℕ → Seq A) (ht : ∀ n, Tail n (t n)) :
    assemble t (oneSeq A) = t 0 := by
  have hs : ∀ n, part t (oneSeq A) n = t 0 - t n := by
    intro n
    induction n with
    | zero => simp [part]
    | succ n ih =>
      ext j a
      simp only [part,ih,oneSeq, Pi.add_apply, Pi.sub_apply, AddMonoidHom.add_apply,
        AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      abel
  funext j
  change part t (oneSeq A) (j+1) j = _
  rw [hs,Pi.sub_apply,ht (j+1) j (by omega),sub_zero]

theorem reduced_map (hc : Common p A) :
    ∃ h : Map A, Equivariant h ∧ (∀ x, p • h x = 0) ∧
      h (oneSeq A) ≠ 0 ∧ ∀ x, Small x → h x = 0 := by
  obtain ⟨f,a,he,hp,ha,ht⟩ := hc
  choose t ht hv using ht
  refine ⟨f.comp (assemble t), ?_, fun x => hp _, ?_, ?_⟩
  · intro g x
    simp only [AddMonoidHom.comp_apply, ← he g (assemble t x)]
    exact congrArg f (funext fun j => part_eq t x g (j+1) j)
  · simpa only [AddMonoidHom.comp_apply,assemble_one t ht,hv] using ha
  · rintro x ⟨N,hN⟩
    rw [AddMonoidHom.comp_apply,assemble_small t ht x N hN]
    clear hN
    induction N with
    | zero => simp [part]
    | succ n ih =>
      rw [part,map_add,ih,zero_add]
      change f (fun j => (x n).comp ((t n - t (n+1)) j)) = 0
      rw [he,map_sub,hv,hv,sub_self,map_zero]

end Mader
