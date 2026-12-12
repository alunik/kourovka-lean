import K2180.RecursionController
import K2180.History

/-!
# Compilation of the correction into a fixed marked word

A disjoint family of active correction fibers in each site is aligned
with the global family of fibers. The latter can also contain inactive
fibers, including all those at height zero. The resulting word realizes
the precise left ratio of the two prescribed corrections.
-/
namespace K2180.Recursion.Access
open Set
noncomputable section

variable {d : ℕ} {ι κ : Type*} {α β : ι → Type*}
    {I O Y : ι → Chart} {J : κ → Chart}

def repair (w u v c : Word d) : Word d :=
  (read (FreeGroup.mk w) (FreeGroup.mk u) (FreeGroup.mk v) (FreeGroup.mk c)).toWord

theorem eval_repair (s : History.Tuple d) (w u v c : Word d) :
    eval s (repair w u v c) = read (eval s w) (eval s u) (eval s v) (eval s c) := by
  simp only [eval,repair,FreeGroup.mk_toWord,map_read]

/-- Flatten the changelist. Extra global fibers may be present, provided
their change is the identity. -/
theorem flatten (hy : Separated Y) (hj : Separated J)
    {E : ∀ i, α i → Chart} (he : ∀ i, Separated (E i))
    (tag : ∀ i, α i → κ)
    (place : ∀ i j x, Y i (E i j x) = J (tag i j) x)
    (f : ∀ i, α i → Line) (g : κ → Line)
    (same : ∀ i j, g (tag i j) = f i j)
    (rest : ∀ k, g k ≠ 1 → ∃ i j, tag i j = k) :
    paste hy (fun i => paste (he i) (f i)) = paste hj g := by
  ext x
  by_cases hx : ∃ i j t, Y i (E i j t) = x
  · obtain ⟨i,j,t,rfl⟩ := hx
    rw [paste_on,paste_on,place,place,paste_on,same]
  have left : paste hy (fun i => paste (he i) (f i)) x = x := by
    by_cases ha : Hit Y x
    · obtain ⟨i,t,rfl⟩ := ha
      have hn : ¬ Hit (E i) t := by
        rintro ⟨j,y,rfl⟩
        exact hx ⟨i,j,y,rfl⟩
      rw [paste_on,paste_off (he i) _ hn]
    exact paste_off hy _ ha
  rw [left]
  by_cases h : Hit J x
  · obtain ⟨k,t,rfl⟩ := h
    have hg : g k = 1 := by
      by_contra hn
      obtain ⟨i,j,rfl⟩ := rest k hn
      exact hx ⟨i,j,t,place i j t⟩
    rw [paste_on,hg]
    rfl
  exact (paste_off hj _ h).symm

structure Alignment (Y : ι → Chart) (E : ∀ i, α i → Chart)
    (J : κ → Chart) (H : κ → ℤ) (tag : ∀ i, α i → κ) : Prop where
  place : ∀ i j x, Y i (E i j x) = J (tag i j) x
  active : ∀ i j, H (tag i j) = 1
  cover : ∀ k, H k ≠ 0 → ∃ i j, tag i j = k

variable {E : ∀ i, α i → Chart} {H : κ → ℤ} {tag : ∀ i, α i → κ}

theorem Alignment.enlarge (a : Alignment Y E J H tag)
    {Y' : ι → Chart} {E' : ∀ i, α i → Chart} {J' : κ → Chart} {L : Enlargement}
    (hy : ∀ i, L.maps (Y i) (Y' i)) (he : ∀ i j, L.maps (E i j) (E' i j))
    (hj : ∀ k, L.maps (J k) (J' k)) : Alignment Y' E' J' H tag where
  place i j := Enlargement.agree (L.comp (hy i) (he i j)) (hj (tag i j)) (a.place i j)
  active := a.active
  cover := a.cover

theorem Alignment.initial (a : Alignment Y E J H tag)
    (hy : Separated Y) (he : ∀ i, Separated (E i)) (hj : Separated J)
    {q : ι → Line} {Q : κ → Line} (hq : ∀ i j, Q (tag i j) = q i) :
    paste hy (fun i => paste (he i) (fun _ => q i)) =
      paste hj (fun k => Q k ^ H k) := by
  apply flatten hy hj he tag a.place
  · intro i j
    rw [a.active,zpow_one,hq]
  · intro k h
    apply a.cover k
    intro hh
    exact h (by rw [hh,zpow_zero])

theorem Alignment.revise (a : Alignment Y E J H tag)
    (hy : Separated Y) (he : ∀ i, Separated (E i)) (hj : Separated J)
    {q q' : ι → Line} {Q Q' : κ → Line}
    (hq : ∀ i j, Q (tag i j) = q i) (hq' : ∀ i j, Q' (tag i j) = q' i) :
    paste hy (fun i => paste (he i) (fun _ => q' i * (q i)⁻¹)) =
      paste hj (fun k => Q' k ^ H k * (Q k ^ H k)⁻¹) := by
  apply flatten hy hj he tag a.place
  · intro i j
    rw [a.active,zpow_one,zpow_one,hq,hq']
  · intro k h
    apply a.cover k
    intro hh
    exact h (by simp only [hh,zpow_zero,mul_inv_cancel])

variable {A : ∀ i, Record (α i) (β i)} {w u v c : Word d} {s t : History.Tuple d}

theorem ratio (a : Record κ ι) (p' : ι → Line) :
    (a.assign p').M * a.M⁻¹ =
      paste a.f.sep (fun _ => (a.assign p').q * a.q⁻¹) := by
  simp only [Record.assign,Frame.repair,Frame.ratio,change,mul_inv_cancel_right]

theorem begin_repair (hi : Separated I) (ho : Separated O) (hy : Separated Y)
    (f : ∀ i, Frame (α i) (β i)) (p : ∀ i, β i → Line)
    (hw : Reads (eval s w) I O (fun i => (Record.start (f i) (p i)).q))
    (hu : eval s u = paste hi (fun i => (f i).S))
    (hv : eval s v = paste ho (fun i => (f i).S))
    (hc : ∀ i x, eval s c (Y i x) = O i ((f i).b x))
    (hj : Separated J) (a : Alignment Y (fun i => (f i).c) J H tag)
    {Q : κ → Line} (hq : ∀ i j, Q (tag i j) = (Record.start (f i) (p i)).q) :
    eval s (repair w u v c) = paste hj (fun k => Q k ^ H k) := by
  rw [eval_repair,hu,hv,initial hi ho hy f p hw hc]
  exact a.initial hy (fun i => (f i).sep) hj hq

theorem Controller.repair_update
    (h : Controller I O Y A (eval s w) (eval s u) (eval s c))
    (p' : ∀ i, β i → Line)
    (hw : Reads (eval t w) I O (fun i => ((A i).assign (p' i)).q))
    (hu : eval t u = eval s u) (hv : eval t v = eval s v) (hc : eval t c = eval s c)
    (hj : Separated J) (a : Alignment Y (fun i => (A i).f.c) J H tag)
    {Q Q' : κ → Line} (hq : ∀ i j, Q (tag i j) = (A i).q)
    (hq' : ∀ i j, Q' (tag i j) = ((A i).assign (p' i)).q) :
    eval t (repair w u v c) =
      paste hj (fun k => Q' k ^ H k * (Q k ^ H k)⁻¹) * eval s (repair w u v c) := by
  rw [← mul_inv_eq_iff_eq_mul,eval_repair,eval_repair,hu,hv,hc,(h.revise p' hw (eval s v)).2]
  simp only [ratio]
  exact a.revise h.targets (fun i => (A i).f.sep) hj hq hq'

#print axioms begin_repair
#print axioms Controller.repair_update

end
end K2180.Recursion.Access
