import K516.MachineCore

/-! Compile the vector basis of primitive recursion into finitely many
counter instructions. A subroutine leaves all registers below its destination
unchanged. It may use any higher register without assuming initial contents. -/

namespace K516.Counter

open Cmd List.Vector

abbrev Args (m : ℕ) := List.Vector ℕ m

variable {m n : ℕ}

def inputs (I : Fin m → ℕ) (s : Mem) : Args m := ofFn fun j => s (I j)

theorem inputs_get (I : Fin m → ℕ) (s : Mem) (j : Fin m) :
    (inputs I s).get j = s (I j) := by simp [inputs]

theorem inputs_cons (I : Fin (m+1) → ℕ) (s : Mem) :
    inputs I s = s (I 0) ::ᵥ inputs (fun j : Fin m => I j.succ) s := by
  ext j
  cases j using Fin.cases <;> simp [inputs]

theorem inputs_eq {I : Fin m → ℕ} {s t : Mem} (h : ∀ i, t (I i) = s (I i)) :
    inputs I t = inputs I s := by
  ext j
  simp [inputs_get,h]

def Realises (f : Args m → ℕ) : Prop :=
  ∀ (k : ℕ) (I : Fin m → ℕ), (∀ j, I j < k) →
    ∃ c : Cmd, ∀ s, ∃ t, Runs c s t ∧ t k = f (inputs I s) ∧ ∀ j < k, t j = s j

private theorem gather (g : Fin n → Args m → ℕ) (hg : ∀ j, Realises (g j))
    (k : ℕ) (I : Fin m → ℕ) (h : ∀ j, I j < k) :
    ∃ c : Cmd, ∀ s, ∃ t, Runs c s t ∧ (∀ j : Fin n, t (k+j.val) = g j (inputs I s)) ∧
      ∀ j < k, t j = s j := by
  induction n generalizing k with
  | zero => exact ⟨skip,fun s => ⟨s,.skip,fun i => i.elim0,fun _ _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := hg 0 k I h
    obtain ⟨b,hb⟩ := ih (fun j => g j.succ) (fun j => hg _) (k+1) (fun j => Nat.lt_succ_of_lt (h j))
    refine ⟨seq a b,fun s => ?_⟩
    obtain ⟨t,ht,htk,ht'⟩ := ha s
    obtain ⟨u,hu,huv,hu'⟩ := hb t
    refine ⟨u,.seq ht hu,?_,fun j hj => (hu' j (by omega)).trans (ht' j hj)⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa using (hu' k (by omega)).trans htk
    | succ j =>
      rw [Fin.val_succ,show k + (j.val+1) = k+1+j.val by omega,huv]
      rw [inputs_eq (I := I) (s := s) (t := t) (fun i => ht' _ (h i))]

private theorem of_comp {f : Args n → ℕ} (g : Fin n → Args m → ℕ)
    (hf : Realises f) (hg : ∀ j, Realises (g j)) :
    Realises fun v => f (ofFn fun j => g j v) := by
  intro k I h
  let J (j : Fin n) := k+j.val
  obtain ⟨a,ha⟩ := gather g hg k I h
  obtain ⟨b,hb⟩ := hf (k+n+1) J (by intro j; dsimp [J]; omega)
  refine ⟨seq a (seq b (move (k+n+1) k)),fun s => ?_⟩
  obtain ⟨t,ht,htv,ht'⟩ := ha s
  obtain ⟨u,hu,huk,hu'⟩ := hb t
  obtain ⟨v,hv,hvk,hv'⟩ := move_run (i := k+n+1) (j := k) (by omega) u
  refine ⟨v,.seq ht (.seq hu hv),?_,?_⟩
  · rw [hvk,huk]
    change f (ofFn fun j => t (k+j.val)) = _
    simp_rw [htv]
  · intro j hj
    rw [hv' j (by omega) (by omega),hu' j (by omega),ht' j hj]

private theorem loop_inv {i : ℕ} {body : Cmd} (P : ℕ → Mem → Prop)
    (step : ∀ a s, P a s → s i ≠ 0 →
      ∃ t, Runs body (down s i) t ∧ P (a+1) t ∧ t i = s i - 1)
    {a s} (h : P a s) : ∃ t, Runs (loop i body) s t ∧ P (a + s i) t := by
  generalize he : s i = v
  induction v generalizing s a with
  | zero => exact ⟨s,.done he,h⟩
  | succ v ih =>
    obtain ⟨t,ht,hp,hi⟩ := step a s h (by omega)
    obtain ⟨u,hu,hpu⟩ := ih hp (by omega)
    exact ⟨u,.more (by omega) ht hu,by rw [show a+v.succ = a+1+v by omega]; exact hpu⟩

private theorem of_prec {f : Args n → ℕ} {g : Args (n+2) → ℕ}
    (hf : Realises f) (hg : Realises g) :
    Realises fun v : Args (n+1) => v.head.rec (f v.tail)
      fun a z => g (a ::ᵥ z ::ᵥ v.tail) := by
  intro k I hI
  let J (j : Fin n) := I j.succ
  let B : Fin (n+2) → ℕ := Fin.cons (k+2) (Fin.cons k J)
  have hJ : ∀ j, J j < k := fun j => hI j.succ
  have hB : ∀ j, B j < k+3 := by
    intro j
    cases j using Fin.cases with
    | zero => simp [B]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [B]
      | succ j => simpa [B] using Nat.lt_trans (hJ j) (show k < k+3 by omega)
  obtain ⟨c,hc⟩ := hf k J hJ
  obtain ⟨d,hd⟩ := hg (k+3) B hB
  let body := seq d (seq (move (k+3) k) (inc (k+2)))
  refine ⟨seq c (seq (copy (I 0) (k+1)) (seq (clear (k+2)) (loop (k+1) body))), fun s => ?_⟩
  let F (m : ℕ) : ℕ := m.rec (f (inputs J s)) fun a z => g (a ::ᵥ z ::ᵥ inputs J s)
  let P (a : ℕ) (v : Mem) := v (k+2) = a ∧ v k = F a ∧ ∀ j < k, v j = s j
  have advance : ∀ a v, P a v → v (k+1) ≠ 0 →
      ∃ w, Runs body (down v (k+1)) w ∧ P (a+1) w ∧ w (k+1) = v (k+1)-1 := by
    intro a v hv _
    obtain ⟨ha,ha',hv'⟩ := hv
    have hargs : inputs B (down v (k+1)) = a ::ᵥ F a ::ᵥ inputs J s := by
      rw [inputs_cons,inputs_cons]
      have htail : inputs J (down v (k+1)) = inputs J s :=
        inputs_eq fun i => by
          have := hJ i
          simp [down,show J i ≠ k+1 by omega,hv' _ this]
      simp [B, down, ha,ha'] at htail ⊢
      exact congrArg (fun z => a ::ᵥ F a ::ᵥ z) htail
    obtain ⟨t,ht,htk,ht'⟩ := hd (down v (k+1))
    rw [hargs] at htk
    obtain ⟨u,hu,huk,hu'⟩ := move_run (i := k+3) (j := k) (by omega) t
    refine ⟨_,.seq ht (.seq hu .inc),⟨?_,?_,?_⟩,?_⟩
    · simp only [up,put_self]
      rw [hu' (k+2) (by omega) (by omega),ht' _ (by omega)]
      simp [down,ha]
    · rw [up,put_other (by omega),huk,htk]
    · intro j hj
      rw [up,put_other (by omega),hu' _ (by omega) (by omega),ht' _ (by omega),
        down,put_other (by omega),hv' _ hj]
    · rw [up,put_other (by omega),hu' _ (by omega) (by omega),ht' _ (by omega),
        down,put_self]
  obtain ⟨t,ht,htk,ht'⟩ := hc s
  obtain ⟨v,hv,hvk,hv'⟩ := copy_run (d := k+1) (Nat.lt_succ_of_lt (hI 0)) t
  have hp : P 0 (put v (k+2) 0) := by
    refine ⟨put_self ..,?_,?_⟩
    · rw [put_other (by omega),hv' _ (by omega),htk]; rfl
    · intro j hj
      rw [put_other (by omega),hv' _ (by omega),ht' _ hj]
  obtain ⟨w,hw,_,hwk,hw'⟩ := loop_inv P advance hp
  refine ⟨w,.seq ht (.seq hv (.seq (clear_run _ _) hw)),?_,hw'⟩
  rw [inputs_cons,hwk,put_other (by omega),hvk,ht' _ (hI 0),Nat.zero_add]
  rfl

theorem compiler {f : Args m → ℕ} (hf : Nat.Primrec' f) : Realises f := by
  induction hf with
  | zero =>
    intro k I _
    exact ⟨clear k,fun s => ⟨_,clear_run k s,put_self ..,
      fun j hj => put_other (ne_of_lt hj) ..⟩⟩
  | succ =>
    intro k I h
    refine ⟨seq (copy (I 0) k) (inc k),fun s => ?_⟩
    obtain ⟨t,ht,hk,ht'⟩ := copy_run (h 0) s
    exact ⟨_,.seq ht .inc,by simp [up,inputs,hk],
      fun j hj => by simp [up,ne_of_lt hj,ht' j hj]⟩
  | get i =>
    intro k I h
    exact ⟨copy (I i) k,fun s => by simpa [inputs_get] using copy_run (h i) s⟩
  | comp g _ _ hf hg => exact of_comp g hf hg
  | prec _ _ hf hg => exact of_prec hf hg

end K516.Counter
