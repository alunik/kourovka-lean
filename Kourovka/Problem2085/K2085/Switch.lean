import K2085.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085
namespace Voltage

variable {α V I : Type} [Fintype I] {w : Word α}
variable {R : Rich w V I} {x : α}

structure Switch (R : Rich w V I) (x : α) where
  tail : Bool → V
  label : (Bool × AtGen w x) ↪ I
  hit : ∀ (b : Bool) (j : AtGen w x), R.tr (StateAt w R.p (tail b) j.val) = some (label (b,j))

namespace Switch
variable (s : Switch R x)
def supp : Finset I := Finset.univ.map s.label

theorem mem_supp (a : I) :
    a ∈ s.supp ↔ ∃ b j, s.label (b,j) = a := by
  simp [supp]

theorem card_supp : s.supp.card ≤ 2 * w.length := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : AtGen w x → Phase w) Subtype.val_injective
  simp [Phase] at h
  simp [supp, Fintype.card_prod]
  omega

def run : I → I :=
  Function.extend s.label (fun p => s.label (!p.1,p.2)) id

@[simp] theorem run_label (b : Bool) (j : AtGen w x) :
    s.run (s.label (b,j)) = s.label (!b,j) :=
  s.label.injective.extend_apply _ _ _

theorem run_out {a : I} (ha : a ∉ s.supp) : s.run a = a := by
  have h : ¬∃ p, s.label p = a := by simpa [supp] using ha
  exact Function.extend_apply' _ _ _ h

@[simp] theorem run_run (a : I) : s.run (s.run a) = a := by
  by_cases h : a ∈ s.supp
  · obtain ⟨b,j,rfl⟩ := (s.mem_supp _).mp h
    simp
  · rw [s.run_out h, s.run_out h]

theorem run_mem {a : I} (ha : a ∈ s.supp) : s.run a ∈ s.supp := by
  obtain ⟨b,j,rfl⟩ := (s.mem_supp _).mp ha
  exact (s.mem_supp _).mpr ⟨!b,j,(s.run_label b j).symm⟩

theorem run_ne {a : I} (ha : a ∈ s.supp) : s.run a ≠ a := by
  obtain ⟨b,j,rfl⟩ := (s.mem_supp _).mp ha
  rw [s.run_label]
  exact fun h => by simpa using congrArg Prod.fst (s.label.injective h)

theorem tail_inj (i : AtGen w x) : Function.Injective s.tail := by
  intro b c h
  have h' := s.hit b i
  rw [h, s.hit] at h'
  exact (congrArg Prod.fst (s.label.injective (Option.some.inj h'))).symm

end Switch

def Room (R : Rich w V I) (x : α) (i : AtGen w x) : Prop :=
  ∀ (a : I) (S : Finset I), a ∉ S → S.card ≤ 4 * w.length + 4 →
    ∃ (u : V) (f : AtGen w x ↪ I), f i = a ∧ (∀ j, f j ∉ S) ∧
      ∀ j, R.tr (StateAt w R.p u j.val) = some (f j)

variable {i : AtGen w x}

theorem pair_exists (hr : Room R x i) (a b : I) (hab : a ≠ b)
    (S : Finset I) (ha : a ∉ S) (hb : b ∉ S) (hs : S.card ≤ 2 * w.length + 1) :
    ∃ s : Switch R x, s.run a = b ∧ ∀ y ∈ s.supp, y ∉ S := by
  obtain ⟨u, f, hi, hf, hf'⟩ := hr a (insert b S) (by simp [hab, ha])
    (by have := Finset.card_insert_le b S; omega)
  let T := Finset.univ.map f
  have hT : T.card ≤ w.length := by
    have h := Fintype.card_le_of_injective
      (Subtype.val : AtGen w x → Phase w) Subtype.val_injective
    simpa [T, Phase] using h
  have hbt : b ∉ T := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    exact hf j (by simp [hj])
  obtain ⟨v, g, gi, hg, hg'⟩ := hr b (T ∪ S) (by simp [hbt, hb])
    (by have := Finset.card_union_le T S; omega)
  have hfg (j k : AtGen w x) : f j ≠ g k := by
    intro e
    exact hg k (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,e⟩))
  let l : (Bool × AtGen w x) ↪ I :=
    ⟨fun p => if p.1 then g p.2 else f p.2, by
      rintro ⟨b₁,j⟩ ⟨b₂,k⟩ h
      cases b₁ <;> cases b₂
      · exact Prod.ext rfl (f.injective (show f j = f k from h))
      · exact (hfg j k h).elim
      · exact (hfg k j h.symm).elim
      · exact Prod.ext rfl (g.injective (show g j = g k from h))⟩
  let s : Switch R x :=
    ⟨fun b => if b then v else u,l,by
      intro c j
      cases c
      · exact hf' j
      · exact hg' j⟩
  refine ⟨s, ?_, ?_⟩
  · have eq : s.label (false,i) = a := hi
    rw [← eq, s.run_label]
    exact gi
  · intro y hy
    obtain ⟨c,j,rfl⟩ := (s.mem_supp _).mp hy
    cases c
    · exact fun h => hf j (Finset.mem_insert_of_mem h)
    · exact fun h => hg j (Finset.mem_union_right _ h)

def run : List (Switch R x) → I → I
  | [], a => a
  | s :: l, a => run l (s.run a)

theorem run_append (l m : List (Switch R x)) (a : I) :
    run (l ++ m) a = run m (run l a) := by
  induction l generalizing a with
  | nil => rfl
  | cons s l ih => exact ih (s.run a)


theorem three (hr : Room R x i) (a b c : I) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ l : List (Switch R x), run l a = c ∧ run l c = b ∧ run l b = a ∧
      ∀ y, y ≠ a → y ≠ b → y ≠ c → run l y = y := by
  obtain ⟨s,hs,hs'⟩ := pair_exists hr a b hab {c} (by simp [hac]) (by simp [hbc])
    (by simp)
  have hc : c ∉ s.supp := fun h => hs' _ h (by simp)
  obtain ⟨t,ht,ht'⟩ := pair_exists hr a c hac (s.supp.erase a) (by simp)
    (by simp [hc]) (by
      have h₁ := Finset.card_erase_le (a := a) (s := s.supp)
      have h₂ := s.card_supp
      omega)
  have hst (y) (hy : y ∈ s.supp) (hya : y ≠ a) : y ∉ t.supp :=
    fun h => ht' y h (Finset.mem_erase.mpr ⟨hya,hy⟩)
  have hts (y) (hy : y ∈ t.supp) (hya : y ≠ a) : y ∉ s.supp :=
    fun h => hst y h hya hy
  have hsa : a ∈ s.supp := by
    by_contra h
    exact hab ((s.run_out h).symm.trans hs)
  have hsb : b ∈ s.supp := hs ▸ s.run_mem hsa
  have htbo := t.run_out (hst b hsb hab.symm)
  have hsco := s.run_out hc
  have hsb' : s.run b = a := by rw [← hs, s.run_run]
  have htc' : t.run c = a := by rw [← ht, t.run_run]
  refine ⟨[s,t,s,t], ?_, ?_, ?_, ?_⟩
  · simp only [run, hs, htbo, hsb', ht]
  · simp only [run, hsco, htc', hs, htbo]
  · simp only [run, hsb', ht, hsco, htc']
  · intro y hya hyb hyc
    change t.run (s.run (t.run (s.run y))) = y
    by_cases hy : y ∈ s.supp
    · have hsa' : s.run y ≠ a := by
        intro h
        exact hyb (by rw [← hs, ← h, s.run_run])
      rw [t.run_out (hst _ (s.run_mem hy) hsa'), s.run_run, t.run_out (hst _ hy hya)]
    · rw [s.run_out hy]
      by_cases hy' : y ∈ t.supp
      · have hta' : t.run y ≠ a := by
          intro h
          exact hyc (by rw [← ht, ← h, t.run_run])
        rw [s.run_out (hts _ (t.run_mem hy') hta'), t.run_run]
      · rw [t.run_out hy', s.run_out hy, t.run_out hy']

theorem extend_odd (hr : Room R x i) (a : I) (n : ℕ) (S : Finset I)
    (ha : a ∉ S) (hcard : S.card = 2 * n) :
    ∃ l : List (Switch R x),
      (∀ y, y ≠ a → y ∉ S → run l y = y) ∧
      ∀ C : I → Prop, (∀ y, C (run l y) ↔ C y) → ∀ y ∈ S, C y ↔ C a := by
  induction n generalizing S with
  | zero =>
    have h : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    exact ⟨[], fun _ _ _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hbcard := Finset.card_erase_of_mem hb
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (S.erase b).card by omega)
    have hccard := Finset.card_erase_of_mem hc
    obtain ⟨hcb,hc'⟩ := Finset.mem_erase.mp hc
    have hab : a ≠ b := fun e => ha (e.symm ▸ hb)
    have hac : a ≠ c := fun e => ha (e.symm ▸ hc')
    obtain ⟨l,hl,hl'⟩ := ih ((S.erase b).erase c) (by simp [ha]) (by omega)
    obtain ⟨m,ma,mc,mb,mo⟩ := three hr a b c hab hac hcb.symm
    refine ⟨l ++ m, ?_, ?_⟩
    · intro y hya hy
      rw [run_append, hl y hya (by simp [hy])]
      exact mo y hya (fun e => hy (e.symm ▸ hb)) (fun e => hy (e.symm ▸ hc'))
    · intro C hC y hy
      have cb := hC b
      have cc := hC c
      rw [run_append, hl b hab.symm (by simp), mb] at cb
      rw [run_append, hl c hac.symm (by simp), mc] at cc
      have cm (z) : C (run m z) ↔ C z := by
        by_cases hza : z = a
        · rw [hza, ma]
          exact cc.symm.trans cb.symm
        by_cases hzb : z = b
        · rw [hzb, mb]
          exact cb
        by_cases hzc : z = c
        · rw [hzc, mc]
          exact cc
        rw [mo z hza hzb hzc]
      by_cases hyb : y = b
      · rw [hyb]; exact cb.symm
      by_cases hyc : y = c
      · rw [hyc]; exact cc.symm.trans cb.symm
      apply hl' C _ y (by simp [hyc, hyb, hy])
      intro z
      have h := hC z
      rwa [run_append, cm] at h

theorem exists_schedule (hr : Room R x i) :
    ∃ l : List (Switch R x), ∀ C : I → Prop, (∀ y, C (run l y) ↔ C y) →
      ∀ a b, C a ↔ C b := by
  obtain ⟨n,hn⟩ := R.odd
  obtain ⟨a⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l,_,h⟩ := extend_odd hr a n (Finset.univ.erase a) (by simp)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega)
  refine ⟨l, ?_⟩
  intro C hC b c
  have h' (y) : C y ↔ C a := by
    by_cases hy : y = a
    · rw [hy]
    exact h C hC y (by simp [hy])
  exact (h' b).trans (h' c).symm

end Voltage
end K2085
