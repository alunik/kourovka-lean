import Mathlib

/-!
# Polynomial filters on the leading commutator array

The two derivations impose a nonzero polynomial on the row shift. A shortest
annihilating product on any diagonal tail gives a finite set of frequencies.
Deleting one factor gives a nonzero pure mode, even for a repeated root.
-/

namespace Kourovka1490.Spectral
open Polynomial
noncomputable section

abbrev Array2 := ℕ → ℕ → ℂ

def Step (c : Array2) : Prop :=
  ∀ i j, c i j = c (i + 1) j + c i (j + 1)

def Higher (c : Array2) (k : ℕ) : Prop :=
  ∀ i j, c i j = c (i + k) j + c i (j + k)

def Alternating (c : Array2) : Prop := ∀ i j, c j i = -c i j

def Persistent (c : Array2) : Prop := ∀ n : ℕ, ∃ i j, c (i + n) (j + n) ≠ 0

def tail (n : ℕ) (c : Array2) : Array2 := fun i j => c (i+n) (j+n)

def diff (a : ℂ) (c : Array2) : Array2 := fun i j => c (i+1) j - a * c i j

def filt : List ℂ → Array2 → Array2
  | [], c => c
  | a :: l, c => diff a (filt l c)

theorem Step.tail {c : Array2} (h : Step c) (n : ℕ) : Step (tail n c) := by
  intro i j
  simpa [Spectral.tail, Nat.add_right_comm] using h (i+n) (j+n)

theorem Alternating.tail {c : Array2} (h : Alternating c) (n : ℕ) :
    Alternating (tail n c) := fun i j => h (i+n) (j+n)

theorem Step.diff {c : Array2} (h : Step c) (a : ℂ) : Step (diff a c) := by
  intro i j
  simp only [Spectral.diff]
  linear_combination h (i+1) j - a * h i j

theorem Step.filt {c : Array2} (h : Step c) (l : List ℂ) : Step (filt l c) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih.diff a

theorem filt_perm {l m : List ℂ} (h : l.Perm m) (c : Array2) : filt l c = filt m c := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [filt, ih]
  | swap a b l => funext i j; simp only [filt, diff]; ring
  | trans h h' ih ih' => exact ih.trans ih'

theorem filt_append (l m : List ℂ) (c : Array2) : filt (l ++ m) c = filt l (filt m c) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [filt, ih]

theorem filt_comm (l m : List ℂ) (c : Array2) : filt l (filt m c) = filt m (filt l c) := by
  rw [← filt_append, ← filt_append]
  exact filt_perm List.perm_append_comm c

theorem filt_zero (l : List ℂ) : filt l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => funext i j; simp [filt, ih, diff]

theorem filt_tail (l : List ℂ) (c : Array2) (n : ℕ) :
    filt l (tail n c) = tail n (filt l c) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext i j
    simp only [filt, ih, diff, tail, Nat.add_right_comm]

def Mode (a : ℂ) (c : Array2) : Prop :=
  (∀ i j, c (i+1) j = a * c i j) ∧ (∀ i j, c i (j+1) = (1-a) * c i j)

theorem mode_of_diff {a : ℂ} {c : Array2} (h : Step c) (hd : diff a c = 0) : Mode a c := by
  have hr (i j : ℕ) : c (i+1) j = a * c i j :=
    sub_eq_zero.mp (congrFun (congrFun hd i) j)
  refine ⟨hr, ?_⟩
  intro i j
  linear_combination -(hr i j) - h i j

theorem Mode.formula {c : Array2} {a : ℂ} (h : Mode a c) (i j : ℕ) :
    c i j = a ^ i * (1-a) ^ j * c 0 0 := by
  induction i with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih => rw [h.2, ih, pow_succ]; ring
  | succ i ih => rw [h.1, ih, pow_succ]; ring

theorem Mode.origin {c : Array2} {a : ℂ} (h : Mode a c) (hn : c ≠ 0) : c 0 0 ≠ 0 := by
  intro h0
  apply hn
  funext i j
  rw [h.formula i j, h0, mul_zero]
  rfl

theorem Mode.filterValue {c : Array2} {a : ℂ} (h : Mode a c) (l : List ℂ) (i j : ℕ) :
    filt l c i j = (l.map (fun b => a - b)).prod * c i j := by
  induction l generalizing i with
  | nil => simp [filt]
  | cons b l ih =>
    simp only [filt, diff, ih, h.1, List.map_cons, List.prod_cons]
    ring

theorem Mode.mem_of_killed {c : Array2} {a : ℂ} (h : Mode a c) (hn : c ≠ 0)
    {l : List ℂ} (hl : filt l c = 0) : a ∈ l := by
  have hv := h.filterValue l 0 0
  rw [hl] at hv
  have hz : (l.map (fun b => a - b)).prod = 0 :=
    (mul_eq_zero.mp (show (l.map (fun b => a - b)).prod * c 0 0 = 0 from hv.symm)).resolve_right
      (h.origin hn)
  obtain ⟨b, hb, e⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
  exact (sub_eq_zero.mp e).symm ▸ hb

private def rowShift : Module.End ℂ Array2 where
  toFun c i j := c (i+1) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma rowShift_pow (k : ℕ) (c : Array2) (i j : ℕ) :
    (rowShift ^ k) c i j = c (i+k) j := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change (rowShift ^ k) c (i+1) j = _
    rw [ih, show i+1+k = i+k.succ by omega]

private lemma colShift_pow {c : Array2} (h : Step c) (k i j : ℕ) :
    ((1 - rowShift) ^ k) c i j = c i (j+k) := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change ((1 - rowShift) ^ k) c i j - ((1 - rowShift) ^ k) c (i+1) j = _
    rw [ih, ih]
    exact sub_eq_of_eq_add (h i (j+k) |>.trans (add_comm _ _))

private def charPoly (k : ℕ) : ℂ[X] := X ^ k + (1 - X) ^ k - 1

private lemma charPoly_ne {k : ℕ} (hk : 2 ≤ k) : charPoly k ≠ 0 := by
  intro h
  have e := congrArg (fun p : ℂ[X] => eval 0 (derivative p)) h
  have hk0 : k ≠ 0 := by omega
  have hk1 : k-1 ≠ 0 := by omega
  simp [charPoly, derivative_pow, hk0, hk1] at e

private lemma charPoly_kills {c : Array2} {k : ℕ} (h : Step c) (h' : Higher c k) :
    (aeval rowShift (charPoly k)) c = 0 := by
  simp only [charPoly, map_sub, map_add, map_one, map_pow, aeval_X]
  funext i j
  change (rowShift ^ k) c i j + ((1-rowShift) ^ k) c i j - c i j = 0
  rw [rowShift_pow, colShift_pow h, ← h' i j, sub_self]

private lemma prod_kills (l : List ℂ) (c : Array2) :
    (aeval rowShift (l.map (fun a => X - C a)).prod) c = filt l c := by
  induction l with
  | nil => simp [filt]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    change (aeval rowShift (X - C a)) ((aeval rowShift (l.map (fun b => X - C b)).prod) c) = _
    rw [ih, map_sub, aeval_X, aeval_C]
    rfl

theorem finite_filter {c : Array2} {k : ℕ} (hk : 2 ≤ k) (h : Step c) (h' : Higher c k) :
    ∃ l : List ℂ, filt l c = 0 ∧ ∀ a ∈ l, a ^ k + (1-a) ^ k = 1 := by
  let p := charPoly k
  have hp : p ≠ 0 := charPoly_ne hk
  refine ⟨p.roots.toList, ?_, ?_⟩
  · have hh : (aeval rowShift p) c = 0 := charPoly_kills h h'
    have hfac : p = C p.leadingCoeff * (p.roots.toList.map (fun a => X - C a)).prod := by
      simpa [← Multiset.prod_toList] using (IsAlgClosed.splits p).eq_prod_roots
    rw [hfac, map_mul, aeval_C] at hh
    change p.leadingCoeff • ((aeval rowShift (p.roots.toList.map (fun a => X - C a)).prod) c) = 0 at hh
    rw [prod_kills] at hh
    exact (smul_eq_zero.mp hh).resolve_left (leadingCoeff_ne_zero.mpr hp)
  · intro a ha
    have e := (mem_roots hp).mp (Multiset.mem_toList.mp ha)
    simpa [IsRoot, p, charPoly, sub_eq_zero] using e


/-- Minimize the number of linear factors over *all* diagonal tails. This
discards zero frequencies and any contribution confined to a finite strip. -/
def Shortest (l : List ℂ) (c : Array2) : Prop :=
  filt l c = 0 ∧ ∀ m : List ℂ, m.length < l.length → ∀ n, filt m (tail n c) ≠ 0

theorem exists_shortest {c : Array2} {l : List ℂ} (h : filt l c = 0) :
    ∃ t : ℕ, ∃ m : List ℂ, Shortest m (tail t c) := by
  classical
  let P (w : ℕ) := ∃ n : ℕ, ∃ u : List ℂ, u.length = w ∧ filt u (tail n c) = 0
  have hex : ∃ w, P w := ⟨l.length, 0, l, rfl, h⟩
  obtain ⟨t, m, hlen, hk⟩ := Nat.find_spec hex
  refine ⟨t, m, hk, ?_⟩
  intro u hu n hkill
  rw [hlen] at hu
  apply Nat.find_min hex hu
  have htail : tail n (tail t c) = tail (n+t) c := by
    funext i j
    simp only [tail, Nat.add_assoc]
  rw [htail] at hkill
  exact ⟨n+t, u, rfl, hkill⟩

private lemma factor_out {l : List ℂ} {a : ℂ} (ha : a ∈ l) : ∃ m, l.Perm (a :: m) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨l, .refl _⟩
    obtain ⟨m, hm⟩ := ih ha
    exact ⟨b :: m, (hm.cons b).trans (.swap _ _ _)⟩

theorem Shortest.extract {c : Array2} {l : List ℂ} (h : Shortest l c)
    (hc : Step c) {a : ℂ} (ha : a ∈ l) :
    ∃ m, Mode a (filt m c) ∧ filt m c ≠ 0 ∧ a ≠ 0 := by
  obtain ⟨m, hm⟩ := factor_out ha
  have hlt : m.length < l.length := by rw [hm.length_eq]; simp
  have hmode : Mode a (filt m c) :=
    mode_of_diff (hc.filt m) ((filt_perm hm c).symm.trans h.1)
  refine ⟨m, hmode, h.2 m hlt 0, ?_⟩
  intro ha0
  apply h.2 m hlt 1
  rw [filt_tail]
  funext i j
  simp [tail, hmode.1 i (j+1), ha0]

theorem Shortest.subset {c : Array2} {l p : List ℂ} (h : Shortest l c)
    (hc : Step c) (hp : filt p c = 0) {a : ℂ} (ha : a ∈ l) : a ∈ p := by
  obtain ⟨m, hmode, hn, _⟩ := h.extract hc ha
  apply hmode.mem_of_killed hn
  rw [filt_comm, hp, filt_zero]

private lemma filt_flip {c : Array2} (hc : Step c) (ha : Alternating c)
    (l : List ℂ) (i j : ℕ) :
    filt (l.map (fun b => 1-b)) c i j = - (-1 : ℂ) ^ l.length * filt l c j i := by
  induction l generalizing i j with
  | nil => simpa [filt] using ha j i
  | cons a l ih =>
    have hcol : filt l c j (i+1) = filt l c j i - filt l c (j+1) i := by
      linear_combination -(hc.filt l j i)
    simp only [List.map_cons, List.length_cons, filt, diff, ih, hcol, pow_succ]
    ring

theorem Shortest.flip {c : Array2} {l : List ℂ} (h : Shortest l c)
    (hc : Step c) (ha : Alternating c) {a : ℂ} (hm : a ∈ l) : 1-a ∈ l := by
  have hk : filt (l.map (fun b => 1-b)) c = 0 := by
    funext i j
    simp [filt_flip hc ha, h.1]
  obtain ⟨b, hb, e⟩ := List.mem_map.mp (h.subset hc hk hm)
  rwa [← e, sub_sub_cancel]

/-- A finite, nonempty spectrum on a tail, with one pure mode accessible for
every frequency by applying further linear factors. -/
structure Support (l : List ℂ) (c : Array2) (k : ℕ) : Prop where
  step : Step c
  shortest : Shortest l c
  inhabited : ∃ a, a ∈ l
  flip : ∀ a ∈ l, 1-a ∈ l
  power : ∀ a ∈ l, a ^ k + (1-a) ^ k = 1

theorem support_of_persistent {c : Array2} {k : ℕ} (hk : 2 ≤ k) (h : Step c)
    (hh : Higher c k) (ha : Alternating c) (hp : Persistent c) :
    ∃ t : ℕ, ∃ l : List ℂ, Support l (tail t c) k := by
  obtain ⟨p, hkill, hpow⟩ := finite_filter hk h hh
  obtain ⟨t, l, hs⟩ := exists_shortest hkill
  have hc := h.tail t
  refine ⟨t, l, hc, hs, ?_, fun _ hmem => hs.flip hc (ha.tail t) hmem, ?_⟩
  · cases l with
    | nil =>
      obtain ⟨i, j, hn⟩ := hp t
      exact False.elim (hn (congrFun (congrFun hs.1 i) j))
    | cons a l => exact ⟨a, .head _⟩
  · have hpt : filt p (tail t c) = 0 := by
      rw [filt_tail, hkill]
      rfl
    exact fun a ha => hpow a (hs.subset hc hpt ha)

end
end Kourovka1490.Spectral
