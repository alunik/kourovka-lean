import ProdMin.StrongBits
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-!
# Recovering a designated label in a concatenated walk

A reading records two particular entries of the word and a key. Two readings
of the same word agree: use the pair from the longer prefix in the test of
the shorter one. The common key identifies the smaller label and its
occurrence counted from the end. We therefore need no choice of a maximal
prefix and no algorithm for recovering the cut of the word.
-/

noncomputable section
namespace ProdMin.Strong

variable {K A : Type} [LinearOrder K]

/-- Occurrences of a label counted from the right. -/
private def picks (i : K) (s : List (K × A)) : List (K × A) :=
  s.reverse.filter fun x => x.1 == i

private theorem picks_append (i : K) (s t : List (K × A)) :
    picks i (s ++ t) = picks i t ++ picks i s := by
  simp [picks]

private theorem picks_at (i : K) (γ : A) (L P R : List (K × A))
    (hR : ∀ x ∈ R, x.1 ≠ i) :
    (picks i ((L ++ ((i,γ) :: P)) ++ R))[(picks i P).length]? = some (i,γ) := by
  have he : picks i R = [] := by
    simp only [picks, List.filter_eq_nil_iff, List.mem_reverse, beq_iff_eq]
    exact hR
  have hc : picks i ((i,γ) :: P) = picks i P ++ [(i,γ)] := by simp [picks]
  rw [picks_append, he, List.nil_append, picks_append, hc, List.append_assoc,
    List.getElem?_append_right le_rfl]
  simp

private structure Reading (b : K ↪ (ℕ → Bool)) (d : K → K → Key)
    (s : List (K × A)) where
  i : K
  j : K
  n : ℕ
  k : ℕ
  val : A
  left : (i,val) ∈ s
  right : (j,val) ∈ s
  lt : i < j
  eq : bits b n i = bits b n j
  rule : ∀ x ∈ s, ∀ y ∈ s, x.1 < y.1 → bits b n x.1 = bits b n y.1 →
    d x.1 y.1 = ⟨n,bits b n i,k⟩ ∧ (bits b n x.1 = bits b n i → x.1 = i)
  atPos : (picks i s)[k]? = some (i,val)

omit [LinearOrder K] in
private theorem key_inj (b : K ↪ (ℕ → Bool)) {i j : K} {n m k l : ℕ}
    (h : (⟨n,bits b n i,k⟩ : Key) = ⟨m,bits b m j,l⟩) :
    bits b n i = bits b n j ∧ k = l := by
  have he : n = m := congrArg Sigma.fst h
  subst m
  exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)

variable {b : K ↪ (ℕ → Bool)} {d : K → K → Key} {s : List (K × A)}

private theorem Reading.agree_of_le (p q : Reading b d s) (h : p.n ≤ q.n) :
    p.val = q.val := by
  have hp := p.rule _ q.left _ q.right q.lt (bits_mono b h q.eq)
  have hq := q.rule _ q.left _ q.right q.lt q.eq
  obtain ⟨hb,hk⟩ := key_inj b (hp.1.symm.trans hq.1)
  have hi : q.i = p.i := hp.2 hb.symm
  have hpos := q.atPos
  rw [hi, ← hk] at hpos
  exact congrArg Prod.snd (Option.some.inj (p.atPos.symm.trans hpos))

private theorem Reading.agree (p q : Reading b d s) : p.val = q.val := by
  rcases le_total p.n q.n with h | h
  · exact p.agree_of_le q h
  · exact (q.agree_of_le p h).symm

private def readWord [Nonempty A] (b : K ↪ (ℕ → Bool)) (d : K → K → Key)
    (s : List (K × A)) : A := by
  classical
  exact if h : Nonempty (Reading b d s) then (Classical.choice h).val else Classical.arbitrary A

private theorem Reading.read [Nonempty A] (p : Reading b d s) : readWord b d s = p.val := by
  unfold readWord
  rw [dite_eq_left (show Nonempty (Reading b d s) from ⟨p⟩)]
  exact Reading.agree _ _

theorem decode {K A : Type} [LinearOrder K] [Nonempty K] [Nonempty A]
    (b : K ↪ (ℕ → Bool)) (d : K → K → Key) (hd : Diag b d) :
    ∃ c : List (K × A) → A, ∀ (m : ℕ) (γ : A) (U V : K → Fin m → List (K × A))
      (P : K → List (K × A)),
    (∀ i u, ∃ L, U i u = L ++ ((i,γ) :: P i)) → (∀ i u, (i,γ) ∈ V i u) →
    ∃ i j, i < j ∧ ∀ u v, c (U i v ++ V j u) = γ := by
  refine ⟨readWord b d, ?_⟩
  intro m γ U V P hU hV
  let T : K → Finset K := fun i => insert i
    (Finset.univ.biUnion fun u => ((U i u ++ V i u).map Prod.fst).toFinset)
  have self (i : K) : i ∈ T i := Finset.mem_insert_self _ _
  have mem (i : K) (u : Fin m) (x : K × A) (h : x ∈ U i u ∨ x ∈ V i u) : x.1 ∈ T i := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨u,Finset.mem_univ _,?_⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_append.mpr h,rfl⟩)
  let k (i : K) := (picks i (P i)).length
  obtain ⟨i,j,n,hlt,heq,hsi,hsj,cross⟩ := hd T k self
  refine ⟨i,j,hlt,?_⟩
  intro u v
  have cov (x : K × A) (hx : x ∈ U i v ++ V j u) : x.1 ∈ T i ∨ x.1 ∈ T j := by
    rcases List.mem_append.mp hx with h | h
    · exact Or.inl (mem i v x (Or.inl h))
    · exact Or.inr (mem j u x (Or.inr h))
  obtain ⟨L,hL⟩ := hU i v
  have avoid (x : K × A) (hx : x ∈ V j u) : x.1 ≠ i := by
    intro he
    have hxj := mem j u x (Or.inr hx)
    rw [he] at hxj
    exact hlt.ne (hsj i hxj j (self j) heq)
  let p : Reading b d (U i v ++ V j u) :=
    { i := i, j := j, n := n, k := k i, val := γ
      left := List.mem_append.mpr (Or.inl (by rw [hL]; simp))
      right := List.mem_append.mpr (Or.inr (hV j u))
      lt := hlt
      eq := heq
      rule := by
        intro x hx y hy hxy hbits
        rcases cov x hx with hxi | hxj <;> rcases cov y hy with hyi | hyj
        · exact (hxy.ne (hsi _ hxi _ hyi hbits)).elim
        · exact ⟨(cross _ hxi _ hyj hxy.ne hbits).2, fun hb => hsi _ hxi i (self i) hb⟩
        · exact (hxy.not_gt (cross _ hyi _ hxj hxy.ne' hbits.symm).1).elim
        · exact (hxy.ne (hsj _ hxj _ hyj hbits)).elim
      atPos := by
        rw [hL]
        exact picks_at i γ L (P i) (V j u) avoid }
  exact p.read

end ProdMin.Strong
