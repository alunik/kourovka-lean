import K544.Common

/-! The cutoff for the iterated commutators, and the resulting separating laws. -/
namespace K544
namespace Differences

variable {k n : ℕ}

theorem card_D (k : ℕ) : Fintype.card (D k) = 2 ^ (4*k) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add]
  congr 1
  omega

theorem twice (x : D k) : x + x = 0 := by
  ext <;> exact CharTwo.add_self_eq_zero _

def delta (f : D k → ZMod 2) (v : D k) (x : D k) := f x + f (x+v)

/-- After n differences any surviving function has at least 2^n periods. -/
def Periods (n : ℕ) (f : D k → ZMod 2) : Prop :=
  f ≠ 0 → ∃ s : Finset (D k), s.card = 2^n ∧ ∀ a ∈ s, ∀ x, f (x+a) = f x

theorem periods_zero (f : D k → ZMod 2) : Periods 0 f := by
  intro _
  exact ⟨{0}, by simp, by simp⟩

theorem periods_step {f : D k → ZMod 2} (hf : Periods n f) (v : D k) :
    Periods (n+1) (delta f v) := by
  intro hn
  obtain ⟨s,hcard,hs⟩ := hf (by
    rintro rfl
    exact hn (by funext x; simp [delta]))
  -- If two periods differ by v then v was itself a period, so the difference vanishes.
  have hd : Disjoint s (s.image (· + v)) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha ha'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
    apply hn
    funext x
    have hv : f (x+v) = f x := by
      rw [← hs b hb (x+v), add_assoc, add_comm v b, hs _ ha]
    exact (congrArg (f x + ·) hv).trans (CharTwo.add_self_eq_zero _)
  have hold : ∀ a ∈ s, ∀ x, delta f v (x+a) = delta f v x := by
    intro a ha x
    unfold delta
    rw [hs a ha x, add_right_comm x a v, hs a ha (x+v)]
  have hnew : ∀ x, delta f v (x+v) = delta f v x := by
    intro x
    unfold delta
    rw [add_assoc, twice, add_zero, add_comm]
  refine ⟨s ∪ s.image (· + v), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), hcard,
      pow_succ, mul_two]
  · intro a ha x
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hold a ha x
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      rw [← add_assoc, hnew, hold b hb]

theorem periods_limit {f : D k → ZMod 2} (hf : Periods n f) (hn : 4*k < n) :
    f = 0 := by
  by_contra h
  obtain ⟨s,hs,_⟩ := hf h
  have hle := s.card_le_univ
  rw [hs, card_D] at hle
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hn).not_ge hle

/-- For the opposite direction keep the value at zero and bound the support above.
Starting with a point mass we can always choose the next shift outside its support. -/
def Sparse (n : ℕ) (f : D k → ZMod 2) : Prop :=
  f 0 = 1 ∧ ∃ s : Finset (D k), s.card ≤ 2^n ∧ ∀ x ∉ s, f x = 0

theorem sparse_step {f : D k → ZMod 2} (hf : Sparse n f) (hn : n < 4*k) :
    ∃ v, Sparse (n+1) (delta f v) := by
  obtain ⟨h0,s,hcard,hs⟩ := hf
  have hv : ∃ v, v ∉ s := by
    by_contra! h
    have hsize : Fintype.card (D k) ≤ s.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (fun x _ => h x)
    rw [card_D] at hsize
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hn).not_ge (hsize.trans hcard)
  obtain ⟨v,hv⟩ := hv
  refine ⟨v, by simp [delta, h0, hs v hv], s ∪ s.image (· + v), ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hcard
      (Finset.card_image_le.trans hcard))
  · intro x hx
    have hx₁ : x ∉ s := fun h => hx (Finset.mem_union_left _ h)
    have hx₂ : x + v ∉ s := fun h => hx (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x+v,h,by rw [add_assoc, twice, add_zero]⟩))
    simp [delta, hs x hx₁, hs _ hx₂]

variable {H K : Type} [Group H] [Group K]

/-- Allow prefixes of arbitrary length, so the first two brackets can be treated separately. -/
def chain (m : ℕ) (b : K) (g : ℕ → K) : K :=
  (List.range m).foldl (fun a i => cmt a (g i)) b

theorem chain_succ (m : ℕ) (b : K) (g : ℕ → K) :
    chain (m+1) b g = cmt (chain m b g) (g m) := by
  simp [chain, List.range_succ, List.foldl_append]

theorem chain_congr (m : ℕ) (b : K) (g g' : ℕ → K) (h : ∀ i < m, g i = g' i) :
    chain m b g = chain m b g' := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chain_succ, chain_succ, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem cmt_of_comm {x y : K} (h : x*y = y*x) : cmt x y = 1 := by
  rw [cmt, h, mul_assoc y x, mul_inv_cancel, mul_one, mul_inv_cancel]

variable {A : Actor k H} (L : Layer A K)

theorem kernel_step {b : K} (hb : L.p b = 1) (a : K) : L.p (cmt b a) = 1 := by
  rw [map_cmt, hb]
  simp [cmt]

theorem chain_bound (m : ℕ) (t : K) (g : ℕ → K) :
    L.p (chain (m+2) t g) = 1 ∧ Periods m (L.R (chain (m+2) t g)) := by
  induction m with
  | zero =>
    refine ⟨?_, periods_zero _⟩
    change L.p (cmt (cmt t (g 0)) (g 1)) = 1
    rw [map_cmt, map_cmt]
    apply cmt_of_comm
    apply A.cent
    rw [map_cmt]
    exact cmt_of_comm (mul_comm _ _)
  | succ m ih =>
    rw [show m.succ + 2 = (m+2)+1 by rfl, chain_succ]
    refine ⟨kernel_step L ih.1 _, ?_⟩
    rw [show L.R (cmt (chain (m+2) t g) (g (m+2))) =
      delta (L.R (chain (m+2) t g)) (A.π (L.p (g (m+2)))).toAdd from
        funext (L.diff _ _ ih.1)]
    exact periods_step ih.2 _

theorem bc_bound (hn : 0 < n) (t : K) (g : ℕ → K) :
    L.p (bc n t g) = 1 ∧ Periods (4*n-2) (L.R (bc n t g)) := by
  have h := chain_bound L (4*n-2) t g
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 4*n)] at h
  exact h

theorem chain_sparse (m : ℕ) (hm : m ≤ 4*k) :
    ∃ (b : K) (g : ℕ → K), L.p (chain m b g) = 1 ∧ Sparse m (L.R (chain m b g)) := by
  induction m with
  | zero =>
    obtain ⟨b,hb,hr⟩ := L.lamp
    refine ⟨b,fun _ => 1,hb,?_⟩
    change Sparse 0 (L.R b)
    refine ⟨by simp [hr],{0}, by simp, ?_⟩
    intro x hx
    simpa [show x ≠ 0 by simpa using hx] using hr x
  | succ m ih =>
    obtain ⟨b,g,hb,hs⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := sparse_step hs (by omega)
    obtain ⟨u,hu⟩ := A.onto (Multiplicative.ofAdd v)
    obtain ⟨a,ha⟩ := L.onto u
    let g' : ℕ → K := fun i => if i = m then a else g i
    have hold : chain m b g' = chain m b g :=
      chain_congr _ _ _ _ (fun i hi => ite_eq_right (ne_of_lt hi))
    refine ⟨b,g',?_⟩
    rw [chain_succ, hold, show g' m = a by simp [g']]
    refine ⟨kernel_step L hb a, ?_⟩
    have hd : L.R (cmt (chain m b g) a) =
        delta (L.R (chain m b g)) (A.π (L.p a)).toAdd := funext (L.diff _ _ hb)
    rw [hd,ha,hu]
    exact hv

theorem mark_test (hn : 0 < n) (t : K) (g r s : ℕ → K) :
    mark n t g r s ≠ 1 ↔ L.p (pc n r s) = A.d ∧ L.R (bc n t g) ≠ 0 := by
  apply L.test _ _ (bc_bound L hn t g).1
  rw [map_pc, map_pc, pc]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact cmt_of_comm (mul_comm _ _)

theorem conjugate_kernel {b : K} (h : L.p b = 1) (a : K) :
    L.p (a*b*a⁻¹) = 1 := by simp [h]

theorem lift_full : ∃ r s : ℕ → K, L.p (pc k r s) = A.d := by
  obtain ⟨r,s,h⟩ := A.full
  choose r' hr using fun i => L.onto (r i)
  choose s' hs using fun i => L.onto (s i)
  refine ⟨r', s', ?_⟩
  rw [map_pc, show L.p ∘ r' = r from funext hr, show L.p ∘ s' = s from funext hs]
  exact h

end Differences

open Differences in
theorem getDetect {k : ℕ} (hk : 0 < k) {H K : Type} [Group H] [Group K]
    (A : Actor k H) (L : Layer A K) : Detect k K where
  exp := L.exp
  sq := by
    rintro i _ hi ⟨t,g,r,s,rfl⟩
    have hb := (bc_bound L hi t g).1
    exact L.sq _ _ hb (conjugate_kernel L hb _)
  comm := by
    rintro i j _ _ hi hj ⟨t,g,r,s,rfl⟩ ⟨u,g',r',s',rfl⟩
    have hb := (bc_bound L hi t g).1
    have hc := (bc_bound L hj u g').1
    exact L.comm _ _ _ _ hb (conjugate_kernel L hb _) hc (conjugate_kernel L hc _)
  off := by
    rintro i _ hi hik ⟨t,g,r,s,rfl⟩
    by_contra h
    obtain ⟨hp,hr⟩ := (mark_test L hi t g r s).mp h
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [map_pc] at hp
      exact A.short i _ _ hlt hp
    · exact hr (periods_limit (bc_bound L hi t g).2 (by omega))
  on := by
    obtain ⟨t,g,_,hs⟩ := chain_sparse L (4*k) le_rfl
    obtain ⟨r,s,hp⟩ := lift_full L
    refine ⟨mark k t g r s, ⟨t,g,r,s,rfl⟩, (mark_test L hk t g r s).mpr ⟨hp,?_⟩⟩
    intro h
    have hr : L.R (bc k t g) 0 = 1 := hs.1
    rw [h] at hr
    exact zero_ne_one hr

end K544
