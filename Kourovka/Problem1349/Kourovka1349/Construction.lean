import Kourovka1349.Germ
import Kourovka1349.Patch

/-!
At stage n we flip selected colors near points of H(n+1) outside H(n).
We retain both the old colors on H(n) and all comparisons between
translates of the old colors by two elements of H(n).
-/

open Set Filter Topology
open scoped Classical

namespace Kourovka1349
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private def Step (H K : Subgroup G) (c c' : G → Bool) : Prop :=
  (∀ x ∈ H, c' x = c x) ∧
  (∀ a ∈ H, ∀ b ∈ H, ∀ y : G, c' (a * y) ≠ c' (b * y) ↔ c (a * y) ≠ c (b * y)) ∧
  (∀ a ∈ K, a ∉ H → ∀ b ∈ H, ∀ W ∈ 𝓝 (1 : G), ∃ y ∈ W, c' (a * y) ≠ c' (b * y))

private theorem xor_cancel (a b t : Bool) : (a ^^ t) ≠ (b ^^ t) ↔ a ≠ b := by
  cases a <;> cases b <;> cases t <;> decide

private theorem xor_ne (a b t : Bool) (ht : t ≠ (a ^^ b)) : (a ^^ t) ≠ (b ^^ false) := by
  revert ht
  cases a <;> cases b <;> cases t <;> decide

private theorem other_true (a b : Bool) (hab : a ≠ b) (ha : a ≠ true) : b = true := by
  revert hab ha
  cases a <;> cases b <;> decide

private theorem nextColor
    (h : {p : Ultrafilter G | (p : Filter G) ≤ Filter.cofinite ∧
      (p : Filter G) ≤ 𝓝 (1 : G)}.Infinite)
    (H K : Subgroup G) (hHK : H ≤ K) (hK : (K : Set G).Finite)
    (c : G → Bool) : ∃ c', Step H K c c' := by
  let test (z : G × G) (y : G) := c (z.1 * y) ^^ c (z.2 * y)
  obtain ⟨f, hf⟩ := exists_test h _ ((hK.prod hK).image test)
  obtain ⟨d, hd, hdinv, U, hU, hdU⟩ := exists_patch H K hHK hK f
  refine ⟨fun x => c x ^^ d x, ?_, ?_, ?_⟩
  · intro x hx
    simp [hd x hx]
  · intro a ha b hb y
    change ((c (a*y) ^^ d (a*y)) ≠ (c (b*y) ^^ d (b*y))) ↔ c (a*y) ≠ c (b*y)
    rw [hdinv a ha, hdinv b hb]
    exact xor_cancel _ _ _
  · intro a ha han b hb W hW
    obtain ⟨y, hy, hne⟩ := hf _ ⟨(a,b), ⟨ha,hHK hb⟩, rfl⟩ _ (inter_mem hW hU)
    refine ⟨y, hy.1, ?_⟩
    change (c (a*y) ^^ d (a*y)) ≠ (c (b*y) ^^ d (b*y))
    rw [hdU a ha y hy.2, hdU b (hHK hb) y hy.2, if_neg han, if_pos hb]
    exact xor_ne _ _ _ hne

omit [T2Space G] in
private theorem near_mul {O : Set G} (ho : IsOpen O) {a : G} (ha : a ∈ O) :
    {y : G | a * y ∈ O} ∈ 𝓝 (1 : G) := by
  have hc : Continuous (fun y : G => a * y) := continuous_const.mul continuous_id
  exact (ho.preimage hc).mem_nhds (show a * (1 : G) ∈ O by simpa using ha)

/-- Finite levels suffice. No normality or metrizability is required. -/
theorem resolve_chain
    (h : {p : Ultrafilter G | (p : Filter G) ≤ Filter.cofinite ∧
      (p : Filter G) ≤ 𝓝 (1 : G)}.Infinite)
    (H : ℕ → Subgroup G) (hm : Monotone H)
    (hf : ∀ n, (H n : Set G).Finite) (hc : ∀ x : G, ∃ n, x ∈ H n) :
    ∃ S : Set G, Dense S ∧ Dense Sᶜ := by
  classical
  choose advance hn using fun (n : ℕ) (c : G → Bool) =>
    nextColor h (H n) (H (n+1)) (hm (Nat.le_succ n)) (hf (n+1)) c
  let c : ℕ → G → Bool := Nat.rec (motive := fun _ => G → Bool) (fun _ => false) advance
  have hs (n : ℕ) : Step (H n) (H (n+1)) (c n) (c (n+1)) := hn n (c n)
  have stable {n m : ℕ} (le : n ≤ m) (x : G) (hx : x ∈ H n) : c m x = c n x := by
    induction m, le using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ((hs k).1 x (hm hk hx)).trans ih
  let r (x : G) := Nat.find (hc x)
  have hr (x : G) : x ∈ H (r x) := Nat.find_spec (hc x)
  let col (x : G) := c (r x) x
  have finalAt {x : G} {n : ℕ} (hx : x ∈ H n) : col x = c n x :=
    (stable (Nat.find_min' (hc x) hx) x (hr x)).symm
  have preserve {n : ℕ} {a b : G} (ha : a ∈ H n) (hb : b ∈ H n) (y : G)
      (hne : c n (a*y) ≠ c n (b*y)) : col (a*y) ≠ col (b*y) := by
    have aux (m : ℕ) (le : n ≤ m) : c m (a*y) ≠ c m (b*y) := by
      induction m, le using Nat.le_induction with
      | base => exact hne
      | succ k hk ih => exact ((hs k).2.1 a (hm hk ha) b (hm hk hb) y).mpr ih
    let m := max n (max (r (a*y)) (r (b*y)))
    have ham : r (a*y) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hbm : r (b*y) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [finalAt (hm ham (hr _)), finalAt (hm hbm (hr _))]
    exact aux m (le_max_left _ _)
  have split (O : Set G) (ho : IsOpen O) (hne : O.Nonempty) :
      ∃ x ∈ O, ∃ z ∈ O, col x ≠ col z := by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨p, hp⟩ := h.nonempty
    have hfin : {y : G | b * y ∈ H (r b)}.Finite :=
      (hf (r b)).preimage (show Set.InjOn (fun y => b * y) _ from
        fun _ _ _ _ hxy => mul_left_cancel hxy)
    have hget := inter_mem (hp.2 (near_mul ho hb)) (hp.1 hfin.compl_mem_cofinite)
    obtain ⟨z, hz, hnz⟩ := Filter.nonempty_of_mem hget
    let a := b * z
    have ha : a ∈ O := hz
    have hlt : r b < r a := lt_of_not_ge fun he => hnz (hm he (hr a))
    have hra : r a ≠ 0 := by omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hra
    have haK : a ∈ H (n+1) := by simpa only [hn, Nat.succ_eq_add_one] using hr a
    have haH : a ∉ H n := fun hmem => by
      have hle : r a ≤ n := Nat.find_min' (hc a) hmem
      omega
    have hbH : b ∈ H n := hm (show r b ≤ n by omega) (hr b)
    obtain ⟨y, hy, hd⟩ := (hs n).2.2 a haK haH b hbH _
      (inter_mem (near_mul ho ha) (near_mul ho hb))
    exact ⟨a*y, hy.1, b*y, hy.2, preserve haK (hm (Nat.le_succ n) hbH) y hd⟩
  refine ⟨{x | col x = true}, dense_iff_inter_open.mpr ?_, dense_iff_inter_open.mpr ?_⟩
  · intro O ho hne
    obtain ⟨x,hx,z,hz,hxz⟩ := split O ho hne
    by_cases htx : col x = true
    · exact ⟨x,hx,htx⟩
    · exact ⟨z,hz,other_true _ _ hxz htx⟩
  · intro O ho hne
    obtain ⟨x,hx,z,hz,hxz⟩ := split O ho hne
    by_cases htx : col x = true
    · exact ⟨z,hz,show col z ≠ true from fun htz => hxz (htx.trans htz.symm)⟩
    · exact ⟨x,hx,htx⟩

end Kourovka1349
