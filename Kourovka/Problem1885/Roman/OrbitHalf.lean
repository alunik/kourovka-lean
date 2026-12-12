import Roman.OrbitBase
import Roman.OrbitAP

/-! A failed one-sided recurrence isolates the half-orbit by an intersection. -/

open scoped Pointwise
namespace Roman.Orbit

variable {G : Type*} [Group G] {a t : G}

def pos (a t : G) : Subgroup G :=
  Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ t^n * a * (t^n)⁻¹ = x}

theorem pos_mem (a t : G) (i : ℤ) (hi : 0 < i) : sh a t i ∈ pos a t := by
  apply Subgroup.subset_closure
  refine ⟨i.toNat, by omega, ?_⟩
  simp only [sh, ← zpow_natCast, Int.toNat_of_nonneg hi.le]

private theorem match_height (h : Free a t) (hn : a ∉ pos a t)
    {i j : ℕ} {k l : ℤ} (hk : k ≤ i) (hl : l ≤ j)
    (he : sh a t i * t^k = a⁻¹ * (sh a t j * t^l) * a) : k = 0 := by
  have he' : sh a t i * t^k = (a⁻¹ * (sh a t j * sh a t l)) * t^l := by
    rw [he]
    unfold sh
    group
  have hm : a⁻¹ * (sh a t j * sh a t l) ∈ A a t :=
    (A a t).mul_mem ((A a t).inv_mem (a_mem _ _)) ((A a t).mul_mem (sh_mem _ _ _) (sh_mem _ _ _))
  obtain ⟨rfl, hrel⟩ := h.compare (sh_mem a t i) hm he'
  have hr : a * sh a t i = sh a t j * sh a t k := by rw [hrel, mul_inv_cancel_left]
  rcases lt_trichotomy k 0 with hneg | hzero | hpos
  · exfalso
    apply hn
    have heq := congrArg (MulAut.conj (t^(-k))) hr
    rw [map_mul, map_mul, sh_add, sh_add, sh_add, neg_add_cancel, sh_zero] at heq
    change sh a t (-k) * _ = _ * a at heq
    have hx := (pos a t).mul_mem (pos_mem a t (-k) (by omega))
      (pos_mem a t (-k + i) (by omega))
    rw [heq] at hx
    exact ((pos a t).mul_mem_cancel_left (pos_mem a t (-k + j) (by omega))).mp hx
  · exact hzero
  · exfalso
    apply hn
    have hx := (pos a t).mul_mem (pos_mem a t j (by omega)) (pos_mem a t k hpos)
    rw [← hr] at hx
    exact ((pos a t).mul_mem_cancel_right (pos_mem a t i (by omega))).mp hx

private theorem isolate (ic : IC G) (h : Free a t) (hn : a ∉ pos a t) :
    RatSet (orbit a t) := by
  have he : orbit a t = S a t ∩ ({a⁻¹} * S a t * {a}) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hc := h.cmt (a_mem a t) (orbit_le a t hx)
      refine ⟨orbit_S a t hx, _, ⟨a⁻¹, rfl, x, orbit_S a t hx, rfl⟩, a, rfl, ?_⟩
      change a⁻¹ * x * a = x
      rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
    · rintro x ⟨hx, _, ⟨_, rfl, y, hy, rfl⟩, _, rfl, he⟩
      obtain ⟨i, k, hk, hi⟩ := S_shape hx
      obtain ⟨j, l, hl, hj⟩ := S_shape hy
      have h0 := match_height h hn hk hl (by rw [hi, hj]; exact he.symm)
      exact ⟨i, by simpa [h0] using hi⟩
  rw [he]
  exact ic (rat_S _ _) (((RatSet.singleton _).mul (rat_S _ _)).mul (RatSet.singleton _))

private theorem ap_forces_pos (x d : G) (hd : Function.Injective (fun n : ℕ => d ^ n))
    (hP : ∀ n : ℕ, x * d ^ n ∈ orbit a t) : a ∈ pos a t := by
  classical
  choose f hf using (show ∀ n : ℕ, ∃ k : ℕ, sh a t k = x * d^n from hP)
  have hfi : Function.Injective f := by
    intro i j he
    apply hd
    apply mul_left_cancel (a := x)
    rw [← hf i, ← hf j, he]
  have ne : ∃ i, i ∈ Set.range f := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec ne
  let g := MulAut.conj (t^(-(f k : ℤ)))
  have hp (n : ℕ) (hn : k < n) : g (x * d^n) ∈ pos a t := by
    have hle : f k ≤ f n := hk ▸ Nat.find_min' ne (show f n ∈ Set.range f from ⟨n, rfl⟩)
    have hne := hfi.ne hn.ne
    rw [← hf]
    unfold g
    rw [sh_add]
    exact pos_mem _ _ _ (by omega)
  have hz : g (x * d^k) = a := by
    rw [← hf]
    unfold g
    rw [sh_add, neg_add_cancel, sh_zero]
  have he : x * d^k = (x * d^(k+1)) * (x * d^(k+2))⁻¹ * (x * d^(k+1)) := by
    simp only [pow_succ]
    group
  nth_rw 2 [← hz]
  rw [he, map_mul, map_mul, map_inv]
  exact (pos a t).mul_mem ((pos a t).mul_mem (hp (k+1) (by omega))
    ((pos a t).inv_mem (hp (k+2) (by omega)))) (hp (k+1) (by omega))

theorem Free.pos_mem (h : Free a t) (ic : IC G) : a ∈ pos a t := by
  by_contra hn
  obtain ⟨x, d, hd, hP⟩ := rat_ap (isolate ic h hn) h.infinite
    (fun _ hx _ hy => h.cmt (orbit_le a t hx) (orbit_le a t hy))
  exact hn (ap_forces_pos x d hd hP)

theorem Free.fg (h : Free a t) (ic : IC G) : (A a t).FG :=
  orbit_fg a t (h.pos_mem ic) (h.rev.pos_mem ic)

end Roman.Orbit
