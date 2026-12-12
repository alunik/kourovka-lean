import K1537.Base

/-! Local nilpotence of commutator operators on abelian normal sections. -/

namespace K1537.SolAux

open Subgroup Function
variable {G : Type*} [Group G]

/-- Right conjugation. -/
def act (g x : G) := g⁻¹ * x * g

/-- Difference operator, with the operator argument first. -/
def diff (g x : G) := br x g

/-- Only pairs consisting of a generator and one of its conjugates are needed. -/
def Good (S : Set G) : Prop :=
  ∀ s ∈ S, ∀ h : G, ∃ n : ℕ, (diff s)^[n] (act h s) = 1

def Ab (A : Subgroup G) : Prop := ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

theorem diff_eq (g x : G) : diff g x = x⁻¹ * act g x := by
  simp [diff, br, act, mul_assoc]

theorem diff_one (g : G) : diff g 1 = 1 := by simp [diff, br]

theorem act_mul (g x y : G) : act g (x * y) = act g x * act g y := by
  unfold act
  group

theorem act_inv (g x : G) : act g x⁻¹ = (act g x)⁻¹ := by
  unfold act
  group

theorem act_comp (g h x : G) : act h (act g x) = act (g * h) x := by
  unfold act
  group

theorem act_fix {x g : G} : act g x = x ↔ x * g = g * x := by
  rw [act, mul_assoc, inv_mul_eq_iff_eq_mul]

theorem diff_fix {x g : G} : diff g x = 1 ↔ x * g = g * x := by
  rw [diff_eq, inv_mul_eq_one, eq_comm, act_fix]

theorem act_mem {A : Subgroup G} [hA : A.Normal] (g : G) {x : G} (hx : x ∈ A) :
    act g x ∈ A := hA.conj_mem' x hx g

theorem diff_mem {A : Subgroup G} [A.Normal] (g : G) {x : G} (hx : x ∈ A) :
    diff g x ∈ A := by
  rw [diff_eq]
  exact A.mul_mem (A.inv_mem hx) (act_mem g hx)

theorem iter_mem {A : Subgroup G} [A.Normal] (g : G) {x : G} (hx : x ∈ A) (n : ℕ) :
    (diff g)^[n] x ∈ A := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact diff_mem g ih

theorem diff_inv {A : Subgroup G} [A.Normal] (hA : Ab A) (g : G) {x : G} (hx : x ∈ A) :
    diff g x⁻¹ = (diff g x)⁻¹ := by
  rw [diff_eq, inv_inv, act_inv, diff_eq, mul_inv_rev, inv_inv]
  exact hA x hx _ (A.inv_mem (act_mem g hx))

theorem iter_inv {A : Subgroup G} [A.Normal] (hA : Ab A) (g : G) {x : G} (hx : x ∈ A)
    (n : ℕ) : (diff g)^[n] x⁻¹ = ((diff g)^[n] x)⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, diff_inv hA g (iter_mem g hx n)]

theorem diff_mul {A : Subgroup G} [A.Normal] (hA : Ab A) (g : G) {x y : G}
    (hx : x ∈ A) (hy : y ∈ A) : diff g (x * y) = diff g x * diff g y := by
  calc
    diff g (x * y) = y⁻¹ * diff g x * y * diff g y := by unfold diff br; group
    _ = _ := by
      rw [hA _ (A.inv_mem hy) _ (diff_mem g hx), mul_assoc (diff g x) y⁻¹ y,
        inv_mul_cancel, mul_one]

theorem diff_conj {A : Subgroup G} [A.Normal] {z s x : G}
    (hz : br s z ∈ centralizer (A : Set G)) (hx : x ∈ A) :
    diff z (act s x) = act s (diff z x) := by
  have h := mem_centralizer_iff.mp hz _ (act_mem (z * s) hx)
  have he : act z (act s x) = act s (act z x) := by
    rw [act_comp, act_comp]
    have hs : z * s * br s z = s * z := by unfold br; group
    simpa only [act_comp, hs] using act_fix.mpr h
  rw [diff_eq, he, diff_eq, act_mul, act_inv]

theorem diff_comm {A : Subgroup G} [A.Normal] (hA : Ab A) {z s x : G}
    (hz : br s z ∈ centralizer (A : Set G)) (hx : x ∈ A) :
    diff z (diff s x) = diff s (diff z x) := by
  rw [diff_eq s x, diff_mul hA z (A.inv_mem hx) (act_mem s hx), diff_inv hA z hx,
    diff_conj hz hx, diff_eq s]

theorem iter_comm {A : Subgroup G} [A.Normal] (hA : Ab A) {z s x : G}
    (hz : br s z ∈ centralizer (A : Set G)) (hx : x ∈ A) (n : ℕ) :
    (diff z)^[n] (diff s x) = diff s ((diff z)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, diff_comm hA hz (iter_mem z hx n)]

/-- An Engel identity between a conjugate of s and s gives an Engel identity
between the conjugator and s on an abelian normal subgroup. -/
theorem local_gen {A : Subgroup G} [A.Normal] (hA : Ab A) {S : Set G} (hg : Good S)
    {s x : G} (hs : s ∈ S) (hx : x ∈ A) : ∃ n : ℕ, (diff s)^[n] x = 1 := by
  obtain ⟨n, hn⟩ := hg s hs x
  have he : diff s (act x s) = (diff s (diff s x))⁻¹ := by
    have ht : act x s = s * (diff s x)⁻¹ := by unfold act diff br; group
    rw [ht, ← diff_inv hA s (diff_mem s hx)]
    unfold diff br
    group
  have ht : (diff s)^[n] (diff s (act x s)) = 1 := by
    rw [← iterate_succ_apply, iterate_succ_apply', hn, diff_one]
  rw [he, iter_inv hA s (diff_mem s (diff_mem s hx)), inv_eq_one] at ht
  exact ⟨n + 2, ht⟩

theorem local_conj {A : Subgroup G} [A.Normal] (hA : Ab A) {S : Set G} (hg : Good S)
    {s x : G} (hs : s ∈ S) (hx : x ∈ A) (u : G) :
    ∃ n : ℕ, (diff (act u s))^[n] x = 1 := by
  obtain ⟨n, hn⟩ := local_gen hA hg hs (act_mem u⁻¹ hx)
  have h : Semiconj (act u) (diff s) (diff (act u s)) := by
    intro a
    unfold act diff br
    group
  refine ⟨n, ?_⟩
  have ht := (h.iterate_right n) (act u⁻¹ x)
  rw [hn, act_comp, inv_mul_cancel] at ht
  simpa [act] using ht.symm

/-- If z = [s,u] acts centrally, then its difference is locally nilpotent.
Induct on a bound for the s-differences of a vector. On the s-fixed
vectors the action of z agrees with the action of the conjugate of s. -/
theorem local_step {A : Subgroup G} [A.Normal] (hA : Ab A) {S : Set G} (hg : Good S)
    {s x u : G} (hs : s ∈ S) (hx : x ∈ A)
    (hz : br s (br s u) ∈ centralizer (A : Set G)) :
    ∃ n : ℕ, (diff (br s u))^[n] x = 1 := by
  let z := br s u
  have fixed : ∀ a ∈ A, diff s a = 1 → ∃ n : ℕ, (diff z)^[n] a = 1 := by
    intro a ha hf
    obtain ⟨n, hn⟩ := local_conj hA hg hs ha u
    refine ⟨n, ?_⟩
    suffices he : (diff z)^[n] a = (diff (act u s))^[n] a by exact he.trans hn
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
      have ht : diff s ((diff z)^[n] a) = 1 := by
        rw [← iter_comm hA hz ha n, hf, iterate_fixed (diff_one z)]
      have he := act_fix.mpr (diff_fix.mp ht)
      have hinv : act s⁻¹ ((diff z)^[n] a) = (diff z)^[n] a := by
        have h := congrArg (act s⁻¹) he
        rw [act_comp, mul_inv_cancel] at h
        simpa [act] using h.symm
      have hzs : z = s⁻¹ * act u s := by unfold z br act; group
      rw [diff_eq, diff_eq, hzs, ← act_comp]
      rw [show act s⁻¹ ((diff (s⁻¹ * act u s))^[n] a) =
          (diff (s⁻¹ * act u s))^[n] a by rw [← hzs]; exact hinv]
  obtain ⟨m, hm⟩ := local_gen hA hg hs hx
  induction m generalizing x with
  | zero => exact ⟨0, hm⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih (diff_mem s hx) hm
    have hf : diff s ((diff z)^[r] x) = 1 := (iter_comm hA hz hx r).symm.trans hr
    obtain ⟨k, hk⟩ := fixed _ (iter_mem z hx r) hf
    exact ⟨k + r, by rw [iterate_add_apply]; exact hk⟩

end K1537.SolAux
