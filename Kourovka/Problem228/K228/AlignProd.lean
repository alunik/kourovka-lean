import K228.AlignJump
namespace K228.Alignment

universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable {a : G}
attribute [local instance] upperLeft upperRight

private lemma conj_strict (g : G) : StrictMono (MulAut.conj g) := by
  intro x y h
  exact mul_lt_mul_left (mul_lt_mul_right h g) g⁻¹

/-- A conjugator contracting the chosen element weakly preserves the jump,
possibly mapping the entire upper subgroup into the lower one. -/
abbrev Good (a : G) := {g : G // MulAut.conj g a ≤ a}

def ident (a : G) : Good a := ⟨1, by simp⟩

private lemma good_upper (g : Good a) (x : upper a) : MulAut.conj g.val x.val ∈ upper a := by
  obtain ⟨m, hm, hm'⟩ := x.property
  refine ⟨m, ?_, ?_⟩
  · have h := (conj_strict g.val).monotone hm
    rw [map_pow] at h
    exact h.trans (pow_le_pow_left' g.property m)
  · have h := (conj_strict g.val).monotone hm'
    rw [map_pow, map_inv] at h
    exact h.trans (pow_le_pow_left' g.property m)

def act (g : Good a) : upper a →* upper a :=
  MonoidHom.mk' (fun x => ⟨MulAut.conj g.val x.val, good_upper g x⟩)
    (fun x y => Subtype.ext (map_mul (MulAut.conj g.val) x.val y.val))

theorem act_id (x : upper a) : act (ident a) x = x := by
  apply Subtype.ext
  change MulAut.conj (1 : G) x.val = x.val
  simp

variable {Q : Type u} [Group Q] [LinearOrder Q]
variable {ha : 1 < a} {π : upper a →* Q}

private lemma good_lower (g : Good a) (x : upper a) (hx : x.val ∈ lower ha) :
    (act g x).val ∈ lower ha := by
  intro n
  change (MulAut.conj g.val x.val) ^ n < a ∧ (MulAut.conj g.val x.val)⁻¹ ^ n < a
  rw [← map_inv, ← map_pow, ← map_pow]
  exact ⟨((conj_strict g.val) (hx n).1).trans_le g.property,
    ((conj_strict g.val) (hx n).2).trans_le g.property⟩

lemma act_mono (mono : Monotone π) (ker : ∀ x, π x = 1 ↔ x.val ∈ lower ha)
    (g : Good a) (x y : upper a) (hxy : π x ≤ π y) : π (act g x) ≤ π (act g y) := by
  rcases le_total x y with h|h
  · exact mono (show act g x ≤ act g y from
      (conj_strict g.val).monotone (show x.val ≤ y.val from h))
  have he : π x = π y := le_antisymm hxy (mono h)
  have ht : (x⁻¹ * y).val ∈ lower ha := by rw [← ker, map_mul, map_inv, inv_mul_eq_one, he]
  have hz := (ker _).mpr (good_lower g _ ht)
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at hz
  exact hz.le

omit [MulLeftMono G] [MulRightMono G] in
/-- Retain a largest factor while listing the conjugators of a product. -/
private lemma listing {u : G} (h : N a u) : ∃ (l : List G) (k : G), k ∈ l ∧
    (∀ g ∈ l, MulAut.conj g a ≤ MulAut.conj k a) ∧
    (l.map (fun g => MulAut.conj g a)).prod = u := by
  induction h with
  | conj g => exact ⟨[g], g, by simp, by simp, by simp [MulAut.conj_apply]⟩
  | mul _ _ i j =>
    obtain ⟨l, k, hk, hl, hle⟩ := i
    obtain ⟨m, n, hn, hm, hme⟩ := j
    have he := congrArg₂ (· * ·) hle hme
    rcases le_total (MulAut.conj k a) (MulAut.conj n a) with hkn|hnk
    · refine ⟨l ++ m, n, List.mem_append.mpr (.inr hn), ?_, ?_⟩
      · intro g hg
        exact (List.mem_append.mp hg).elim (fun h => (hl _ h).trans hkn) (hm g)
      · simpa only [List.map_append, List.prod_append] using he
    · refine ⟨l ++ m, k, List.mem_append.mpr (.inl hk), ?_, ?_⟩
      · intro g hg
        exact (List.mem_append.mp hg).elim (hl g) (fun h => (hm _ h).trans hnk)
      · simpa only [List.map_append, List.prod_append] using he

/-- Apply a list of conjugators and multiply the results in order. -/
def prod (l : List (Good a)) (x : upper a) : upper a :=
  (l.map (fun g => act g x)).prod

lemma prod_val (l : List (Good a)) (x : upper a) :
    (prod l x).val = (l.map (fun g => MulAut.conj g.val x.val)).prod := by
  change (upper a).subtype _ = _
  rw [prod, map_list_prod, List.map_map]
  rfl

/-- Normalize so that a largest factor has identity conjugator. -/
lemma normalize {u : G} (ha : 1 < a) (hu : N a u) :
    ∃ (l : List (Good a)) (k : G), ident a ∈ l ∧
      (prod l (base ha)).val = MulAut.conj k u := by
  obtain ⟨l, k, hk, hmax, he⟩ := listing hu
  have good (g : G) (hg : g ∈ l) : MulAut.conj (k⁻¹ * g) a ≤ a := by
    have hm := (conj_strict k⁻¹).monotone (hmax g hg)
    rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, MulAut.one_apply] at hm
    exact hm
  classical
  let f : G → Good a := fun g => if h : g ∈ l then ⟨k⁻¹ * g, good g h⟩ else ident a
  have hf (g : G) (hg : g ∈ l) : (f g).val = k⁻¹ * g := by simp [f, hg]
  refine ⟨l.map f, k⁻¹, List.mem_map.mpr ⟨k, hk, ?_⟩, ?_⟩
  · exact Subtype.ext ((hf k hk).trans (inv_mul_cancel k))
  rw [prod_val, ← he, map_list_prod, List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro g hg
  change MulAut.conj (f g).val a = MulAut.conj k⁻¹ (MulAut.conj g a)
  rw [hf g hg, map_mul, MulAut.mul_apply]

lemma prod_N {u : G} (l : List (Good a)) (hl : ident a ∈ l)
    (x : upper a) (k : G) (hx : x.val = MulAut.conj k u) :
    N u (prod l x).val := by
  rw [prod_val, hx]
  have hne : l ≠ [] := by intro h; simp [h] at hl
  clear hl
  induction l with
  | nil => exact (hne rfl).elim
  | cons g l ih =>
    have hg : N u (MulAut.conj g.val (MulAut.conj k u)) := by
      rw [← MulAut.mul_apply, ← map_mul]
      exact N.conj _
    rw [List.map_cons, List.prod_cons]
    by_cases h : l = []
    · simpa [h] using hg
    · exact N.mul hg (ih h)

end K228.Alignment
