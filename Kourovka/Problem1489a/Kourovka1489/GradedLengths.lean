import Kourovka1489.Digits

/-!
# The Lucas bound for an initial interval of arbitrary length

At an occurrence with value a < N, the row testing digit i might be past
the cutoff. In that case a is in [N-p^i,N), so its quotient by p^i is
one of the two integers ending at N/p^i. One extra binary choice therefore
suffices for this digit, independent of the prime and the length.
-/

namespace Kourovka1489.Graded.Lengths

open Finset Digits
open scoped Classical

variable {p r N : ℕ}

theorem step_value {a m : Box p r} {i : Fin r} (h : Step a m i) :
    value m = value a + p ^ i.val := by
  unfold value
  rw [← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j : Fin r => (a j).val * p ^ j.val) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, (m j).val * p ^ j.val =
      ∑ j ∈ univ.erase i, (a j).val * p ^ j.val := by
    refine sum_congr rfl ?_
    intro j hj
    rw [h.2 j (mem_erase.mp hj).1]
  rw [he, h.1, Nat.add_mul, one_mul, add_assoc]

abbrev Symbol (i : Fin r) := (Fin 2) ⊕ Letter i

abbrev Description (bad : Finset (Box p r)) :=
  (↥bad × Option (Fin r)) ⊕ (∀ i : Fin r, Symbol i)

def RecordAt (N : ℕ) (a : Box p r) (i : Fin r) : Symbol i → Prop
  | .inl b => value a / p ^ i.val + b.val = N / p ^ i.val
  | .inr c => Records a i c

variable {bad : Finset (Box p r)} {a b m : Box p r} {i : Fin r}

def DescribesAt (N : ℕ) (a : Box p r) : Description bad → Prop
  | .inl (m, none) => a = m.val
  | .inl (m, some i) => Step a m.val i
  | .inr c => ∀ i, RecordAt N a i (c i)

theorem record_edge [Fact p.Prime] (ha : value a < N) (h : Step a m i) (hm : N ≤ value m) :
    ∃ c : Symbol i, RecordAt N a i c := by
  have hl := Nat.div_le_div_right (c := p ^ i.val) ha.le
  have hu := Nat.div_le_div_right (c := p ^ i.val) hm
  rw [step_value h, Nat.add_div_right _ (pow_pos (Fact.out : p.Prime).pos _)] at hu
  exact ⟨.inl ⟨N / p ^ i.val - value a / p ^ i.val, by omega⟩, Nat.add_sub_of_le hl⟩

theorem record_unique [Fact p.Prime] {c : Symbol i} (ha : RecordAt N a i c)
    (hb : RecordAt N b i c) (hprev : ∀ j, j < i → a j = b j) : a i = b i := by
  rcases c with z | c
  · obtain ⟨n,hn,rfl⟩ := digits_onto a
    obtain ⟨k,hk,rfl⟩ := digits_onto b
    simp only [RecordAt, value_digits hn, value_digits hk] at ha hb
    have he := Nat.add_right_cancel (ha.trans hb.symm)
    exact Fin.ext (congrArg (· % p) he)
  · exact records_unique (c := c) ha hb hprev

theorem desc_unique [Fact p.Prime] {c : Description bad}
    (ha : DescribesAt N a c) (hb : DescribesAt N b c) : a = b := by
  rcases c with ⟨m, _ | i⟩ | f
  · exact Eq.trans (show a = m.val from ha) (show b = m.val from hb).symm
  · exact Step.source_eq (show Step a m.val i from ha) hb
  · change ∀ i, RecordAt N a i (f i) at ha
    change ∀ i, RecordAt N b i (f i) at hb
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih => exact record_unique (ha i) (hb i) ih

theorem desc_exists [Fact p.Prime] {s : Finset (Box p r)} (ha : First s a) (haN : value a < N)
    (hrow : ∀ m, value m < N → m ∉ bad → row s m = 0 ∨ row s m = 1) :
    ∃ c : Description bad, DescribesAt N a c := by
  by_cases hbad : a ∈ bad
  · exact ⟨.inl (⟨a, hbad⟩, none), rfl⟩
  by_cases hb : ∃ i m, Step a m i ∧ m ∈ bad
  · obtain ⟨i,m,hm,hbad'⟩ := hb
    exact ⟨.inl (⟨m, hbad'⟩, some i), hm⟩
  have hsign : -(-1 : ZMod p) ^ weight a = 1 := by
    have h := hrow a haN hbad
    rw [ha.row_eq] at h
    exact h.resolve_left (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hex : ∀ i, ∃ c : Symbol i, RecordAt N a i c := by
    intro i
    by_cases hout : ∃ m, Step a m i ∧ N ≤ value m
    · obtain ⟨m,hm,hN⟩ := hout
      exact record_edge haN hm hN
    obtain ⟨c,hc⟩ := records_exists ha i hsign (fun m hm =>
      hrow m (lt_of_not_ge (fun h => hout ⟨m,hm,h⟩)) (fun h => hb ⟨i,m,hm,h⟩))
    exact ⟨.inr c,hc⟩
  choose f hf using hex
  exact ⟨.inr f,hf⟩

/-- The cutoff costs two more choices per digit than in a full box. -/
def bound (r B : ℕ) : ℕ := (r+1) * B + ∏ i : Fin r, (3 + 3 * 2 ^ i.val)

theorem card_desc (bad : Finset (Box p r)) :
    Fintype.card (Description bad) = bound r bad.card := by
  simp only [Description, Symbol, Letter, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, Fintype.card_pi, Fintype.card_coe, card_powerset, Fin.card_Iio, bound]
  rw [Nat.mul_comm bad.card]
  congr 1
  exact prod_congr rfl fun _ _ => by omega

theorem card_labels [Fact p.Prime] (hp : Odd p) (hN : N ≤ p ^ r) {C : Type*}
    (label : ℕ → C) (bad : Finset ℕ)
    (hrow : ∀ c n, 0 < n → n < N → n ∉ bad →
      labelSum p label c n = 0 ∨ labelSum p label c n = -1) :
    ((Ico 1 N).image label).card ≤ bound r bad.card := by
  let L := (Ico 1 N).image label
  let s : ↥L → Finset ℕ := fun c => (Ico 1 N).filter fun k => label k = c.val
  let t := fun c => (s c).image (digits p r)
  let e := bad.image (digits p r)
  have hs (c : ↥L) (k : ℕ) (hk : k ∈ s c) : k < p ^ r :=
    lt_of_lt_of_le (mem_Ico.mp (mem_filter.mp hk).1).2 hN
  have hne (c : ↥L) : (t c).Nonempty := by
    obtain ⟨k,hk,he⟩ := mem_image.mp c.property
    exact ⟨_,mem_image_of_mem _ (show k ∈ s c from mem_filter.mpr ⟨hk,he⟩)⟩
  choose a ha using fun c => first_exists (hne c)
  have halt (c : ↥L) : value (a c) < N := by
    obtain ⟨k,hk,he⟩ := mem_image.mp (ha c).mem
    rw [← he, value_digits (hs c k hk)]
    exact (mem_Ico.mp (mem_filter.mp hk).1).2
  have hrows (c : ↥L) (m : Box p r) (hm : value m < N) (hnb : m ∉ e) :
      row (t c) m = 0 ∨ row (t c) m = 1 := by
    obtain ⟨n, hn, rfl⟩ := digits_onto m
    rw [value_digits hn] at hm
    have hnb' : n ∉ bad := fun h => hnb (mem_image_of_mem _ h)
    unfold t
    rw [row_digits hp (hs c) hn]
    unfold s
    rw [labelSum_full label c.val hm]
    by_cases h0 : n = 0
    · subst n
      left
      simp [labelSum]
    rcases hrow c.val n (Nat.pos_of_ne_zero h0) hm hnb' with h | h
    · exact Or.inl (by rw [h, neg_zero])
    · exact Or.inr (by rw [h, neg_neg])
  choose f hf using fun c => desc_exists (ha c) (halt c) (hrows c)
  have hinj : Function.Injective f := by
    intro c d he
    have hc := hf c
    rw [he] at hc
    have heq := desc_unique hc (hf d)
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (ha c).mem
    obtain ⟨v,hv,hv'⟩ := mem_image.mp (ha d).mem
    have huv : u = v :=
      digits_injOn (hs c u hu) (hs d v hv) (hu'.trans (heq.trans hv'.symm))
    subst v
    exact Subtype.ext ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  change L.card ≤ _
  rw [← Fintype.card_coe L]
  have hb : bound r e.card ≤ bound r bad.card :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ card_image_le) _
  exact (Fintype.card_le_of_injective _ hinj).trans ((card_desc e).le.trans hb)

/-- The kernel bound over a truncated initial interval. -/
theorem card_kernels {V K L : Type*} [AddCommGroup V] [Field K] [Field L]
    [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    [Algebra (ZMod p) K] [CharP K p] [Infinite K] [Algebra K L] [Module (ZMod p) L]
    (hp : Odd p) (hN : N ≤ p ^ r) {T : L} (hT : Transcendental K T)
    (forms : ℕ → Module.Dual (ZMod p) V) (bad : Finset ℕ)
    (hne : ∀ k ∈ Ico 1 N, forms k ≠ 0)
    (hrow : ∀ n, 0 < n → n < N → n ∉ bad →
      ∃ ψ : Module.Dual (ZMod p) V, ψ ≠ 0 ∧
      ∀ x y : Module.Dual (ZMod p) V →ₗ[ZMod p] L, x ψ ≠ 0 →
        (∀ k ∈ Icc 1 n, x (forms k) ≠ 0) →
        (∑ k ∈ Icc 1 n,
          algebraMap (ZMod p) K ((-1 : ZMod p) ^ k * (n.choose k : ZMod p)) •
            (y (forms k) / x (forms k))) = -(y ψ / x ψ)) :
    ((Ico 1 N).image fun k => LinearMap.ker (forms k)).card ≤ bound r bad.card := by
  obtain ⟨u, hu⟩ := embed_in_extension (p := p) (K := K) (V := Module.Dual (ZMod p) V)
  let pole := fun k => slope u (forms k)
  refine le_trans ?_ (card_labels hp hN pole bad ?_)
  · apply card_image_le_of_fibers
    intro i hi j hj h
    exact ker_eq_of_slope_eq u hu (hne i hi) (hne j hj) h
  intro c n hn hn' hnb
  obtain ⟨ψ,hψ,hs⟩ := hrow n hn hn' hnb
  have hek : ∀ k ∈ Icc 1 n, forms k ≠ 0 := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    exact hne k (mem_Ico.mpr ⟨hlo, lt_of_le_of_lt hhi hn'⟩)
  specialize hs (evalX u T) (evalY u) (eval_ratio u hu hT hψ).1
    (fun k hk => (eval_ratio u hu hT (hek k hk)).1)
  rw [(eval_ratio u hu hT hψ).2] at hs
  let f (k : ℕ) : ZMod p := (-1 : ZMod p) ^ k * (n.choose k : ZMod p)
  have h := sum_at_pole (Icc 1 n) pole (fun k => algebraMap (ZMod p) K (f k))
    hT (slope u ψ) (by
      rw [← hs]
      apply sum_congr rfl
      intro k hk
      exact congrArg (fun z : L => algebraMap (ZMod p) K (f k) • z)
        (eval_ratio u hu hT (hek k hk)).2.symm) c
  rw [← map_sum] at h
  change algebraMap (ZMod p) K (labelSum p pole c n) = _ at h
  split_ifs at h
  · right
    apply (algebraMap (ZMod p) K).injective
    rw [h, map_neg, map_one]
  · left
    apply (algebraMap (ZMod p) K).injective
    rw [h, map_zero]

end Kourovka1489.Graded.Lengths
