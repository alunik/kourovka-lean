import Mathlib

/-!
# A bound for labels whose signed binomial transforms are binary

Rows and columns initially range over the whole box of base-p digits. A label
is given by the nonempty finite set of points carrying it. Distinct labels
have disjoint supports. The proof minimizes digit sum, breaking ties by the
first moment of the digit vector. This gives the triangular dependence of
successive digits without having to implement a lexicographic order.
-/

namespace Kourovka1489.Digits

open Finset

abbrev Box (p r : ℕ) := Fin r → Fin p

variable {p r : ℕ}

/-- The sum of the digits, counted without weights. -/
def weight (x : Box p r) : ℕ := ∑ i, (x i).val

/-- Secondary ordering for points of the same weight. -/
def moment (x : Box p r) : ℕ := ∑ i, i.val * (x i).val

/-- Increase one digit without carrying. -/
def Step (x y : Box p r) (i : Fin r) : Prop :=
  (y i).val = (x i).val + 1 ∧ ∀ j, j ≠ i → y j = x j

variable {a b m n : Box p r} {i j : Fin r}

lemma step_exists (h : (a i).val + 1 < p) : ∃ m, Step a m i := by
  refine ⟨Function.update a i ⟨(a i).val + 1, h⟩, ?_, ?_⟩
  · simp
  · intro j hj
    exact Function.update_of_ne hj _ _

lemma Step.weight_eq (h : Step a m i) : weight m = weight a + 1 := by
  unfold weight
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ (fun j => (a j).val)
    (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, (m j).val = ∑ j ∈ univ.erase i, (a j).val :=
    sum_congr rfl fun j hj => congrArg Fin.val (h.2 j (mem_erase.mp hj).1)
  rw [he, h.1, add_assoc]

lemma Step.moment_eq (h : Step a m i) : moment m = moment a + i.val := by
  unfold moment
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _
    (fun j : Fin r => j.val * (a j).val) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, j.val * (m j).val =
      ∑ j ∈ univ.erase i, j.val * (a j).val := by
    refine sum_congr rfl ?_
    intro j hj
    rw [h.2 j (mem_erase.mp hj).1]
  rw [he, h.1, Nat.mul_add, Nat.mul_one, add_assoc]

lemma Step.ne (h : Step a m i) : a ≠ m := by
  have hw := h.weight_eq
  rintro rfl
  omega

lemma Step.index_eq (h : Step a m i) (h' : Step a m j) : i = j := by
  apply Fin.ext
  have hi := h.moment_eq
  have hj := h'.moment_eq
  omega

lemma Step.source_eq (h : Step a m i) (h' : Step b m i) : a = b := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    exact Nat.add_right_cancel (h.1.symm.trans h'.1)
  · exact (h.2 j hj).symm.trans (h'.2 j hj)

lemma weight_lt (hab : ∀ i, a i ≤ b i) (hne : a ≠ b) : weight a < weight b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact sum_lt_sum (fun j _ => show (a j).val ≤ (b j).val from hab j)
    ⟨i, mem_univ i, show (a i).val < (b i).val from lt_of_le_of_ne (hab i) (fun h => hi (Fin.ext h))⟩

lemma step_of_weight (hab : ∀ i, a i ≤ b i) (hw : weight b = weight a + 1) :
    ∃ i, Step a b i := by
  have hne : a ≠ b := by
    rintro rfl
    omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hei : (a i).val < (b i).val := lt_of_le_of_ne (hab i) (fun h => hi (Fin.ext h))
  obtain ⟨z, hz⟩ := step_exists (a := a) (i := i) (by omega)
  have hzb : ∀ j, z j ≤ b j := by
    intro j
    by_cases hj : j = i
    · subst j
      change (z i).val ≤ (b i).val
      rw [hz.1]
      exact hei
    · rw [hz.2 j hj]
      exact hab j
  have he : z = b := by
    by_contra hne'
    have := weight_lt hzb hne'
    have := hz.weight_eq
    omega
  exact ⟨i, he ▸ hz⟩

/-- A product entry in the Lucas matrix. -/
def entry (m n : Box p r) : ZMod p :=
  ∏ i, ((m i).val.choose (n i).val : ZMod p)

lemma entry_self (m : Box p r) : entry m m = 1 := by
  simp [entry]

lemma entry_le (h : entry m n ≠ 0) : ∀ i, n i ≤ m i := by
  intro i
  by_contra! hi
  apply h
  exact prod_eq_zero (mem_univ i) (by
    rw [Nat.choose_eq_zero_of_lt (show (m i).val < (n i).val from hi), Nat.cast_zero])

lemma Step.entry_eq (h : Step n m i) : entry m n = ((m i).val : ZMod p) := by
  unfold entry
  rw [prod_eq_single_of_mem i (mem_univ i)]
  · rw [h.1, Nat.choose_succ_self_right]
  · intro j _ hj
    simp [h.2 j hj]

/-- A minimum weight occurrence, with ties resolved by minimum moment. -/
structure First (s : Finset (Box p r)) (a : Box p r) : Prop where
  mem : a ∈ s
  wt : ∀ n ∈ s, weight a ≤ weight n
  tie : ∀ n ∈ s, weight n = weight a → moment a ≤ moment n

variable {s : Finset (Box p r)}

lemma first_exists (hs : s.Nonempty) : ∃ a, First s a := by
  obtain ⟨z, hz, hzmin⟩ := s.exists_min_image weight hs
  let t := s.filter fun n => weight n = weight z
  have ht : t.Nonempty := ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨a, ha, hamin⟩ := t.exists_min_image moment ht
  obtain ⟨has, haw⟩ := mem_filter.mp ha
  refine ⟨a, has, ?_, ?_⟩
  · intro n hn
    rw [haw]
    exact hzmin n hn
  · intro n hn hw
    exact hamin n (mem_filter.mpr ⟨hn, hw.trans haw⟩)

lemma First.earlier (ha : First s a) (hm : Step a m i) (hn : n ∈ s) (hs : Step n m j) :
    j ≤ i := by
  have hw : weight n = weight a := Nat.add_right_cancel (hs.weight_eq.symm.trans hm.weight_eq)
  have hmom := ha.tie n hn hw
  have := hs.moment_eq
  have := hm.moment_eq
  omega

/-- The signed transform of the indicator of a support. -/
def row (s : Finset (Box p r)) (m : Box p r) : ZMod p :=
  ∑ n ∈ s, -(-1 : ZMod p) ^ weight n * entry m n

lemma First.row_eq (ha : First s a) : row s a = -(-1 : ZMod p) ^ weight a := by
  unfold row
  rw [sum_eq_single_of_mem a ha.mem]
  · rw [entry_self, mul_one]
  · intro n hn hne
    have hz : entry a n = 0 := by
      by_contra he
      exact (ha.wt n hn).not_gt (weight_lt (entry_le he) hne)
    rw [hz, mul_zero]


open scoped Classical

/-- The indices where a predecessor of the given point carries the label. -/
noncomputable def predecessors (s : Finset (Box p r)) (m : Box p r) : Finset (Fin r) :=
  univ.filter fun j => ∃ n ∈ s, Step n m j

lemma mem_predecessors : j ∈ predecessors s m ↔ ∃ n ∈ s, Step n m j := by
  simp [predecessors]

lemma First.row_summand (ha : First s a) (hm : Step a m i)
    (hsign : -(-1 : ZMod p) ^ weight a = 1) (hn : n ∈ s) :
    -(-1 : ZMod p) ^ weight n * entry m n =
      (if n = m then -1 else 0) +
      ∑ j, if Step n m j then ((m j).val : ZMod p) else 0 := by
  by_cases he : n = m
  · subst n
    have hpow : -(-1 : ZMod p) ^ weight m = -1 := by
      rw [hm.weight_eq, pow_succ, ← neg_mul, hsign, one_mul]
    rw [hpow, entry_self, mul_one, ite_eq_left rfl, sum_eq_zero, add_zero]
    intro j _
    exact ite_eq_right (fun hj => hj.ne rfl)
  rw [ite_eq_right he, zero_add]
  by_cases hstep : ∃ j, Step n m j
  · obtain ⟨j, hj⟩ := hstep
    have hw : weight n = weight a := Nat.add_right_cancel (hj.weight_eq.symm.trans hm.weight_eq)
    rw [hw, hsign, one_mul, hj.entry_eq, sum_eq_single_of_mem j (mem_univ j), ite_eq_left hj]
    intro k _ hk
    exact ite_eq_right (fun h => hk (h.index_eq hj))
  have hz : entry m n = 0 := by
    by_contra h
    have hle := entry_le h
    have hlt := weight_lt hle he
    have hlo := ha.wt n hn
    have hhi := hm.weight_eq
    exact hstep (step_of_weight hle (by omega))
  rw [hz, mul_zero, sum_eq_zero]
  intro j _
  exact ite_eq_right (fun h => hstep ⟨j, h⟩)

lemma First.row_step (ha : First s a) (hm : Step a m i)
    (hsign : -(-1 : ZMod p) ^ weight a = 1) :
    row s m = (if m ∈ s then -1 else 0) +
      ∑ j ∈ predecessors s m, ((m j).val : ZMod p) := by
  unfold row
  rw [sum_congr rfl (fun n hn => ha.row_summand hm hsign hn), sum_add_distrib,
    sum_ite_eq' s m (fun _ => (-1 : ZMod p)), sum_comm]
  congr 1
  unfold predecessors
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro j _
  exact sum_ite_zero s (fun n => Step n m j)
    (fun _ _ _ _ hn hn' => hn.source_eq hn') ((m j).val : ZMod p)

lemma First.pred_subset (ha : First s a) (hm : Step a m i) :
    (predecessors s m).erase i ⊆ Iio i := by
  intro j hj
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  obtain ⟨n, hn, hstep⟩ := mem_predecessors.mp hj
  exact mem_Iio.mpr (lt_of_le_of_ne (ha.earlier hm hn hstep) hne)


lemma First.row_step_explicit (ha : First s a) (hm : Step a m i)
    (hsign : -(-1 : ZMod p) ^ weight a = 1) :
    row s m = (if m ∈ s then -1 else 0) +
      ((∑ j ∈ (predecessors s m).erase i, ((a j).val : ZMod p)) +
        (((a i).val : ZMod p) + 1)) := by
  have hi : i ∈ predecessors s m := mem_predecessors.mpr ⟨a, ha.mem, hm⟩
  rw [ha.row_step hm hsign, ← sum_erase_add _ _ hi, hm.1, Nat.cast_add, Nat.cast_one]
  have hsum : (∑ j ∈ (predecessors s m).erase i, ((m j).val : ZMod p)) =
      ∑ j ∈ (predecessors s m).erase i, ((a j).val : ZMod p) := by
    refine sum_congr rfl ?_
    intro j hj
    rw [hm.2 j (mem_erase.mp hj).1]
  rw [hsum]

/-- At a nonterminal digit record a subset of the earlier digits and a residue in
the set of values 0, 1, 2. A terminal digit has its own symbol. -/
abbrev Letter (i : Fin r) := Option (Fin 3 × ↥((Iio i).powerset))

def Records (a : Box p r) (i : Fin r) : Letter i → Prop
  | none => (a i).val + 1 = p
  | some (z, t) =>
    (∑ j ∈ t.val, ((a j).val : ZMod p)) + (((a i).val : ZMod p) + 1) = (z.val : ZMod p)

lemma records_exists (ha : First s a) (i : Fin r) (hsign : -(-1 : ZMod p) ^ weight a = 1)
    (hrow : ∀ m, Step a m i → row s m = 0 ∨ row s m = 1) :
    ∃ c : Letter i, Records a i c := by
  by_cases he : (a i).val + 1 = p
  · exact ⟨none, he⟩
  obtain ⟨m, hm⟩ := step_exists (a := a) (i := i) (by omega)
  let t : ↥((Iio i).powerset) :=
    ⟨(predecessors s m).erase i, mem_powerset.mpr (ha.pred_subset hm)⟩
  have hr := hrow m hm
  rw [ha.row_step_explicit hm hsign] at hr
  by_cases hmem : m ∈ s
  · rw [ite_eq_left hmem] at hr
    rcases hr with hr | hr
    · refine ⟨some (1, t), ?_⟩
      have h := eq_sub_of_add_eq' hr
      simpa [Records, t] using h
    · refine ⟨some (2, t), ?_⟩
      have h := eq_sub_of_add_eq' hr
      norm_num [Records, t, sub_neg_eq_add] at h ⊢
      exact h
  · rw [ite_eq_right hmem, zero_add] at hr
    rcases hr with hr | hr
    · refine ⟨some (0, t), ?_⟩
      simpa [Records, t] using hr
    · refine ⟨some (1, t), ?_⟩
      simpa [Records, t] using hr

lemma records_unique {c : Letter i} (ha : Records a i c) (hb : Records b i c)
    (hprev : ∀ j, j < i → a j = b j) : a i = b i := by
  apply Fin.ext
  rcases c with _ | ⟨z,t⟩
  · change (a i).val + 1 = p at ha
    change (b i).val + 1 = p at hb
    omega
  · simp only [Records] at ha hb
    have hsum : (∑ j ∈ t.val, ((a j).val : ZMod p)) =
        ∑ j ∈ t.val, ((b j).val : ZMod p) := by
      refine sum_congr rfl ?_
      intro j hj
      rw [hprev j (mem_Iio.mp (mem_powerset.mp t.property hj))]
    rw [hsum] at ha
    have hcast : ((a i).val : ZMod p) = ((b i).val : ZMod p) :=
      add_right_cancel (add_left_cancel (ha.trans hb.symm))
    apply_fun ZMod.val at hcast
    rwa [ZMod.val_natCast_of_lt (a i).isLt, ZMod.val_natCast_of_lt (b i).isLt] at hcast


/-- Either point to an exceptional row and its location relative to the
selected point, or store one triangular constraint per digit. -/
abbrev Code (bad : Finset (Box p r)) :=
  (↥bad × Option (Fin r)) ⊕ (∀ i : Fin r, Letter i)

variable {bad : Finset (Box p r)}

def Describes (a : Box p r) : Code bad → Prop
  | .inl (m, none) => a = m.val
  | .inl (m, some i) => Step a m.val i
  | .inr c => ∀ i, Records a i (c i)

lemma describes_unique {c : Code bad} (ha : Describes a c) (hb : Describes b c) :
    a = b := by
  rcases c with ⟨m, _ | i⟩ | f
  · exact Eq.trans (show a = m.val from ha) (show b = m.val from hb).symm
  · exact Step.source_eq (show Step a m.val i from ha) hb
  · change ∀ i, Records a i (f i) at ha
    change ∀ i, Records b i (f i) at hb
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih => exact records_unique (ha i) (hb i) ih

lemma code_exists [Fact p.Prime] (ha : First s a)
    (hrow : ∀ m ∉ bad, row s m = 0 ∨ row s m = 1) :
    ∃ c : Code bad, Describes a c := by
  by_cases hbad : a ∈ bad
  · exact ⟨.inl (⟨a, hbad⟩, none), rfl⟩
  by_cases hb : ∃ i m, Step a m i ∧ m ∈ bad
  · obtain ⟨i,m,hm,hbad'⟩ := hb
    exact ⟨.inl (⟨m, hbad'⟩, some i), hm⟩
  have hsign : -(-1 : ZMod p) ^ weight a = 1 := by
    have h := hrow a hbad
    rw [ha.row_eq] at h
    exact h.resolve_left (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hex : ∀ i, ∃ c : Letter i, Records a i c := by
    intro i
    apply records_exists ha i hsign
    exact fun m hm => hrow m (fun h => hb ⟨i, m, hm, h⟩)
  choose f hf using hex
  exact ⟨.inr f, hf⟩

def bound (r B : ℕ) : ℕ :=
  (r + 1) * B + ∏ i : Fin r, (1 + 3 * 2 ^ i.val)

lemma card_code (bad : Finset (Box p r)) :
    Fintype.card (Code bad) = bound r bad.card := by
  simp only [Code, Letter, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, Fintype.card_pi, Fintype.card_coe, card_powerset, Fin.card_Iio, bound]
  rw [Nat.mul_comm bad.card]
  congr 1
  exact prod_congr rfl fun _ _ => Nat.add_comm _ _

/-- The minimum digit sum bound. It is enough that supports are disjoint.
They need not cover the entire box. -/
theorem card_le_of_binary_rows [Fact p.Prime] {C : Type*} [Fintype C]
    (s : C → Finset (Box p r)) (bad : Finset (Box p r))
    (hne : ∀ c, (s c).Nonempty)
    (hdis : ∀ c d n, n ∈ s c → n ∈ s d → c = d)
    (hrow : ∀ c m, m ∉ bad → row (s c) m = 0 ∨ row (s c) m = 1) :
    Fintype.card C ≤ bound r bad.card := by
  choose a ha using fun c => first_exists (hne c)
  choose f hf using fun c => code_exists (ha c) (hrow c)
  have hinj : Function.Injective f := by
    intro c d h
    have hc := hf c
    rw [h] at hc
    have he := describes_unique hc (hf d)
    apply hdis c d (a c) (ha c).mem
    rw [he]
    exact (ha d).mem
  rw [← card_code bad]
  exact Fintype.card_le_of_injective _ hinj


section Lucas

variable (p r : ℕ) [Fact p.Prime]

/-- Padded base-p digits, least significant first. -/
def digits (n : ℕ) : Box p r := fun i =>
  ⟨n / p ^ i.val % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

omit [Fact p.Prime] in
lemma digit_sum_remainder (n : ℕ) :
    (∑ i ∈ range r, (n / p ^ i % p) * p ^ i) + n / p ^ r * p ^ r = n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    calc
      _ = (∑ i ∈ range r, (n / p ^ i % p) * p ^ i) +
          (n / p ^ r % p + p * (n / p ^ r / p)) * p ^ r := by ring
      _ = _ := by rw [Nat.mod_add_div]; exact ih

variable {p r}

def value (x : Box p r) : ℕ := ∑ i, (x i).val * p ^ i.val

lemma value_digits {n : ℕ} (hn : n < p ^ r) : value (digits p r n) = n := by
  have h := digit_sum_remainder p r n
  rw [Nat.div_eq_of_lt hn, zero_mul, add_zero, Finset.sum_range] at h
  exact h

lemma digits_injOn : Set.InjOn (digits p r) (Set.Iio (p ^ r)) := by
  intro n hn m hm he
  exact (value_digits hn).symm.trans ((congrArg value he).trans (value_digits hm))

lemma digits_onto (m : Box p r) : ∃ n < p ^ r, digits p r n = m := by
  let f : Fin (p ^ r) → Box p r := fun n => digits p r n.val
  have hi : Function.Injective f := by
    intro a b h
    exact Fin.ext (digits_injOn a.isLt b.isLt h)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, by simp [Box]⟩
  obtain ⟨n,hn⟩ := hb.2 m
  exact ⟨n.val, n.isLt, hn⟩

lemma entry_digits {n k : ℕ} (hn : n < p ^ r) (hk : k < p ^ r) :
    entry (digits p r n) (digits p r k) = (n.choose k : ZMod p) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Choose.lucas_theorem_nat hn hk)
  rw [Nat.cast_prod, Finset.prod_range] at h
  exact h.symm

lemma sign_value (hp : Odd p) (x : Box p r) :
    (-1 : ZMod p) ^ weight x = (-1 : ZMod p) ^ value x := by
  unfold weight value
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl ?_
  intro i _
  rw [pow_mul', (hp.pow (n := i.val)).neg_one_pow]

lemma row_digits (hp : Odd p) {s : Finset ℕ} (hs : ∀ k ∈ s, k < p ^ r)
    {n : ℕ} (hn : n < p ^ r) :
    row (s.image (digits p r)) (digits p r n) =
      ∑ k ∈ s, -(-1 : ZMod p) ^ k * (n.choose k : ZMod p) := by
  have hinj : Set.InjOn (digits p r) (↑s : Set ℕ) :=
    digits_injOn.mono (fun k hk => hs k hk)
  unfold row
  rw [sum_image hinj]
  refine sum_congr rfl ?_
  intro k hk
  rw [entry_digits hn (hs k hk), sign_value hp, value_digits (hs k hk)]

end Lucas


/-- The same bound in ordinary integer indexing. -/
theorem card_le_of_binary_choose [Fact p.Prime] (hp : Odd p)
    {C : Type*} [Fintype C] (s : C → Finset ℕ) (bad : Finset ℕ)
    (hne : ∀ c, (s c).Nonempty) (hs : ∀ c k, k ∈ s c → k < p ^ r)
    (hdis : ∀ c d n, n ∈ s c → n ∈ s d → c = d)
    (hrow : ∀ c n, n < p ^ r → n ∉ bad →
      (∑ k ∈ s c, -(-1 : ZMod p) ^ k * (n.choose k : ZMod p)) = 0 ∨
      (∑ k ∈ s c, -(-1 : ZMod p) ^ k * (n.choose k : ZMod p)) = 1) :
    Fintype.card C ≤ bound r bad.card := by
  let t := fun c => (s c).image (digits p r)
  let e := bad.image (digits p r)
  have he : e.card ≤ bad.card := card_image_le
  have hb : bound r e.card ≤ bound r bad.card :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _
  apply le_trans _ hb
  apply card_le_of_binary_rows t e (fun c => (hne c).image _)
  · intro c d x hxc hxd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hxc
    obtain ⟨v, hv, heq⟩ := mem_image.mp hxd
    have huv : v = u := digits_injOn (hs d v hv) (hs c u hu) heq
    subst v
    exact hdis c d u hu hv
  · intro c m hm
    obtain ⟨n, hn, rfl⟩ := digits_onto m
    have hnb : n ∉ bad := fun h => hm (mem_image_of_mem _ h)
    unfold t
    rw [row_digits hp (hs c) hn]
    exact hrow c n hn hnb


/-- The signed binomial sum on those positive indices with a prescribed label. -/
noncomputable def labelSum (p : ℕ) {C : Type*} (label : ℕ → C) (c : C) (n : ℕ) :
    ZMod p :=
  ∑ k ∈ Icc 1 n with label k = c, (-1 : ZMod p) ^ k * (n.choose k : ZMod p)

lemma labelSum_full {C : Type*} (label : ℕ → C) (c : C) {n h : ℕ} (hn : n < h) :
    (∑ k ∈ Ico 1 h with label k = c, -(-1 : ZMod p) ^ k * (n.choose k : ZMod p)) =
    -labelSum p label c n := by
  unfold labelSum
  rw [← sum_neg_distrib]
  simp_rw [neg_mul]
  symm
  apply sum_subset
  · intro k hk
    obtain ⟨hk, hlabel⟩ := mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, lt_of_le_of_lt hhi hn⟩, hlabel⟩
  · intro k hk hk'
    obtain ⟨hk, hlabel⟩ := mem_filter.mp hk
    have hlt : n < k := by
      by_contra! hle
      exact hk' (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hk).1, hle⟩, hlabel⟩)
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, neg_zero]

/-- The full-window lemma. Rows are numbered from 1 through p^r - 1. -/
theorem card_labels [Fact p.Prime] (hp : Odd p) {C : Type*}
    (label : ℕ → C) (bad : Finset ℕ)
    (hrow : ∀ c n, 0 < n → n < p ^ r → n ∉ bad →
      labelSum p label c n = 0 ∨ labelSum p label c n = -1) :
    ((Ico 1 (p ^ r)).image label).card ≤ bound r bad.card := by
  let L := (Ico 1 (p ^ r)).image label
  let s : ↥L → Finset ℕ := fun c => (Ico 1 (p ^ r)).filter fun k => label k = c.val
  change L.card ≤ _
  rw [← Fintype.card_coe L]
  apply card_le_of_binary_choose (r := r) hp s bad
  · intro c
    obtain ⟨k,hk,he⟩ := mem_image.mp c.property
    exact ⟨k, mem_filter.mpr ⟨hk, he⟩⟩
  · intro c k hk
    exact (mem_Ico.mp (mem_filter.mp hk).1).2
  · intro c d n hc hd
    exact Subtype.ext ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2)
  · intro c n hn hnb
    unfold s
    rw [labelSum_full label c.val hn]
    by_cases h0 : n = 0
    · subst n
      left
      simp [labelSum]
    rcases hrow c.val n (Nat.pos_of_ne_zero h0) hn hnb with h | h
    · exact Or.inl (by rw [h, neg_zero])
    · exact Or.inr (by rw [h, neg_neg])


section Fractions

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {T : L}

/-- Collect equal simple poles before applying linear independence. -/
theorem sum_at_pole {ι : Type*} (s : Finset ι) (pole coeff : ι → K)
    (hT : Transcendental K T) (b : K)
    (h : (∑ i ∈ s, coeff i • (T - algebraMap K L (pole i))⁻¹) =
      -(T - algebraMap K L b)⁻¹) (c : K) :
    (∑ i ∈ s with pole i = c, coeff i) = if c = b then -1 else 0 := by
  let v : K → L := fun x => (T - algebraMap K L x)⁻¹
  let t := insert c (insert b (s.image pole))
  have ht : ∀ i ∈ s, pole i ∈ t := by
    intro i hi
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi))
  have hb : b ∈ t := by simp [t]
  have hc : c ∈ t := by simp [t]
  let a : K → K := fun x => ∑ i ∈ s with pole i = x, coeff i
  have ha : ∑ x ∈ t, a x • v x = -v b := by
    calc
      _ = ∑ x ∈ t, ∑ i ∈ s with pole i = x, coeff i • v (pole i) := by
        refine sum_congr rfl ?_
        intro x _
        unfold a
        rw [sum_smul]
        refine sum_congr rfl ?_
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = ∑ i ∈ s, coeff i • v (pole i) := sum_fiberwise_of_maps_to ht _
      _ = -v b := h
  let g : K → K := fun x => a x + (if x = b then 1 else 0)
  have hg : ∑ x ∈ t, g x • v x = 0 := by
    simp only [g, add_smul, ite_smul, one_smul, zero_smul, sum_add_distrib, ha,
      sum_ite_eq' t b v, ite_eq_left hb, neg_add_cancel]
  have hind : LinearIndependent K v := hT.linearIndependent_sub_inv
  have he := linearIndependent_iff'.mp hind t g hg c hc
  change a c = _
  unfold g at he
  split_ifs at he ⊢
  · exact eq_neg_of_add_eq_zero_left he
  · exact (add_zero (a c)).symm.trans he

/-- Consequence of the partial-fraction identities on a generic line. The
poles live in K and the line parameter is transcendental over K. -/
theorem card_poles [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : Odd p) (hT : Transcendental K T)
    (pole : ℕ → K) (bad : Finset ℕ)
    (hrow : ∀ n, 0 < n → n < p ^ r → n ∉ bad → ∃ b : K,
      (∑ k ∈ Icc 1 n,
        algebraMap (ZMod p) K ((-1 : ZMod p) ^ k * (n.choose k : ZMod p)) •
          (T - algebraMap K L (pole k))⁻¹) = -(T - algebraMap K L b)⁻¹) :
    ((Ico 1 (p ^ r)).image pole).card ≤ bound r bad.card := by
  apply card_labels hp pole bad
  intro c n hn hn' hnb
  obtain ⟨b, hb⟩ := hrow n hn hn' hnb
  let f (k : ℕ) : ZMod p := (-1 : ZMod p) ^ k * (n.choose k : ZMod p)
  have h := sum_at_pole (Icc 1 n) pole (fun k => algebraMap (ZMod p) K (f k)) hT b hb c
  rw [← map_sum] at h
  change algebraMap (ZMod p) K (labelSum p pole c n) = _ at h
  split_ifs at h
  · right
    apply (algebraMap (ZMod p) K).injective
    rw [h, map_neg, map_one]
  · left
    apply (algebraMap (ZMod p) K).injective
    rw [h, map_zero]

end Fractions


section Hyperplanes

open Cardinal

variable {V K L : Type*} [AddCommGroup V] [Field K] [Field L]
  [Fact p.Prime] [Module (ZMod p) V] [Algebra (ZMod p) K] [CharP K p]

omit [CharP K p] in
/-- Over a finite base field any finite-dimensional space embeds linearly
in an infinite extension. -/
lemma embed_in_extension [Infinite K] [Module.Finite (ZMod p) V] :
    ∃ u : V →ₗ[ZMod p] K, Function.Injective u := by
  apply Module.Free.exists_linearMap_injective_of_lift_rank_lt
  apply lt_of_lt_of_le (Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 (ZMod p) V))
  apply Cardinal.aleph0_le_lift.mpr
  by_contra! h
  have : Module.Finite (ZMod p) K := Module.rank_lt_aleph0_iff.mp h
  exact (Cardinal.aleph0_le_mk K).not_gt
    (cardinal_lt_aleph0_of_finiteDimensional (ZMod p) K)

/-- A slope separating projective classes of functionals defined over F_p. -/
def slope (u : V →ₗ[ZMod p] K) (v : V) : K := u v ^ p / u v

theorem proportional_of_slope_eq (u : V →ₗ[ZMod p] K) (hu : Function.Injective u)
    {f g : V} (hf : f ≠ 0) (hg : g ≠ 0) (h : slope u f = slope u g) :
    ∃ c : ZMod p, c ≠ 0 ∧ f = c • g := by
  have hf' : u f ≠ 0 := (map_ne_zero_iff u hu).mpr hf
  have hg' : u g ≠ 0 := (map_ne_zero_iff u hu).mpr hg
  have hr : (u f / u g) ^ p = u f / u g := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hg') hg']
    rw [mul_comm (u f)]
    exact (div_eq_div_iff hf' hg').mp h
  have hz := (Subfield.mem_bot_iff_pow_eq_self K p).mpr hr
  rw [Subfield.bot_eq_of_zmod_algebra p] at hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨c, ?_, ?_⟩
  · intro h0
    subst c
    rw [map_zero] at hc
    exact div_ne_zero hf' hg' hc.symm
  · apply hu
    rw [map_smul, Algebra.smul_def, hc, div_mul_cancel₀ _ hg']

lemma ker_eq_of_slope_eq
    (u : Module.Dual (ZMod p) V →ₗ[ZMod p] K) (hu : Function.Injective u)
    {f g : Module.Dual (ZMod p) V} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : slope u f = slope u g) : LinearMap.ker f = LinearMap.ker g := by
  obtain ⟨c, hc, hfg⟩ := proportional_of_slope_eq u hu hf hg h
  ext v
  simp [hfg, hc]

lemma card_image_le_of_fibers {ι A B : Type*} (s : Finset ι) (f : ι → A) (g : ι → B)
    (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j) :
    (s.image f).card ≤ (s.image g).card := by
  choose rep hs he using fun x : ↥(s.image f) => mem_image.mp x.property
  let u : ↥(s.image f) → ↥(s.image g) := fun x =>
    ⟨g (rep x), mem_image_of_mem _ (hs x)⟩
  apply card_le_card_of_injective (f := u)
  intro x y hxy
  apply Subtype.ext
  exact (he x).symm.trans ((h _ (hs x) _ (hs y) (congrArg Subtype.val hxy)).trans (he y))

end Hyperplanes


section Evaluation

variable {V K L : Type*} [AddCommGroup V] [Field K] [Field L]
  [Fact p.Prime] [Module (ZMod p) V] [Algebra (ZMod p) K] [CharP K p]
  [Algebra K L] [Module (ZMod p) L]

/-- Scalar extension of an injective evaluation. -/
noncomputable def evalY (u : V →ₗ[ZMod p] K) : V →ₗ[ZMod p] L :=
  ((algebraMap K L).toAddMonoidHom.comp u.toAddMonoidHom).toZModLinearMap p

/-- Varying the first argument along a line through the Frobenius transform of
the second argument separates all projective classes. -/
noncomputable def evalX (u : V →ₗ[ZMod p] K) (T : L) : V →ₗ[ZMod p] L :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun v => T * algebraMap K L (u v) - algebraMap K L ((u v) ^ p)
      map_zero' := by simp [(Fact.out : p.Prime).ne_zero]
      map_add' := by
        intro v w
        simp only [map_add, add_pow_char]
        ring }

lemma eval_ratio (u : V →ₗ[ZMod p] K) (hu : Function.Injective u)
    {T : L} (hT : Transcendental K T) {v : V} (hv : v ≠ 0) :
    evalX u T v ≠ 0 ∧
      evalY u v / evalX u T v = (T - algebraMap K L (slope u v))⁻¹ := by
  have h1 : algebraMap K L (u v) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr ((map_ne_zero_iff u hu).mpr hv)
  have h2 : T - algebraMap K L (slope u v) ≠ 0 := by
    intro h
    apply hT
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have hx : evalX u T v =
      (T - algebraMap K L (slope u v)) * algebraMap K L (u v) := by
    change T * algebraMap K L (u v) - algebraMap K L ((u v) ^ p) = _
    rw [sub_mul, slope, map_div₀, div_mul_cancel₀ _ h1]
  rw [hx]
  refine ⟨mul_ne_zero h2 h1, ?_⟩
  change algebraMap K L (u v) / _ = _
  rw [div_mul_eq_div_div_swap, div_self h1, one_div]

end Evaluation


/-- Hyperplane bound from the rational identities of a singleton string.
The variables x and y range over the scalar extensions of the original
vector space, presented as linear evaluations on its dual. -/
theorem card_kernels {V K L : Type*} [AddCommGroup V] [Field K] [Field L]
    [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    [Algebra (ZMod p) K] [CharP K p] [Infinite K] [Algebra K L] [Module (ZMod p) L]
    (hp : Odd p) {T : L} (hT : Transcendental K T)
    (forms : ℕ → Module.Dual (ZMod p) V) (bad : Finset ℕ)
    (hne : ∀ k ∈ Ico 1 (p ^ r), forms k ≠ 0)
    (hrow : ∀ n, 0 < n → n < p ^ r → n ∉ bad →
      ∃ ψ : Module.Dual (ZMod p) V, ψ ≠ 0 ∧
      ∀ x y : Module.Dual (ZMod p) V →ₗ[ZMod p] L, x ψ ≠ 0 →
        (∀ k ∈ Icc 1 n, x (forms k) ≠ 0) →
        (∑ k ∈ Icc 1 n,
          algebraMap (ZMod p) K ((-1 : ZMod p) ^ k * (n.choose k : ZMod p)) •
            (y (forms k) / x (forms k))) = -(y ψ / x ψ)) :
    ((Ico 1 (p ^ r)).image fun k => LinearMap.ker (forms k)).card ≤ bound r bad.card := by
  obtain ⟨u, hu⟩ := embed_in_extension (p := p) (K := K) (V := Module.Dual (ZMod p) V)
  let pole := fun k => slope u (forms k)
  refine le_trans ?_ (card_poles (r := r) hp hT pole bad ?_)
  · apply card_image_le_of_fibers
    intro i hi j hj h
    exact ker_eq_of_slope_eq u hu (hne i hi) (hne j hj) h
  · intro n hn hn' hnb
    obtain ⟨ψ,hψ,hs⟩ := hrow n hn hn' hnb
    refine ⟨slope u ψ, ?_⟩
    have hek : ∀ k ∈ Icc 1 n, forms k ≠ 0 := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
      exact hne k (mem_Ico.mpr ⟨hlo, lt_of_le_of_lt hhi hn'⟩)
    specialize hs (evalX u T) (evalY u) (eval_ratio u hu hT hψ).1
      (fun k hk => (eval_ratio u hu hT (hek k hk)).1)
    rw [(eval_ratio u hu hT hψ).2] at hs
    rw [← hs]
    apply sum_congr rfl
    intro k hk
    exact congrArg (fun z : L =>
      algebraMap (ZMod p) K ((-1 : ZMod p) ^ k * (n.choose k : ZMod p)) • z)
      (eval_ratio u hu hT (hek k hk)).2.symm

end Kourovka1489.Digits
