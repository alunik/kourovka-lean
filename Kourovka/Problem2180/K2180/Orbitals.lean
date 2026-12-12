import K2180.Colored
import K2180.InflationVivid

/-! The order of monochromatic blocks. Merge fixed points precisely
when every intervening point is fixed. A moving block is the convex
hull of any one orbit in it. -/
namespace K2180.Inflation.Blocks
open Set
noncomputable section
variable {X : Type} [LinearOrder X] (f : X ≃o X)

def paint (x : X) := cmp (f x) x
def Span (x y : X) := (∃ m : ℤ, (f^m) x ≤ y) ∧ (∃ n : ℤ, y ≤ (f^n) x)
def Still (x y : X) := ∀ z ∈ uIcc x y, f z = z
def Same (x y : X) := Span f x y ∨ Still f x y

theorem step (m n : ℤ) (x : X) : (f^(m+n)) x = (f^m) ((f^n) x) := by
  rw [zpow_add]; rfl

theorem reverse (m : ℤ) (x : X) : (f^(-m)) ((f^m) x) = x := by
  rw [← step,neg_add_cancel,zpow_zero]; rfl

theorem commute (m : ℤ) (x : X) : f ((f^m) x) = (f^m) (f x) := by
  have e := step f 1 m x
  rw [add_comm,step,zpow_one] at e
  exact e.symm

theorem stay {x : X} (h : f x = x) (n : ℤ) : (f^n) x = x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i ih => rw [step,zpow_one,h,ih]
  | pred i ih =>
    rw [sub_eq_add_neg,step,zpow_neg_one]
    have he : f⁻¹ x = x := f.injective ((f.apply_symm_apply x).trans h.symm)
    rwa [he]

variable {f} {x y z : X}

theorem Span.refl (f : X ≃o X) (x : X) : Span f x x :=
  ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

theorem Span.symm (h : Span f x y) : Span f y x := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  exact ⟨⟨-n,((f^(-n)).monotone b).trans_eq (reverse f _ _)⟩,
    ⟨-m,(reverse f m x).symm.trans_le ((f^(-m)).monotone a)⟩⟩

theorem Span.trans (h : Span f x y) (k : Span f y z) : Span f x z := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  obtain ⟨⟨i,c⟩,⟨j,d⟩⟩ := k
  exact ⟨⟨i+m,by rw [step]; exact ((f^i).monotone a).trans c⟩,
    ⟨j+n,by rw [step]; exact d.trans ((f^j).monotone b)⟩⟩

theorem Span.fixed (h : Span f x y) (e : f x = x) : x = y := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  rw [stay f e] at a b
  exact le_antisymm a b

theorem Span.step_up (h : Span f x y) (e : x < f x) : y < f y := by
  by_contra! hn
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := h
  have all (i : ℤ) (hi : m ≤ i) : (f^i) x ≤ y := by
    have t : ∀ j : ℕ, (f^(m+(j:ℤ))) x ≤ y := by
      intro j
      induction j with
      | zero => simpa using a
      | succ n ih =>
        rw [Nat.cast_succ,← add_assoc,add_comm _ 1,step,zpow_one]
        exact (f.monotone ih).trans hn
    simpa only [show m+((i-m).toNat : ℤ) = i by omega] using t (i-m).toNat
  have mono : StrictMono (fun i : ℤ => (f^i) x) := by
    apply strictMono_int_of_lt_succ
    intro i
    rw [step,zpow_one]
    exact (f^i).strictMono e
  exact (mono (show n < max m n + 1 by omega)).not_ge
    ((all (max m n + 1) (by omega)).trans b)

theorem Span.step_down (h : Span f x y) (e : f x < x) : f y < y := by
  rcases lt_trichotomy (f y) y with k|k|k
  · exact k
  · exact (e.ne (by rwa [← h.symm.fixed k])).elim
  · exact (e.asymm (h.symm.step_up k)).elim

theorem Still.left (h : Still f x y) : f x = x := h _ left_mem_uIcc
theorem Still.right (h : Still f x y) : f y = y := h _ right_mem_uIcc

theorem Same.refl (f : X ≃o X) (x : X) : Same f x x := Or.inl (Span.refl _ _)

theorem Same.symm (h : Same f x y) : Same f y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  exact Or.inr (fun z hz => h z (by rwa [uIcc_comm]))

theorem Same.trans (h : Same f x y) (k : Same f y z) : Same f x z := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.trans k)
  · rw [← h.symm.fixed k.left]
    exact Or.inr k
  · rw [← k.fixed h.right]
    exact Or.inr h
  · right
    intro t ht
    rcases mem_uIcc.mp ht with ⟨a,b⟩|⟨a,b⟩ <;> rcases le_total t y with u|u
    · exact h _ (mem_uIcc.mpr (.inl ⟨a,u⟩))
    · exact k _ (mem_uIcc.mpr (.inl ⟨u,b⟩))
    · exact k _ (mem_uIcc.mpr (.inr ⟨a,u⟩))
    · exact h _ (mem_uIcc.mpr (.inr ⟨u,b⟩))

theorem Same.color (h : Same f x y) : paint f x = paint f y := by
  unfold paint
  rcases h with h|h
  · rcases lt_trichotomy (f x) x with a|a|a
    · have b := h.step_down a
      rw [← cmp_eq_lt_iff] at a b
      exact a.trans b.symm
    · rw [h.fixed a]
    · have b := h.step_up a
      rw [← cmp_eq_gt_iff] at a b
      exact a.trans b.symm
  rw [h.left,h.right,cmp_self_eq_eq,cmp_self_eq_eq]

theorem Same.convex (h : Same f x z) (a : x ≤ y) (b : y ≤ z) : Same f x y := by
  rcases h with ⟨_,⟨n,d⟩⟩|h
  · exact .inl ⟨⟨0,by simpa using a⟩,⟨n,b.trans d⟩⟩
  right
  intro t ht
  rw [uIcc_of_le a] at ht
  exact h t (by rw [uIcc_of_le (a.trans b)]; exact ⟨ht.1,ht.2.trans b⟩)

theorem Same.power (f : X ≃o X) (x : X) (n : ℤ) : Same f x ((f^n) x) :=
  Or.inl ⟨⟨n,le_rfl⟩,⟨n,le_rfl⟩⟩

def block (f : X ≃o X) (x : X) := {y | Same f x y}

def pick (S : {s : Set X // s.Nonempty}) : X := S.property.choose
def rep (f : X ≃o X) (x : X) : X := pick ⟨block f x,x,Same.refl f x⟩

theorem rep_eq (f : X ≃o X) (x : X) : Same f x (rep f x) :=
  Classical.choose_spec (show (block f x).Nonempty from ⟨x,Same.refl f x⟩)

theorem same_rep (h : Same f x y) : rep f x = rep f y := by
  have e : block f x = block f y := Set.ext fun t => ⟨h.symm.trans,h.trans⟩
  exact congrArg pick (Subtype.ext e : (⟨block f x,x,Same.refl f x⟩ : {s : Set X // s.Nonempty}) = ⟨block f y,y,Same.refl f y⟩)

theorem rep_iff : rep f x = rep f y ↔ Same f x y := by
  refine ⟨fun e => ?_,same_rep⟩
  have k := rep_eq f x
  rw [e] at k
  exact k.trans (rep_eq f y).symm

theorem ordered (a : x < y) (h : ¬ Same f x y) {u v : X}
    (p : Same f x u) (q : Same f y v) : u < v := by
  have b : u < y := lt_of_not_ge fun e => h (p.convex a.le e)
  exact lt_of_not_ge fun e => h (p.trans ((q.symm.convex e b.le).symm.trans q.symm))


abbrev Index (f : X ≃o X) := range (rep f)
def idx (f : X ≃o X) (x : X) : Index f := ⟨rep f x,x,rfl⟩
def tone (f : X ≃o X) (i : Index f) := paint f i.val
theorem idx_val (i : Index f) : idx f i.val = i := by
  obtain ⟨x,hx⟩ := i.property
  apply Subtype.ext
  change rep f i.val = _
  rw [← hx]
  exact same_rep (rep_eq f x).symm

theorem idx_same (f : X ≃o X) (x y : X) : idx f x = idx f y ↔ Same f x y :=
  Subtype.ext_iff.trans rep_iff

theorem tone_idx (f : X ≃o X) (x : X) : tone f (idx f x) = paint f x :=
  (rep_eq f x).color.symm

theorem idx_mono (f : X ≃o X) : Monotone (idx f) := by
  intro a b h
  by_cases he : Same f a b
  · exact ((idx_same _ _ _).mpr he).le
  have hlt := h.lt_of_ne (fun e => he (e ▸ Same.refl f a))
  exact (ordered hlt he (rep_eq f a) (rep_eq f b)).le

theorem between (h : Vivid f) {i j : Index f} (u : i < j) (c : Ordering) :
    ∃ k : Index f, i ≤ k ∧ k ≤ j ∧ tone f k = c := by
  have t : i.val < j.val := u
  have hn : ¬ Same f i.val j.val := by
    rw [← idx_same,idx_val,idx_val]
    exact u.ne
  have hp : ∀ n : ℤ, (f^n) i.val < j.val :=
    fun n => ordered t hn (Same.power _ _ n) (Same.refl _ _)
  have moved : ∃ w ∈ Icc i.val j.val, f w ≠ w := by
    by_contra! e
    apply hn
    right
    unfold Still
    rw [uIcc_of_le t.le]
    exact e
  obtain ⟨z,a,b,e⟩ := h.mixed _ _ hp moved c
  refine ⟨idx f z,?_,?_,(tone_idx _ _).trans e⟩
  · simpa only [idx_val] using idx_mono f a.le
  · simpa only [idx_val] using idx_mono f b.le

theorem fresh (a b : Ordering) : ∃ c : Ordering, a ≠ c ∧ b ≠ c := by
  cases a <;> cases b <;> decide

theorem middle (h : Vivid f) {i j : Index f} (u : i < j) :
    ∃ k : Index f, i < k ∧ k < j := by
  obtain ⟨c,a,b⟩ := fresh (tone f i) (tone f j)
  obtain ⟨k,v,w,t⟩ := between h u c
  exact ⟨k,v.lt_of_ne (fun e => a (e.symm ▸ t)),w.lt_of_ne (fun e => b (e ▸ t))⟩

theorem rich (h : Vivid f) : Colored.Rich (tone f) where
  lower i k := by
    obtain ⟨c,a,_⟩ := fresh (tone f i) k
    obtain ⟨x,hx,e⟩ := (h.sides i.val c).1
    have he : tone f (idx f x) = c := (tone_idx f x).trans e
    have lo : idx f x ≤ i := by simpa only [idx_val] using idx_mono f hx.le
    have lt := lo.lt_of_ne (fun e => a (e ▸ he))
    obtain ⟨y,hy,t⟩ := (h.sides x k).1
    exact ⟨idx f y,(idx_mono f hy.le).trans_lt lt,(tone_idx _ _).trans t⟩
  upper i k := by
    obtain ⟨c,a,_⟩ := fresh (tone f i) k
    obtain ⟨x,hx,e⟩ := (h.sides i.val c).2
    have he : tone f (idx f x) = c := (tone_idx f x).trans e
    have hi : i ≤ idx f x := by simpa only [idx_val] using idx_mono f hx.le
    have lt := hi.lt_of_ne (fun e => a (e.symm ▸ he))
    obtain ⟨y,hy,t⟩ := (h.sides x k).2
    exact ⟨idx f y,lt.trans_le (idx_mono f hy.le),(tone_idx _ _).trans t⟩
  between i j u k := by
    obtain ⟨p,a,b⟩ := middle h u
    obtain ⟨q,v,w⟩ := middle h b
    obtain ⟨z,d,e,t⟩ := between h v k
    exact ⟨z,a.trans_le d,e.trans_lt w,t⟩

#print axioms rich
end
end K2180.Inflation.Blocks
