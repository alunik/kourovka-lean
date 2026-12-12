import K2180.InflationArrows
import K2180.Register

/-! A countable registry of charts and lines admits a simultaneous cover.
Every chart is represented on its successive compact subintervals. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set Filter Topology Function Sheets
open scoped Classical

theorem Signed.inv {a : Perm} (h : Signed a) : Signed (a⁻¹ : Perm) := by
  rcases h with m | m
  · left; intro x y k
    apply m.lt_iff_lt.mp
    change a (a.symm x) < a (a.symm y)
    simpa using k
  · right; intro x y k
    apply m.lt_iff_gt.mp
    change a (a.symm x) < a (a.symm y)
    simpa using k

theorem Signed.mul {a b : Perm} (h : Signed a) (k : Signed b) : Signed (a*b : Perm) := by
  rcases h with f|f <;> rcases k with g|g
  · exact .inl (f.comp g)
  · exact .inr (f.comp_strictAnti g)
  · exact .inr (f.comp_strictMono g)
  · exact .inl (f.comp g)

theorem signed_closure {S : Set Perm} (hS : ∀ a ∈ S, Signed a) :
    SignedGroup (Subgroup.closure S) := by
  intro g
  exact Subgroup.closure_induction (p := fun a : Perm => fun _ => Signed a)
    hS (.inl strictMono_id) (fun _ _ _ _ ha hb => Signed.mul ha hb)
    (fun _ _ ha => Signed.inv ha) g.property

theorem countable_closure {S : Set Perm} (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  let T := S ∪ Inv.inv '' S
  have hT : T.Countable := hS.union (hS.image _)
  letI : Countable T := hT.to_subtype
  have inv (t : T) : t.val⁻¹ ∈ T := by
    rcases t with ⟨t,ht | ⟨u,hu,rfl⟩⟩
    · exact Or.inr ⟨t,ht,rfl⟩
    · exact Or.inl (show (u⁻¹)⁻¹ ∈ S from by rwa [inv_inv])
  let w := fun (l : List T) => (l.map Subtype.val).prod
  have app (l r : List T) : w (l++r) = w l * w r := by simp [w]
  have rev (l : List T) : ∃ r, w r = (w l)⁻¹ := by
    induction l with
    | nil => exact ⟨[],by simp [w]⟩
    | cons a l ih =>
      obtain ⟨r,hr⟩ := ih
      refine ⟨r++[⟨_,inv a⟩],?_⟩
      rw [app,hr]
      simp [w]
  have h : (Subgroup.closure S : Set Perm) ⊆ range w := by
    intro a ha
    refine Subgroup.closure_induction (p := fun a _ => a ∈ range w) ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact ⟨[⟨x,.inl hx⟩],by simp [w]⟩
    · exact ⟨[],rfl⟩
    · rintro _ _ _ _ ⟨l,rfl⟩ ⟨r,rfl⟩
      exact ⟨l++r,app l r⟩
    · rintro _ _ ⟨l,rfl⟩
      exact rev l
  exact ((countable_range w).mono h).to_subtype

theorem increasing_extension (f : ℝ → ℝ) (hf : StrictMono f) (hc : Continuous f) (n : ℕ) :
    ∃ g : Perm, StrictMono g ∧ EqOn f g (Ioo (-(n:ℝ)) n) := by
  let u := fun x : ℝ => f x + min (x+n) 0 + max (x-n) 0
  have hm : StrictMono u := by
    intro x y h
    have e := min_le_min (show x+n ≤ y+n by linarith) (le_refl (0:ℝ))
    have q := max_le_max (show x-n ≤ y-n by linarith) (le_refl (0:ℝ))
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (hf h) e) q
  have hu : Continuous u := by unfold u; fun_prop
  have onto : Surjective u := by
    intro y
    let x := min (y-f 0-n) 0
    let z := max (y-f 0+n) 0
    have h : y ∈ Icc (u x) (u z) := by
      have hn : (0:ℝ) ≤ n := by positivity
      have hx : x ≤ 0 := min_le_right _ _
      have hz : 0 ≤ z := le_max_right _ _
      have ex : x ≤ y - f 0 - n := min_le_left _ _
      have ez : y - f 0 + n ≤ z := le_max_left _ _
      unfold u
      rw [max_eq_right (show x-n ≤ 0 by linarith),min_eq_right (show 0 ≤ z+n by linarith)]
      constructor
      · linarith [hf.monotone hx,min_le_left (x+(n:ℝ)) 0]
      · linarith [hf.monotone hz,le_max_left (z-(n:ℝ)) 0]
    exact intermediate_value_univ _ _ hu h
  let e := StrictMono.orderIsoOfSurjective u hm onto
  refine ⟨e.toEquiv,hm,?_⟩
  intro x hx
  change f x = u x
  simp [u,min_eq_right (show 0 ≤ x+n by linarith [hx.1]),
    max_eq_right (show x-n ≤ 0 by linarith [hx.2])]

theorem chart_extension (c : Recursion.Chart) (n : ℕ) :
    ∃ g : Perm, Signed g ∧ EqOn c g (Ioo (-(n:ℝ)) n) := by
  rcases c.sign with hm | ha
  · obtain ⟨g,hg,k⟩ := increasing_extension c hm c.cont n
    exact ⟨g,.inl hg,k⟩
  · obtain ⟨g,hg,k⟩ := increasing_extension (fun x => -c x)
      (fun _ _ h => neg_lt_neg (ha h)) c.cont.neg n
    refine ⟨g.trans (Equiv.neg ℝ),.inr (fun _ _ h => neg_lt_neg (hg h)),?_⟩
    intro t ht
    change c t = -g t
    rw [← k ht,neg_neg]

structure Registry (R : Register) (G : Subgroup Perm) : Prop where
  signed : SignedGroup G
  grid : AllGrid G
  admits : ∀ c ∈ R.charts, Admits G c
  contains : ∀ f ∈ R.lines, f.toEquiv ∈ G

theorem registry (R : Register) :
    ∃ G : Subgroup Perm, Countable G ∧ Registry R G := by
  letI : Countable R.charts := R.small.to_subtype
  letI : Countable R.lines := R.few.to_subtype
  choose d hd he using fun i : R.charts × ℕ => chart_extension i.1.val i.2
  let f := fun i : R.lines => i.val.toEquiv
  let S := (range shift ∪ range flip) ∪ (range d ∪ range f)
  have hS : S.Countable := ((countable_range _).union (countable_range _)).union
    ((countable_range _).union (countable_range _))
  refine ⟨Subgroup.closure S,countable_closure hS,⟨signed_closure ?_,?_,?_,?_⟩⟩
  · rintro _ ((⟨n,rfl⟩|⟨n,rfl⟩)|(⟨i,rfl⟩|⟨i,rfl⟩))
    · exact .inl (by intro x y h; rw [shift_val,shift_val]; linarith)
    · exact .inr (by intro x y h; rw [flip_val,flip_val]; linarith)
    · exact hd i
    · exact .inl i.val.strictMono
  · intro n
    exact ⟨Subgroup.subset_closure (.inl (.inl ⟨n,rfl⟩)),
      Subgroup.subset_closure (.inl (.inr ⟨n,rfl⟩))⟩
  · intro c hc p
    obtain ⟨n,hn⟩ := exists_nat_gt |p|
    obtain ⟨l,r⟩ := abs_lt.mp hn
    let i : R.charts × ℕ := (⟨c,hc⟩,n)
    refine ⟨⟨d i,Subgroup.subset_closure (.inr (.inl ⟨i,rfl⟩))⟩,?_⟩
    filter_upwards [Ioo_mem_nhds l r] with x hx
    exact he i hx
  · intro u hu
    exact Subgroup.subset_closure (.inr (.inr ⟨⟨u,hu⟩,rfl⟩))

theorem interval_strict {a b : ℝ} (h : a < b) :
    StrictMono (Recursion.Chart.interval a b h).fn := by
  intro x y hxy
  have h₁ : (orderIsoIooNegOneOne ℝ x : ℝ) < (orderIsoIooNegOneOne ℝ y : ℝ) :=
    (orderIsoIooNegOneOne ℝ).strictMono hxy
  exact div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)) (a+b)) (by norm_num : (0:ℝ) < 2)

variable {G : Subgroup Perm} {R : Register} {A : Cloud G} {C : Cocycle G}

theorem Registry.lifted (B : Registry R G) (L : Realization A C)
    (N : L.Normalized B.grid) : R.Lifted (L.cover B.signed N) :=
  ⟨fun c h => L.chart_lift B.signed (B.admits c h),
   fun f h => ⟨_,L.line_lift f (B.contains f h)⟩⟩

theorem Realization.root (L : Realization A C) (x : ℝ) (hx : x ∈ A.E) :
    ∃ c : Recursion.Chart, StrictMono c.fn ∧ ∀ t, L.π (c t) = x := by
  let i : A.E := ⟨x,hx⟩
  let a := L.chart.e (A.pt i false 0)
  let b := L.chart.e (A.pt i true 0)
  have h : a < b := L.chart.strict (A.lower i 0 0)
  have ha : L.π a = x := L.down _
  have hb : L.π b = x := L.down _
  refine ⟨Recursion.Chart.interval a b h,interval_strict h,fun t => ?_⟩
  obtain ⟨l,r⟩ := Recursion.Chart.interval_mem a b h t
  exact le_antisymm ((L.mono r.le).trans_eq hb) (ha.symm.trans_le (L.mono l.le))

theorem enlarge (R : Register) (x : ℝ) :
    ∃ L : Cover, R.Lifted L ∧ ∃ c : Recursion.Chart, StrictMono c.fn ∧ ∀ t, L.π (c t) = x := by
  obtain ⟨G,hG,B⟩ := registry R
  letI := hG
  obtain ⟨A,ha⟩ := Cloud.exists_cloud G {x} (countable_singleton x)
  obtain ⟨L,N⟩ := Realization.normalized_exists A (plain G) B.signed B.grid
  exact ⟨L.cover B.signed N,B.lifted L N,L.root x (ha rfl)⟩

#print axioms enlarge
end K2180.Inflation
