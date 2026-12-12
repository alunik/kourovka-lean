import K2180.Orbitals

/-! Conjugacy on a moving block via a half-open fundamental interval. -/
namespace K2180.Inflation.Blocks
open Set
noncomputable section
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {f : X ≃o X} {g : Y ≃o Y} {x : X} {y : Y}

lemma ico_iso [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]
    {x' : X} {y' : Y} (hx : x < x') (hy : y < y') :
    Nonempty (Ico x x' ≃o Ico y y') := by
  haveI : Nonempty (Ioo x x') := (show (Ioo x x').Nonempty from exists_between hx).to_subtype
  haveI : Nonempty (Ioo y y') := (show (Ioo y y').Nonempty from exists_between hy).to_subtype
  obtain ⟨e⟩ := Order.iso_of_countable_dense (α := Ioo x x') (β := Ioo y y')
  let a : Ico x x' → Ico y y' := fun z =>
    if h : x < z.val then
      let t := e ⟨z.val,h,z.property.2⟩
      ⟨t.val,t.property.1.le,t.property.2⟩
    else ⟨y,le_rfl,hy⟩
  have ha : StrictMono a := by
    intro u v h
    have hv := u.property.1.trans_lt (show u.val < v.val from h)
    simp only [a,dif_pos hv]
    by_cases hu : x < u.val
    · rw [dif_pos hu]
      exact e.strictMono (show (⟨u.val,hu,u.property.2⟩ : Ioo x x') <
        ⟨v.val,hv,v.property.2⟩ from h)
    · rw [dif_neg hu]
      exact (e ⟨v.val,hv,v.property.2⟩).property.1
  refine ⟨StrictMono.orderIsoOfSurjective a ha ?_⟩
  rintro ⟨z,hz,kz⟩
  rcases hz.eq_or_lt with rfl|h
  · exact ⟨⟨x,le_rfl,hx⟩,by simp [a]⟩
  obtain ⟨⟨w,hw,kw⟩,he⟩ := e.surjective ⟨z,h,kz⟩
  refine ⟨⟨w,hw.le,kw⟩,Subtype.ext ?_⟩
  simpa only [a,dif_pos hw] using congrArg Subtype.val he

theorem orbit_mono (h : x < f x) : StrictMono (fun i : ℤ => (f^i) x) := by
  apply strictMono_int_of_lt_succ
  intro i
  rw [step,zpow_one]
  exact (f^i).strictMono h

theorem coordinates (h : x < f x) (full : ∀ z, Span f x z) (z : X) :
    ∃ i : ℤ, ∃ u : Ico x (f x), (f^i) u.val = z := by
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := full z
  have mn : m ≤ n := (orbit_mono h).le_iff_le.mp (a.trans b)
  let F := (Finset.Icc m n).filter (fun i => (f^i) x ≤ z)
  have he : F.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,mn⟩,a⟩⟩
  let i := F.max' he
  obtain ⟨mi,hi⟩ := Finset.mem_filter.mp (F.max'_mem he)
  have lo : (f^i) x ≤ z := hi
  have up : z < (f^(i+1)) x := by
    by_contra! hx
    have k : i + 1 ≤ n := (orbit_mono h).le_iff_le.mp (hx.trans b)
    have t : m ≤ i := (Finset.mem_Icc.mp mi).1
    have r : i+1 ≤ i := F.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,k⟩,hx⟩)
    omega
  rw [step,zpow_one] at up
  exact ⟨i,⟨(f^i).symm z,(f^i).le_symm_apply.mpr lo,(f^i).symm_apply_lt.mpr up⟩,
    (f^i).apply_symm_apply z⟩

lemma cmp_levels (h : x < f x) (i j : ℤ) (hi : i < j) (a b : Ico x (f x)) :
    (f^i) a.val < (f^j) b.val := by
  have l : (f^(i+1)) x ≤ (f^j) x := (orbit_mono h).monotone (by omega)
  rw [step,zpow_one] at l
  exact ((f^i).strictMono a.property.2).trans_le (l.trans ((f^j).monotone b.property.1))

theorem move_up [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y]
    (hx : x < f x) (hy : y < g y)
    (p : ∀ z, Span f x z) (q : ∀ z, Span g y z) :
    ∃ e : X ≃o Y, ∀ a, e (f a) = g (e a) := by
  obtain ⟨u⟩ := ico_iso hx hy
  choose n t e using coordinates hx p
  let F (a : X) := (g^n a) (u (t a)).val
  have formula (i : ℤ) (b : Ico x (f x)) : F ((f^i) b.val) = (g^i) (u b).val := by
    let a := (f^i) b.val
    have eq : (f^n a) (t a).val = (f^i) b.val := e a
    have hn : n a = i := by
      rcases lt_trichotomy (n a) i with h|h|h
      · exact ((cmp_levels hx _ _ h (t a) b).ne eq).elim
      · exact h
      · exact ((cmp_levels hx _ _ h b (t a)).ne eq.symm).elim
    rw [hn] at eq
    have ht : t a = b := Subtype.ext ((f^i).injective eq)
    change (g^n a) (u (t a)).val = _
    rw [hn,ht]
  have mono : StrictMono F := by
    intro a b hab
    have hh : (f^n a) (t a).val < (f^n b) (t b).val := by rwa [e,e]
    rcases lt_trichotomy (n a) (n b) with h|h|h
    · exact cmp_levels hy _ _ h (u (t a)) (u (t b))
    · rw [h] at hh
      unfold F
      rw [h]
      exact (g^n b).strictMono (u.strictMono (show t a < t b from (f^n b).lt_iff_lt.mp hh))
    · exact ((cmp_levels hx _ _ h (t b) (t a)).asymm hh).elim
  have onto : Function.Surjective F := by
    intro b
    obtain ⟨i,v,hv⟩ := coordinates hy q b
    obtain ⟨z,rfl⟩ := u.surjective v
    exact ⟨_,(formula i z).trans hv⟩
  refine ⟨StrictMono.orderIsoOfSurjective F mono onto,?_⟩
  intro a
  change F (f a) = g (F a)
  obtain ⟨i,b,rfl⟩ := coordinates hx p a
  rw [formula]
  have ep (z : X) : f ((f^i) z) = (f^(1+i)) z := by rw [step,zpow_one]
  rw [ep,formula,step,zpow_one]

#print axioms move_up
end
end K2180.Inflation.Blocks
