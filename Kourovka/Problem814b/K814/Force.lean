import K814.Pair
import K814.GapSeed
namespace K814

def HeisWitness : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Group.FG H) (r : H → H → Prop) (a b c : H),
    LN H ∧ ISeries r ∧ a ≠ 1 ∧ c ≠ 1 ∧ Commute a c ∧ c = a*b*a⁻¹*b⁻¹

private theorem bracket (fa : FiniteAmalgam) (he : HeisWitness)
    {G : Type} [Group G] [Group.FG G] (h : LN G)
    {r : G → G → Prop} (s : ISeries r) (x y : G) (hxy : ¬ r x y) (hy : y ≠ 1)
    (cxy : Commute x y) :
    ∃ (W : Type) (_ : Group W) (_ : Group.FG W) (t : W → W → Prop) (f : G →* W),
      LN W ∧ ISeries t ∧ Function.Injective f ∧ (∀ u v, t (f u) (f v) ↔ r u v) ∧
      ∀ q : W → W → Prop, ISeries q → ¬ q (f x) (f y) := by
  obtain ⟨H,_,_,u,a,b,c,ln,su,ha,hc,cac,eq⟩ := he
  have hac : ¬ u a c := eq.symm ▸ su.central a b ha
  obtain ⟨i,io⟩ := pairOrder s cxy hxy hy
  obtain ⟨j,jo⟩ := pairOrder su cac hac hc
  obtain ⟨W,_,_,t,f,g,lw,st,fi,gi,fg,hf,_⟩ :=
    fa h ln r u s su _ _ i j (fun p q => (io p q).trans (jo p q).symm)
  refine ⟨W,inferInstance,inferInstance,t,f,lw,st,fi,hf,?_⟩
  intro q sq
  have hx : f x = g a := by
    simpa [pairHom] using fg (Multiplicative.ofAdd 1,1)
  have hy' : f y = g c := by
    simpa [pairHom] using fg (1,Multiplicative.ofAdd 1)
  rw [hx,hy',eq,map_mul,map_mul,map_mul,map_inv,map_inv]
  exact sq.central _ _ (fun e => ha (gi (e.trans (map_one g).symm)))

private theorem betweenMark {G : Type} [Group G] {r : G → G → Prop} (s : ISeries r)
    (a b : G) (hba : ¬r b a) :
    ∃ q : G × Multiplicative ℤ → G × Multiplicative ℤ → Prop, ISeries q ∧
    (∀ x y : G, q (x,1) (y,1) ↔ r x y) ∧
    ¬ q (b,1) (1,Multiplicative.ofAdd 1) ∧ ¬ q (1,Multiplicative.ofAdd 1) (a,1) := by
  have hb : b ≠ 1 := by rintro rfl; exact hba (s.bot a)
  obtain ⟨U, inst, p, f, sp, ker, keep, _⟩ := truncate s b hb
  obtain ⟨q, sq, qeq, qtop⟩ := extraTop s
  let F := f.comp (MonoidHom.fst G (Multiplicative ℤ))
  let g := MonoidHom.id (G × Multiplicative ℤ)
  let t := lexRel p q F g
  have st : ISeries t := lex_series sp sq F g (fun _ _ hg => hg)
  have low {x y : G × Multiplicative ℤ} (hy : F y = 1) :
      t x y ↔ F x = 1 ∧ q x y := by
    simp only [t, lexRel, ite_eq_left hy]
    exact Iff.rfl
  refine ⟨t,st,?_,?_,?_⟩
  · intro x y
    by_cases hy : f y = 1
    · rw [low (show F (y,1) = 1 from hy), qeq]
      exact ⟨And.right, fun hr => ⟨(ker x).mpr (fun hbx => (ker y).mp hy
        (s.trans hbx hr)), hr⟩⟩
    · have hn : F (y,1) ≠ 1 := hy
      simp only [t,lexRel,ite_eq_right hn]
      exact keep x y hy
  · intro h
    exact (ker b).mp ((low (show F (1,Multiplicative.ofAdd 1) = 1 from map_one f)).mp h).1
      (s.refl b)
  · exact fun h => (qtop a).2 ((low (show F (a,1) = 1 from (ker a).mpr hba)).mp h).2

theorem force_pair (fa : FiniteAmalgam) (he : HeisWitness) : ForcePair := by
  intro G _ _ h r s a b _ hba
  by_cases ha : a = 1
  · subst a
    exact ⟨G,inferInstance,inferInstance,r,MonoidHom.id G,h,s,Function.injective_id,fun _ _ => Iff.rfl,
      fun q sq h' => hba ((sq.sep b h').symm ▸ s.refl 1)⟩
  obtain ⟨q,sq,orig,hb,hm⟩ := betweenMark s a b hba
  let m : G × Multiplicative ℤ := (1,Multiplicative.ofAdd 1)
  have comm (u : G) : Commute (u, (1 : Multiplicative ℤ)) m := by
    show (u,1)*m = m*(u,1)
    simp [m]
  have mn : m ≠ 1 := fun e => one_ne_zero (α := ℤ) (congrArg (fun v => v.2.toAdd) e)
  obtain ⟨W,_,_,t,f,lw,st,fi,hf,fb⟩ := bracket fa he (ln_int h) sq (b,1) m hb mn (comm b)
  have an : f (a,1) ≠ 1 := fun e => ha (congrArg Prod.fst (fi (e.trans (map_one f).symm)))
  obtain ⟨V,_,_,u,g,lv,su,gi,hg,ga⟩ := bracket fa he lw st (f m) (f (a,1))
    (mt (hf _ _).mp hm) an ((comm a).symm.map f)
  let k := (g.comp f).comp (MonoidHom.inl G (Multiplicative ℤ))
  have ki : Function.Injective k := fun _ _ e => congrArg Prod.fst (fi (gi e))
  refine ⟨V,inferInstance,inferInstance,u,k,lv,su,ki,fun x y => (hg _ _).trans ((hf _ _).trans (orig x y)),?_⟩
  intro v sv h'
  have h₁ := fb _ (sv.pull g gi)
  have h₂ := ga v sv
  exact h₁ (sv.trans h' ((sv.total _ _).resolve_right h₂))

end K814
