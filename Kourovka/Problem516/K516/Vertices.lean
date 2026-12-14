import K516.Plane
import K516.Graph

noncomputable section

namespace K516.Double
variable (P : Progressions)

abbrev Vertex := Option (Bool ⊕ Tag P)

inductive Link : Vertex P → Vertex P → Prop
  | bc : Link (some (.inl false)) (some (.inl true))
  | side (t : Tag P) : Link (some (.inl t.2)) (some (.inr t))
  | stable (t : Tag P) : Link (some (.inr t)) none

abbrev RA := PresentedGroup (commRels (Link P))
abbrev Ambient := Orbit.H (V P)

def name : Vertex P → Ambient P
  | none => Orbit.e (V P) 1
  | some (.inl false) => Orbit.base (V P) (tr P 1 0)
  | some (.inl true) => Orbit.base (V P) (tr P 0 1)
  | some (.inr t) => Orbit.base (V P) (letter P t)

theorem sideComm (t : Tag P) :
    Commute (shadow (tr P 1 0) (tr P 0 1) t.2) (letter P t) := by
  let d := Multiplicative.ofAdd (if t.2 then ((0:ℤ),(1:ℤ)) else (1,0))
  have hd : shadow (tr P 1 0) (tr P 0 1) t.2 =
      (SemidirectProduct.inr d : J P) := by unfold shadow d; split <;> rfl
  have he : delta P d t = 0 := by simp [delta,d]; split <;> rfl
  have hf := SemidirectProduct.inl_aut (φ := act P) d (FreeGroup.of (t, (0:ℤ)))
  rw [act_of,he, zero_add,map_inv] at hf
  rw [hd,letter]
  exact (mul_inv_eq_iff_eq_mul.mp hf.symm)

theorem name_comm {i j : Vertex P} (h : Link P i j) : Commute (name P i) (name P j) := by
  cases h with
  | bc =>
    have hc : Commute (tr P 1 0) (tr P 0 1) := (Commute.all _ _).map SemidirectProduct.inr
    exact hc.map (Orbit.base (V P))
  | side t =>
    rcases t with ⟨i,s⟩
    cases s
    · exact (sideComm P (i,false)).map (Orbit.base (V P))
    · exact (sideComm P (i,true)).map (Orbit.base (V P))
  | stable t =>
    exact Orbit.comm_base _ _ (Subgroup.subset_closure (Set.mem_range_self t))

def toAmbient : RA P →* Ambient P := PresentedGroup.toGroup (f := name P) (by
  rintro _ ⟨i,j,h,rfl⟩
  rw [map_commutatorElement,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,
    commutatorElement_eq_one_iff_commute]
  exact name_comm P h)

@[simp] theorem toAmbient_of (v : Vertex P) : toAmbient P (PresentedGroup.of v) = name P v :=
  PresentedGroup.toGroup.of _

def col (s : Bool) : RA P := PresentedGroup.of (some (.inl s))
def lab (t : Tag P) : RA P := PresentedGroup.of (some (.inr t))
def last : RA P := PresentedGroup.of none

def intoGraph : J P →* RA P := extendJ (col P false) (col P true)
  (Graph.of_comm _ (Link.bc (P := P))) (lab P) (by
    rintro ⟨i,s⟩
    cases s
    · exact Graph.of_comm _ (Link.side (P := P) (i,false))
    · exact Graph.of_comm _ (Link.side (P := P) (i,true)))

@[simp] theorem into_tr (x y : ℤ) : intoGraph P (tr P x y) =
    col P false ^ x * col P true ^ y := extendJ_tr _ _ _ _ _ _ _

@[simp] theorem into_letter (t : Tag P) : intoGraph P (letter P t) = lab P t :=
  extendJ_letter _ _ _ _ _ _

theorem central (v : J P) (hv : v ∈ V P) : Commute (intoGraph P v) (last P) := by
  have h : V P ≤ (Subgroup.centralizer {last P}).comap (intoGraph P) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨t,rfl⟩
    rw [SetLike.mem_coe,Subgroup.mem_comap,Subgroup.mem_centralizer_singleton_iff,into_letter]
    exact (Graph.of_comm _ (Link.stable (P := P) t)).eq
  exact Subgroup.mem_centralizer_singleton_iff.mp (h hv)

def fromAmbient : Ambient P →* RA P :=
  Orbit.extend _ (intoGraph P) (last P) (central P)

@[simp] theorem from_base (g : J P) :
    fromAmbient P (Orbit.base (V P) g) = intoGraph P g := Orbit.extend_base _ _ _ _ _

@[simp] theorem from_one : fromAmbient P (Orbit.e (V P) 1) = last P := Orbit.extend_one _ _ _ _

theorem from_name (v : Vertex P) : fromAmbient P (name P v) = PresentedGroup.of v := by
  rcases v with _ | (s | t)
  · exact from_one P
  · cases s <;> simp [name,col]
  · simp [name,lab]

theorem axes (m n : ℤ) : tr P 1 0 ^ m * tr P 0 1 ^ n = tr P m n := by
  unfold tr
  rw [← map_zpow (SemidirectProduct.inr (φ := act P)), ← map_zpow (SemidirectProduct.inr (φ := act P)), ← map_mul]
  apply congrArg (SemidirectProduct.inr (φ := act P))
  apply Multiplicative.toAdd.injective
  simp

theorem to_into : (toAmbient P).comp (intoGraph P) = Orbit.base (V P) := by
  let f := (toAmbient P).comp (intoGraph P)
  have htr (m n : ℤ) : f (tr P m n) = Orbit.base (V P) (tr P m n) := by
    simp only [f, MonoidHom.comp_apply,into_tr,map_mul,map_zpow,col,toAmbient_of,name]
    rw [← map_zpow,← map_zpow,← map_mul,axes]
  have hd (d : D) : f (SemidirectProduct.inr d) = Orbit.base (V P) (SemidirectProduct.inr d) :=
    htr d.toAdd.1 d.toAdd.2
  have hl (t : Tag P) : f (letter P t) = Orbit.base (V P) (letter P t) := by
    simp [f,lab,name]
  apply SemidirectProduct.hom_ext _ (MonoidHom.ext hd)
  apply FreeGroup.ext_hom
  rintro ⟨t,m⟩
  let d := Multiplicative.ofAdd (m,m)
  have he : delta P d t = m := by simp [delta,d]
  have heq := SemidirectProduct.inl_aut (φ := act P) d (FreeGroup.of (t, (0:ℤ)))
  rw [act_of,he,zero_add] at heq
  change f (SemidirectProduct.inl (FreeGroup.of (t,m))) = _
  simp only [MonoidHom.comp_apply,heq,map_mul,hd,show
    f (SemidirectProduct.inl (FreeGroup.of (t,(0:ℤ)))) = _ from hl t]
  rfl

def equivGraph : RA P ≃* Ambient P := MonoidHom.toMulEquiv (toAmbient P) (fromAmbient P)
  (by
    apply PresentedGroup.ext
    intro v
    simpa only [MonoidHom.comp_apply, toAmbient_of, MonoidHom.id_apply] using from_name P v)
  (by
    apply Orbit.hom_ext
    · ext1 z
      simp only [MonoidHom.comp_apply,from_base,MonoidHom.id_apply]
      exact DFunLike.congr_fun (to_into P) z
    · simp [last,name])

theorem linear_ambient : ComplexLinear (Ambient P) := by
  obtain ⟨n,ρ,hρ⟩ := linear_graph (Link P)
  exact ⟨n, ρ.comp (equivGraph P).symm.toMonoidHom,hρ.comp (equivGraph P).symm.injective⟩

open scoped commutatorElement in
theorem fp_ambient : Group.IsFinitelyPresented (Ambient P) := by
  have hf : (commRels (Link P)).Finite := by
    apply (Set.finite_range (fun t : Vertex P × Vertex P =>
      ⁅FreeGroup.of t.1, FreeGroup.of t.2⁆)).subset
    rintro _ ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  let _ := hf.to_subtype
  exact Group.IsFinitelyPresented.equiv (equivGraph P)

theorem countable_ambient : Countable (Ambient P) :=
  ((equivGraph P).surjective.comp (PresentedGroup.mk_surjective (commRels (Link P)))).countable

end K516.Double
