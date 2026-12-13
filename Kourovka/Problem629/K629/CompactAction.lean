import K629.CompactBasic

set_option autoImplicit false
noncomputable section
namespace K629.CompactModel

/-- The action of the sign of the determinant on the circle. -/
def ε (b : B) : T →+ T :=
  if ω (b.val e1) (b.val e2) = 1 then AddMonoidHom.id T else -(AddMonoidHom.id T)

lemma ε_pos {b : B} (h : ∀ x y, ω (b.val x) (b.val y) = ω x y) (t : T) :
    ε b t = t := by
  have hh : ω (b.val e1) (b.val e2) = 1 := (h e1 e2).trans (by simp [ω,e1,e2])
  simp [ε,hh]

lemma ε_neg {b : B} (h : ∀ x y, ω (b.val x) (b.val y) = -ω x y) (t : T) :
    ε b t = -t := by
  have hh : ω (b.val e1) (b.val e2) = -1 := (h e1 e2).trans (by simp [ω,e1,e2])
  have hne : (-1 : F) ≠ 1 := by decide
  simp [ε, hh, hne]

lemma ε_cont (b : B) : Continuous (ε b) := by
  unfold ε
  split
  · exact continuous_id
  · exact continuous_id.neg

lemma ε_β (b : B) (x y : V) : ε b (β x y) = β (b.val x) (b.val y) := by
  rcases b.property with h|h
  · rw [ε_pos h]; unfold β; rw [h]
  · rw [ε_neg h]; unfold β; rw [h, map_neg]

@[simp] lemma ε_one (t : T) : ε 1 t = t := ε_pos (fun _ _ => rfl) t

lemma ε_mul (a b : B) (t : T) : ε (a*b) t = ε a (ε b t) := by
  rcases a.property with ha | ha <;> rcases b.property with hb | hb
  · rw [ε_pos (b := a*b) (fun x y => (ha _ _).trans (hb x y)), ε_pos ha, ε_pos hb]
  · rw [ε_neg (b := a*b) (fun x y => (ha _ _).trans (hb x y)), ε_pos ha, ε_neg hb]
  · rw [ε_neg (b := a*b) (fun x y => (ha _ _).trans (congrArg Neg.neg (hb x y))),
        ε_neg ha, ε_pos hb]
  · rw [ε_pos (b := a*b) (fun x y => (ha (b.val x) (b.val y)).trans (by rw [hb,neg_neg])),
        ε_neg ha, ε_neg hb, neg_neg]

/-- The translation coordinate parametrizes the full group of linear central twists. -/
def act (a : A) (x : K) : K :=
  ⟨a.b.val x.v, ε a.b x.t + β a.v (a.b.val x.v)⟩

lemma act_map (a : A) (x y : K) : act a (x*y) = act a x * act a y := by
  apply K.ext
  · change a.b.val (x.v+y.v) = _
    exact map_add a.b.val _ _
  · change ε a.b (x.t+y.t+β x.v y.v) + β a.v (a.b.val (x.v+y.v)) =
      (ε a.b x.t + β a.v (a.b.val x.v)) + (ε a.b y.t + β a.v (a.b.val y.v)) +
      β (a.b.val x.v) (a.b.val y.v)
    rw [map_add, map_add, map_add, ε_β, β_right]
    abel

lemma act_cont (a : A) : Continuous (act a) := by
  have h : Continuous (fun x : K => a.b.val x.v) :=
    (continuous_of_discreteTopology (f := a.b.val)).comp cont_v
  have hβ : Continuous (fun x : K => β a.v (a.b.val x.v)) :=
    (continuous_of_discreteTopology (f := β a.v)).comp h
  exact cont_K h (((ε_cont a.b).comp cont_t).add hβ)

lemma act_one (x : K) : act 1 x = x := by
  apply K.ext
  · rfl
  · change ε 1 x.t + β 0 x.v = x.t
    simp

lemma act_mul (a b : A) (x : K) : act (a*b) x = act a (act b x) := by
  apply K.ext
  · rfl
  · change ε (a.b*b.b) x.t + β (a.v + a.b.val b.v) (a.b.val (b.b.val x.v)) =
      ε a.b (ε b.b x.t + β b.v (b.b.val x.v)) + β a.v (a.b.val (b.b.val x.v))
    rw [ε_mul, map_add, ε_β, β_left]
    abel

def action (a : A) : K ≃ₜ* K where
  toFun := act a
  invFun := act a⁻¹
  left_inv x := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by rw [← act_mul,mul_inv_cancel,act_one]
  map_mul' := act_map a
  continuous_toFun := act_cont a
  continuous_invFun := act_cont a⁻¹

lemma action_inj : Function.Injective action := by
  intro a b h
  have hb : a.b = b.b := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    exact congrArg K.v (DFunLike.congr_fun h (sec x))
  refine A.ext (β_sep ?_) hb
  intro u
  obtain ⟨x,rfl⟩ := b.b.val.surjective u
  have hh : ε a.b 0 + β a.v (a.b.val x) = ε b.b 0 + β b.v (b.b.val x) :=
    congrArg K.t (DFunLike.congr_fun h (sec x))
  simpa only [hb, map_zero,zero_add] using hh

end K629.CompactModel
