import K2179.Outputs

/-! The actual power of every moving word can be read in a refined stage
by a fixed list of scripts, chosen independently of the exponent. -/
namespace K2179.Stages
open K2179.Spacing K2179.Units K2179.Letters K2179.Recurrence
open K2179.Insert (X OnBox perm parallel)
open K2179.Words (coordinate)
open Output
noncomputable section

variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d} {p : A.Prepared G g}
  {L : Selection p.P (p.D : ℝ)} {k : ℕ} {z : ℝ} {T : L.Types k z} {N : ℕ} {J : Line}

theorem models_on_box {F : Targets (Option Bool) Supply} {c : T.Color} {t : Option Bool}
    (h : Models p T N J c t (F.H t)) (u : L.ParentId → Parameter) (v : T.Color → Supply)
    {y : T.Color × Option Bool → Line}
    (split : T.Split J (residual p L N J (assignment (p := p) L u (v ∘ T.color))) y) :
    OnBox (y (c,t)).toEquiv (coordinate (T.C c) (Y T c t))
      (parallel (fun x : T.C c => perm (F.valid t (v c) _ (u ((T.equiv c).symm x).val).property))) := by
  let s := assignment (p := p) L u (v ∘ T.color)
  have hd : (p.D : ℝ) ∈ Charts.dyad := by simp
  constructor
  · rintro ⟨a,x⟩
    let j := ((T.equiv c).symm a).val
    have hj : T.color j = c := ((T.equiv c).symm a).property
    have he (w : X) : coordinate (T.C c) (Y T c t) (a,w) = loc T c t j w := by
      unfold coordinate loc
      rw [show L.anchor j = a.val from T.anchor_symm c a]
    have hx : loc T c t j x ∈ (L.span j t).carrier := by
      rw [← Output.image T hd hj t]
      exact Set.mem_range_self x
    change y (c,t) (coordinate (T.C c) (Y T c t) (a,x)) =
      coordinate (T.C c) (Y T c t) (a,F.H t (v c) (u j).val false x)
    rw [he,he]
    have act := split.inside j t _ hx
    rw [hj] at act
    exact act.trans (h j hj s (v c) (by simp [s,assignment,hj]) x)
  · intro x hx
    apply split.outside
    intro j hj hm
    rw [← Output.image T hd hj t] at hm
    obtain ⟨w,rfl⟩ := hm
    exact hx ⟨(⟨L.anchor j,T.anchor_mem hj⟩,w),rfl⟩

theorem factors (d : Transmission.Delivery p L T N J) :
    ∃ F : T.Color → Targets (Option Bool) Supply,
      ∀ (u : L.ParentId → Parameter) (v : T.Color → Supply),
      ∃ y : T.Color × Option Bool → Line,
        K2179.eval (A.tuple G (L.write p.q (assignment (p := p) L u (v ∘ T.color)))) g ^ N =
          (T.sequence.map y).prod ∧
        ∀ l : T.Color × Option Bool,
          OnBox (y l).toEquiv (coordinate (T.C l.1) (Y T l.1 l.2))
            (parallel (fun x : T.C l.1 =>
              perm ((F l.1).valid l.2 (v l.1) _ (u ((T.equiv l.1).symm x).val).property))) := by
  obtain ⟨F,hF⟩ := target_models d
  refine ⟨F,?_⟩
  intro u v
  let s := assignment (p := p) L u (v ∘ T.color)
  obtain ⟨y,hy⟩ := d.split s
  refine ⟨y,?_,?_⟩
  · rw [← A.signed_value,hy.equation]
    exact Barriers.factor J _ _
  · rintro ⟨c,t⟩
    exact models_on_box (F := F c) (hF c t) u v hy

theorem moving_step (A : Alphabet) : A.MovingStep := by
  intro G hG g hm
  obtain ⟨p⟩ := A.prepare hG hm
  obtain ⟨L,_⟩ := Spacing.from_prepared p
  obtain ⟨k,hk⟩ := Transmission.package p L
  let z := 5 * (p.D : ℝ)
  have hz : 0 < z := mul_pos (by norm_num) p.radius_pos
  let T := L.types (max k p.R) z hz
  apply assemble_step p T (le_max_right _ _) (Y T) (Output.inside T (by simp))
  intro N _
  obtain ⟨J,d⟩ := hk _ (le_max_left _ _) z T N
  exact factors d

#print axioms models_on_box
#print axioms factors
#print axioms moving_step
end
end K2179.Stages
