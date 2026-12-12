import K1150.Encode
import K1150.Graph

/-! Uniqueness of the labels and the equivalence for arbitrary intermediate groups. -/
set_option autoImplicit false
noncomputable section
namespace K1150
universe w
variable {G : Type w} [AddCommGroup G] {n : ℕ} {X Y : AddSubgroup G}

theorem same_record {t s : Triple n G} (e : ∀ z, selected t z ↔ selected s z)
    (hu : t.1 = s.1) (hv : t.2.1 = s.2.1) : t = s := by
  obtain ⟨u,v,T⟩ := t
  obtain ⟨u',v',S⟩ := s
  change u = u' at hu
  change v = v' at hv
  subst u' v'
  have he : T = S := by
    apply SetLike.ext
    intro q
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (lower n u v) q
    exact e z
  subst S
  rfl

theorem unique_record {h : X ≃+ Y} {t s : Triple n G}
    (ht : Represents h t) (hs : Represents h s) : t = s := by
  have same (z) := (ht z).trans (hs z).symm
  have into (r : Triple n G) (hr : Represents h r) :
      lower n r.1 r.2.1 ≤ graph h := fun z hz => (hr z).mp (lower_le r hz)
  apply same_record same
  · apply AddMonoidHom.ext
    intro a
    have eq : (n • a,t.1 a) = (n • a,s.1 a) :=
      graph_fst (into t ht ⟨a,0,by simp⟩) (into s hs ⟨a,0,by simp⟩) rfl
    exact congrArg Prod.snd eq
  · apply AddMonoidHom.ext
    intro b
    have eq : (t.2.1 b,n • b) = (s.2.1 b,n • b) :=
      graph_snd (into t ht ⟨0,b,by simp⟩) (into s hs ⟨0,b,by simp⟩) rfl
    exact congrArg Prod.fst eq

theorem classify (hx : multiples n G ≤ X) (hy : multiples n G ≤ Y) :
    ∃ e : ((X ≃+ Y) ≃ {t : Triple n G // Matches X Y t}),
      ∀ h, Represents h (e h).val ∧ HasBound (e h).val := by
  let F : (X ≃+ Y) → {t : Triple n G // Matches X Y t} := fun h =>
    ⟨(encode hx hy h).choose, (encode hx hy h).choose_spec.1⟩
  have hF (h : X ≃+ Y) : Represents h (F h).val := (encode hx hy h).choose_spec.2
  have hin : Function.Injective F := by
    intro h k he
    apply unique_iso (hF h)
    rw [he]
    exact hF k
  have hsur : Function.Surjective F := by
    intro s
    obtain ⟨h,hh⟩ := decode s.property
    exact ⟨h, Subtype.ext (unique_record (hF h) hh)⟩
  exact ⟨Equiv.ofBijective F ⟨hin,hsur⟩,
    fun h => ⟨hF h, killed (F h).val (F h).property.1⟩⟩

end K1150
