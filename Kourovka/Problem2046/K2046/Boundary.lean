import K2046.Ambient
import K2046.RestrictedAverages
import K2046.Compression
import K2046.Homogeneous

noncomputable section
namespace K2046

lemma end_averages (y : Y) : Averages (MulAction.stabilizer L y) :=
  Averages.of_compact_commutators (endFix y) (endFix_mono y) (endFix_compact y)
    (endFix_le y) (fun _ hg _ hh => endFix_comm y hg hh)

lemma B_averages (y : Y) : Averages (MulAction.stabilizer B y) := by
  let l : M →* B := SemidirectProduct.inl
  let r : L →* B := SemidirectProduct.inr
  have hl : Continuous l := continuous_of_discreteTopology
  have hr : Continuous r := sd_continuous_mk shift continuous_const continuous_id
  have hm : Averages (⊤ : Subgroup M) :=
    Averages.of_comm (fun a _ b _ => show a * b = b * a from mul_comm a b)
  refine Averages.pair (hm.map (φ := l) hl) (Averages.map (φ := r) (end_averages y) hr) ?_ ?_ ?_ ?_
  · rintro _ ⟨m,_,rfl⟩
    exact one_smul L y
  · rintro _ ⟨g,hg,rfl⟩
    exact hg
  · rintro _ ⟨g,_,rfl⟩ _ ⟨m,_,rfl⟩
    refine ⟨shift g⁻¹ m,Subgroup.mem_top _,?_⟩
    change (SemidirectProduct.inl (shift g⁻¹ m) : B) = (r g)⁻¹ * l m * r g
    rw [SemidirectProduct.inl_aut, inv_inv, map_inv]
  · intro b hb
    exact ⟨l b.left, ⟨_, Subgroup.mem_top _, rfl⟩, r b.right, ⟨_,hb,rfl⟩,
      SemidirectProduct.inl_left_mul_inr_right b⟩

def diagonal (y : Y) : X := (fun _ => y,y)

lemma stabilizer_averages (y : Y) : Averages (MulAction.stabilizer G (diagonal y)) := by
  let l : F →* G := MonoidHom.inl F B
  let r : B →* G := MonoidHom.inr F B
  have hl : Continuous l := continuous_id.prodMk continuous_const
  have hr : Continuous r := continuous_const.prodMk continuous_id
  have hp : Averages (MulAction.stabilizer F (fun _ : Slot => y)) :=
    rhStabilizer_averages Slot K H y (end_averages y)
  refine Averages.pair (hp.map (φ := l) hl) (Averages.map (φ := r) (B_averages y) hr) ?_ ?_ ?_ ?_
  · rintro _ ⟨f,hf,rfl⟩
    exact Prod.ext (MulAction.mem_stabilizer_iff.mp hf) (one_smul B y)
  · rintro _ ⟨b,hb,rfl⟩
    exact Prod.ext (one_smul F (diagonal y).1) (MulAction.mem_stabilizer_iff.mp hb)
  · rintro _ ⟨b,_,rfl⟩ _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,by change (f, (1 : B)) = ((1 : F),b)⁻¹ * (f,1) * (1,b); simp⟩
  · intro g hg
    change g • diagonal y = diagonal y at hg
    refine ⟨l g.1,⟨_,congrArg Prod.fst hg,rfl⟩,r g.2,⟨_,congrArg Prod.snd hg,rfl⟩,?_⟩
    change (g.1, (1 : B)) * ((1 : F),g.2) = g
    simp

lemma proximal : StronglyProximal G X := by
  refine stronglyProximal_product (I := Slot) (G := G) (L := L) coneSeq
    coneSeq_clopen coneSeq_disjoint coneSeq_compress ?_
  intro J f l
  obtain ⟨a,ha⟩ := rh_realize Slot K H (Y := Y) J f
  exact ⟨(a,SemidirectProduct.inr l),fun x => ⟨ha x.1,rfl⟩⟩

lemma compact_transitive (x z : X) :
    ∃ g ∈ (rhStab Slot K H).prod (pointGroup K), g • x = z := by
  have ht : ∀ y w : Y, ∃ k : K, (k : L) • y = w := by
    intro y w
    obtain ⟨k,hk,he⟩ := K_transitive y w
    exact ⟨⟨k,hk⟩,he⟩
  obtain ⟨a,ha,he⟩ := rhStab_transitive Slot K H ht x.1 z.1
  obtain ⟨k,hk,hf⟩ := K_transitive x.2 z.2
  exact ⟨(a,SemidirectProduct.inr k),⟨ha,⟨_,hk,rfl⟩⟩,Prod.ext he hf⟩

theorem universal : UniversalBoundary G X := by
  let y := Classical.arbitrary Y
  exact universalBoundary_of_compact_transitive exact₁.1 (compact_transitive (diagonal y))
    (Averages.hasFixedMean (stabilizer_averages y)) proximal

theorem homogeneous : ∃ P : Subgroup G, IsClosed (P : Set G) ∧
    ∃ e : (G ⧸ P) ≃ₜ X, ∀ (g : G) (q : G ⧸ P), e (g • q) = g • e q :=
  homogeneous_of_compact_transitive exact₁.1 (compact_transitive (Classical.arbitrary X))

end K2046
