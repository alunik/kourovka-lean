import K2180.InflationLift
import K2180.Cover

/-! Gluing germs of subgroup elements to lift arbitrary recorded
interval charts. Agreement applies on every open set of equality. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set Filter Topology Function Sheets
open scoped Classical

variable {G : Subgroup Perm} {A : Cloud G} {C : Cocycle G}

def Admits (G : Subgroup Perm) (f : ℝ → ℝ) : Prop :=
  ∀ p, ∃ g : G, f =ᶠ[𝓝 p] g.val

namespace Realization
variable (L : Realization A C)

def Maps (f h : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, ∃ g : G, f =ᶠ[𝓝 p] g.val ∧ ∀ x : ℝ, L.π x = p → h x = L.lift g x

theorem global (g : G) : L.Maps g.val (L.lift g) :=
  fun _ => ⟨g,.refl _ _,fun _ _ => rfl⟩

theorem gluing {f : ℝ → ℝ} (h : Admits G f) : ∃ k, L.Maps f k := by
  choose g hg using h
  refine ⟨fun x => L.lift (g (L.π x)) x,fun p => ⟨g p,hg p,?_⟩⟩
  intro x hx; dsimp; rw [hx]

variable {L} {f g h k : ℝ → ℝ} (s : SignedGroup G)

theorem Maps.proj (s : SignedGroup G) (m : L.Maps f h) (x : ℝ) :
    L.π (h x) = f (L.π x) := by
  obtain ⟨a,e,v⟩ := m (L.π x)
  rw [v x rfl,L.proj s,e.eq_of_nhds]

theorem Maps.comp (s : SignedGroup G) (m : L.Maps f h) (n : L.Maps g k) :
    L.Maps (f ∘ g) (h ∘ k) := by
  intro p
  obtain ⟨b,u,v⟩ := n p
  obtain ⟨a,w,z⟩ := m (b.val p)
  refine ⟨a*b,?_,?_⟩
  · filter_upwards [u,((Signed.cont (s b)).tendsto p).eventually w] with t et ew
    rw [comp_apply,et,ew,mul_val]
  · intro x hx
    have hπ : L.π (k x) = b.val p := by rw [n.proj s,hx,u.eq_of_nhds]
    rw [comp_apply,z _ hπ,v _ hx,L.lift_mul]

theorem Maps.germ (s : SignedGroup G) (m : L.Maps f h) (n : L.Maps g k) {U : Set ℝ}
    (ho : IsOpen U) (he : EqOn f g U) : EqOn h k (L.π ⁻¹' U) := by
  intro x hx
  obtain ⟨a,u,v⟩ := m (L.π x)
  obtain ⟨b,w,z⟩ := n (L.π x)
  have h' : f =ᶠ[𝓝 (L.π x)] g := Filter.mem_of_superset (ho.mem_nhds (show L.π x ∈ U from hx))
    (fun _ ht => he ht)
  obtain ⟨V,sub,hv,mem⟩ := mem_nhds_iff.mp (u.symm.trans (h'.trans w))
  rw [v _ rfl,z _ rfl]
  exact L.lift_germ s (g := a) (h := b) hv (fun _ ht => sub ht) (show x ∈ L.π ⁻¹' V from mem)

theorem Maps.unique (s : SignedGroup G) (m : L.Maps f h) (n : L.Maps f k) : h = k :=
  funext fun x => m.germ s n isOpen_univ (fun _ _ => rfl) (show x ∈ L.π ⁻¹' univ from trivial)

theorem Maps.inverse (s : SignedGroup G) {u v : ℝ ≃o ℝ} (m : L.Maps u v) :
    L.Maps u.symm v.symm := by
  intro p
  obtain ⟨a,e,z⟩ := m (u.symm p)
  refine ⟨a⁻¹,?_,?_⟩
  · filter_upwards [(u.symm.continuous.tendsto p).eventually e] with t et
    apply a.val.injective
    rw [inv_val,Equiv.apply_symm_apply,← et,OrderIso.apply_symm_apply]
  · intro x hx
    have hv : L.π (v.symm x) = u.symm p := by
      apply u.injective
      rw [← m.proj s,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply,hx]
    have eq := z _ hv
    rw [OrderIso.apply_symm_apply] at eq
    rw [L.lift_inv,Equiv.eq_symm_apply]
    exact eq.symm

theorem Maps.cont (s : SignedGroup G) (m : L.Maps f h) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a,e,_⟩ := m (L.π x)
  obtain ⟨V,sub,hv,mem⟩ := mem_nhds_iff.mp e
  have he := m.germ s (L.global a) hv (fun _ ht => sub ht)
  have h' : h =ᶠ[𝓝 x] L.lift a := Filter.mem_of_superset ((hv.preimage L.cont).mem_nhds
    (show x ∈ L.π ⁻¹' V from mem)) (fun _ hx => he hx)
  exact (L.continuous a).continuousAt.congr h'.symm

theorem germ_increase {a : G} {p : ℝ} (s : SignedGroup G) (u : f =ᶠ[𝓝 p] a.val)
    (hf : StrictMono f) : pos a := by
  rcases s a with v|v
  · exact v
  have h : ∀ᶠ z in 𝓝[>] p, p < z := self_mem_nhdsWithin
  obtain ⟨z,hz,ez⟩ := (h.and (u.filter_mono nhdsWithin_le_nhds)).exists
  have hl := hf hz
  rw [u.eq_of_nhds,ez] at hl
  exact False.elim (hl.asymm (v hz))

theorem germ_decrease {a : G} {p : ℝ} (s : SignedGroup G) (u : f =ᶠ[𝓝 p] a.val)
    (hf : StrictAnti f) : neg a := by
  rcases s a with v|v
  · have h : ∀ᶠ z in 𝓝[>] p, p < z := self_mem_nhdsWithin
    obtain ⟨z,hz,ez⟩ := (h.and (u.filter_mono nhdsWithin_le_nhds)).exists
    have hl := hf hz
    rw [u.eq_of_nhds,ez] at hl
    exact False.elim (hl.asymm (v hz))
  exact v

theorem Maps.sign (s : SignedGroup G) (m : L.Maps f h) (a : Signed f) : Signed h := by
  rcases a with v|v
  · left; intro x y l
    rcases (L.mono l.le).eq_or_lt with e|k
    · obtain ⟨r,u,b⟩ := m (L.π y)
      rw [b _ e,b _ rfl]
      exact L.mono_lift (germ_increase s u v) l
    · have h' := v k
      rw [← m.proj s,← m.proj s] at h'
      exact lt_of_not_ge fun t => h'.not_ge (L.mono t)
  · right; intro x y l
    rcases (L.mono l.le).eq_or_lt with e|k
    · obtain ⟨r,u,b⟩ := m (L.π y)
      rw [b _ e,b _ rfl]
      exact L.anti_lift (germ_decrease s u v) l
    · have h' := v k
      rw [← m.proj s,← m.proj s] at h'
      exact lt_of_not_ge fun t => h'.not_ge (L.mono t)

variable (L) {j : AllGrid G}

def cover (s : SignedGroup G) (N : L.Normalized j) : Cover where
  π := L.π
  mono := L.mono
  onto := L.onto
  maps := L.Maps
  proj := fun m => Maps.proj s m
  comp := fun m n => Maps.comp s m n
  unique := fun m n => Maps.unique s m n
  unit := by
    intro p
    exact ⟨1,Eventually.of_forall (fun _ => rfl),fun x _ => (L.lift_one x).symm⟩
  germ := fun m n _ h e => Maps.germ s m n h e
  shifts n := fun _ => ⟨tr j n,Eventually.of_forall (fun _ => rfl),
    fun x _ => (N.translations n x).symm⟩
  flips n := fun _ => ⟨rv j n,Eventually.of_forall (fun _ => rfl),
    fun x _ => (N.reflections n x).symm⟩
  inverse := fun m => Maps.inverse s m

theorem chart_lift (s : SignedGroup G) {c : Recursion.Chart} (h : Admits G c) :
    ∃ d : Recursion.Chart, L.Maps c d := by
  obtain ⟨k,m⟩ := L.gluing h
  exact ⟨⟨k,m.sign s c.sign,m.cont s⟩,m⟩

def line (u : ℝ ≃o ℝ) (h : u.toEquiv ∈ G) : ℝ ≃o ℝ where
  toEquiv := L.lift ⟨u.toEquiv,h⟩
  map_rel_iff' := (L.mono_lift (g := ⟨u.toEquiv,h⟩) u.strictMono).le_iff_le

theorem line_lift (u : ℝ ≃o ℝ) (h : u.toEquiv ∈ G) : L.Maps u (L.line u h) :=
  L.global ⟨u.toEquiv,h⟩

end Realization
#print axioms Realization.cover
#print axioms Realization.chart_lift
end K2180.Inflation
