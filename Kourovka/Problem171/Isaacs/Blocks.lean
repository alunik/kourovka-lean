import Isaacs.Group

/-! The three kinds of blocks. In a column, the inverse shear sends the
    exceptional additive subgroup to the vertical axis. -/
noncomputable section
set_option autoImplicit false
namespace Isaacs

variable {F K : Type} [Field F] [Field K]

private def addImage {A : Type} [AddGroup A] (f : A → V K)
    (hz : f 0 = 1) (hm : ∀ a b, f (a+b) = f a * f b) : Subgroup (V K) where
  carrier := Set.range f
  one_mem' := ⟨0,hz⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,hm a b⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    refine ⟨-a, ?_⟩
    apply mul_right_cancel (b := f a)
    rw [← hm, neg_add_cancel, hz, inv_mul_cancel]

def line (g : V K) : Subgroup (V K) := addImage (scale g) (scale_zero g) (scale_add g)

theorem mem_line {g x : V K} : x ∈ line g ↔ ∃ a, scale g a = x := Iff.rfl

theorem line_eq {g x : V K} (hx : x ≠ 1) (he : x ∈ line g) : line x = line g := by
  obtain ⟨a,rfl⟩ := mem_line.mp he
  have ha : a ≠ 0 := by rintro rfl; exact hx (scale_zero g)
  ext y
  rw [mem_line,mem_line]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b*a,(scale_comp g a b).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b/a,by rw [scale_comp,div_mul_cancel₀ _ ha]⟩

variable [Algebra F K] (L : K →ₗ[F] F)

def liftF (s : K) : K := algebraMap F K (L s)
def vertical (s : K) : E K := (liftF L s,s)
def track (c a : K) : E K := (a + liftF L (c*a),c*a)
def defect (t : E K) : K := t.1 - liftF L t.2

@[simp] lemma defect_track (c a : K) : defect L (track L c a) = a := by
  simp [defect,track]

@[simp] lemma defect_vertical (s : K) : defect L (vertical L s) = 0 := by
  simp [defect,vertical]

@[simp] lemma track_zero (c : K) : track L c 0 = 0 := by
  simp [track,liftF, Prod.mk_zero_zero]

lemma track_add (c a b : K) : track L c (a+b) = track L c a + track L c b := by
  ext <;> simp [track,liftF,mul_add]; ring

lemma track_smul (c a : K) (r : F) : r • track L c a = track L c (r • a) := by
  have e : c * (r • a) = r • (c*a) := by simp [Algebra.smul_def]; ring
  ext <;> simp only [track,Prod.smul_fst,Prod.smul_snd,e,smul_add,liftF,map_smul];
    simp [Algebra.smul_def]

lemma vertical_smul (a : K) (r : F) : r • vertical L a = vertical L (r • a) := by
  ext <;> simp only [vertical,Prod.smul_fst,Prod.smul_snd,liftF,map_smul];
    simp [Algebra.smul_def]

theorem track_inj (c : K) : Function.Injective (track L c) := by
  intro a b e
  simpa only [defect_track] using congrArg (defect L) e

def blade (h : D F) (c : K) : Subgroup (V K) :=
  addImage (fun a => tensor h (track L c a)) (by simp)
    (fun a b => by rw [track_add, tensor_add])

theorem mem_blade {h : D F} {c : K} {x : V K} :
    x ∈ blade L h c ↔ ∃ a, tensor h (track L c a) = x := Iff.rfl

lemma row_mul (s : K) (h k : D F) :
    tensor h (vertical L s) * tensor k (vertical L s) =
      tensor (h.1+k.1, h.2.1+k.2.1, h.2.2+k.2.2 +
        2*L s*(h.1*k.2.1-h.2.1*k.1)) (vertical L s) := by
  change mult _ _ = _
  have htwo : algebraMap F K 2 = 2 := by
    rw [show (2 : F) = 1 + 1 by ring, map_add, map_one]; ring
  ext <;> simp [tensor,vertical,liftF,mult,B,Algebra.smul_def,htwo] <;> ring

def row (s : K) : Subgroup (V K) where
  carrier := Set.range (fun h : D F => tensor h (vertical L s))
  one_mem' := ⟨0, zero_tensor _⟩
  mul_mem' := by
    rintro _ _ ⟨h,rfl⟩ ⟨k,rfl⟩
    exact ⟨_, (row_mul L s h k).symm⟩
  inv_mem' := by
    rintro _ ⟨h,rfl⟩
    refine ⟨-h,?_⟩
    change _ = opp _
    simp [opp,tensor]

theorem mem_row {s : K} {x : V K} :
    x ∈ row L s ↔ ∃ h : D F, tensor h (vertical L s) = x := Iff.rfl

lemma vertical_ne {s : K} (hs : s ≠ 0) : vertical L s ≠ 0 :=
  fun e => hs (congrArg Prod.snd e)

lemma row_smul (s : K) {a : F} (ha : a ≠ 0) : row L (a • s) = row L s := by
  ext x
  rw [mem_row,mem_row]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨a • h, by rw [← vertical_smul,tensor_smul]⟩
  · rintro ⟨h,rfl⟩
    exact ⟨a⁻¹ • h, by rw [← vertical_smul,tensor_smul,smul_inv_smul₀ ha]⟩

lemma blade_smul (h : D F) (c : K) {a : F} (ha : a ≠ 0) :
    blade L (a • h) c = blade L h c := by
  ext x
  rw [mem_blade,mem_blade]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨a • b, by rw [← tensor_smul, track_smul]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨a⁻¹ • b, by rw [← tensor_smul,track_smul,smul_inv_smul₀ ha]⟩

end Isaacs
