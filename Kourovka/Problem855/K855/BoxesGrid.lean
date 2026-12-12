import K855.Basic

/-!
A tower of binary boxes. At a step Y × P the old lamp function is repeated
across the negative part, and the new coordinate uses the positive part.
There are no assumptions on the support or on the size of the top groups.
-/
noncomputable section
namespace K855.Boxes

universe u
open scoped Classical

variable {X Y P H : Type u} [Group X] [Group Y] [Group P] [Group H]

def lamp : (Y → X) →* X ≀ᵣ Y where
  toFun a := ⟨a,1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

def diag (K : Set Y) : X →* X ≀ᵣ Y where
  toFun x := ⟨fun y => if y ∈ K then x else 1, 1⟩
  map_one' := by ext <;> simp
  map_mul' x x' := by
    ext y
    · by_cases h : y ∈ K <;> simp [h]
    · simp

/-- Repeating all lamps over the same set of auxiliary coordinates. -/
def copyY (T : Set P) : X ≀ᵣ Y →* X ≀ᵣ (Y × P) where
  toFun w := ⟨fun z => if z.2 ∈ T then w.left z.1 else 1, (w.right,1)⟩
  map_one' := by ext <;> simp
  map_mul' w v := by
    ext z
    · by_cases h : z.2 ∈ T <;> simp [h]
    all_goals simp

def copyP (K : Set Y) : X ≀ᵣ P →* X ≀ᵣ (Y × P) where
  toFun w := ⟨fun z => if z.1 ∈ K then w.left z.2 else 1, (1,w.right)⟩
  map_one' := by ext <;> simp
  map_mul' w v := by
    ext z
    · by_cases h : z.1 ∈ K <;> simp [h]
    all_goals simp

lemma copyY_diag (K : Set Y) (T : Set P) (x : X) :
    copyY T (diag K x) = diag (K ×ˢ T) x := by
  ext z
  · by_cases h : z.2 ∈ T <;> simp [copyY, diag, h]
  all_goals simp [copyY, diag]

lemma copyP_diag (K : Set Y) (T : Set P) (x : X) :
    copyP K (diag T x) = diag (K ×ˢ T) x := by
  ext z
  · by_cases h : z.1 ∈ K <;> simp [copyP, diag, h]
  all_goals simp [copyP, diag]

lemma diag_comm {S T : Set Y} (hst : Disjoint S T) (x x' : X) :
    Commute (diag S x) (diag T x') := by
  change diag S x * diag T x' = diag T x' * diag S x
  ext y
  · by_cases h : y ∈ S
    · have h' : y ∉ T := Set.disjoint_left.mp hst h
      simp [diag, h, h']
    · simp [diag, h]
  · simp [diag]

def extend (K : Set Y) (S T : Set P) (a : X →* X) (e : X →* (Y → X)) :
    X →* (Y × P → X) where
  toFun x z := if z ∈ K ×ˢ S then a x else if z.2 ∈ T then e x z.1 else 1
  map_one' := by funext z; simp
  map_mul' x x' := by
    funext z
    simp only [Pi.mul_apply, map_mul]
    split_ifs <;> simp

lemma lamp_extend (K : Set Y) {S T : Set P} (hst : Disjoint S T)
    (a : X →* X) (e : X →* (Y → X)) (x : X) :
    lamp (extend K S T a e x) =
      diag (K ×ˢ S) (a x) * copyY T (lamp (e x)) := by
  ext z
  · by_cases h : z.2 ∈ T
    · have h' : z.2 ∉ S := Set.disjoint_left.mp hst.symm h
      simp [lamp, extend, copyY, diag, h, h']
    · simp [lamp, extend, copyY, diag, h]
  all_goals simp [lamp, copyY, diag]

variable {B D : QVar.{u}}

def Same (D : QVar.{u}) (X : Type u) [Group X] (S T : Set P) : Prop :=
  ∀ (H : Type u) [Group H], D H → ∀ (f : X ≀ᵣ P →* H) (x : X),
    f (diag S x) = f (diag T x)

lemma same_of_pattern {s t : Finset P} (hst : Disjoint s t)
    (h : ∀ x : X, (⟨fun z => if z ∈ s then x else if z ∈ t then x⁻¹ else 1, 1⟩ :
      X ≀ᵣ P) ∈ res D (X ≀ᵣ P)) : Same D X (↑s : Set P) (↑t : Set P) := by
  intro H _ hD f x
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  have he : (diag (↑s : Set P) x * (diag (↑t : Set P) x)⁻¹) =
      (⟨fun z => if z ∈ s then x else if z ∈ t then x⁻¹ else 1, 1⟩ : X ≀ᵣ P) := by
    ext z
    · by_cases hz : z ∈ s
      · have ht : z ∉ t := Finset.disjoint_left.mp hst hz
        simp [diag, hz, ht]
      · by_cases ht : z ∈ t <;> simp [diag, hz, ht]
    · simp [diag]
  rw [he]
  exact (mem_res.mp (h x)) H hD f

lemma same_prod (K : Set Y) {S T : Set P} (he : Same D X S T) :
    Same D X (K ×ˢ S) (K ×ˢ T) := by
  intro H _ hD f x
  rw [← copyP_diag, ← copyP_diag]
  exact he H hD (f.comp (copyP K)) x

/-- The first entry of the list is visible on a nonempty box.
After a map to a D-group the entries all appear in the same abelian image. -/
theorem realize (hB : B P) {S T : Set P} (hs : S.Nonempty) (hst : Disjoint S T)
    (he : Same D X S T) (l : List (X →* X)) :
    ∃ (Y : Type u) (_ : Group Y) (K : Set Y) (e : X →* (Y → X)),
      B Y ∧ K.Nonempty ∧
      (∀ (x : X) (y : Y), y ∈ K → e x y = (l.headD 1) x) ∧
      (∀ (H : Type u) [Group H], D H → ∀ (f : X ≀ᵣ Y →* H) (x : X),
        f (lamp (e x)) = f (diag K ((l.map (fun a => a x)).prod))) ∧
      (l ≠ [] → ∀ (H : Type u) [Group H], D H → ∀ (f : X ≀ᵣ Y →* H) (x z : X),
        Commute (f (diag K x)) (f (diag K z))) := by
  induction l with
  | nil =>
    refine ⟨P, inferInstance, S, 1, hB, hs, ?_, ?_, ?_⟩
    · intros; rfl
    · intros; simp
    · simp
  | cons a l ih =>
    obtain ⟨Y, iY, K, e, hY, hK, _, hmap, _⟩ := ih
    refine ⟨Y × P, inferInstance, K ×ˢ S, extend K S T a e, B.pair hY hB, hK.prod hs, ?_, ?_, ?_⟩
    · intro x z hz
      simp only [extend, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_left hz, List.headD_cons]
    · intro H _ hD f x
      have hx := hmap H hD (f.comp (copyY T)) x
      simp only [MonoidHom.comp_apply, copyY_diag] at hx
      rw [lamp_extend K hst, map_mul, hx, ← same_prod K he H hD f,
        List.map_cons, List.prod_cons, map_mul, map_mul]
    · intro _ H _ hD f x z
      have hd : Disjoint (K ×ˢ S) (K ×ˢ T) :=
        Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hst hu.2 hv.2
      rw [same_prod K he H hD f z]
      exact (diag_comm hd x z).map f

end K855.Boxes
