import K855.Basic

noncomputable section
namespace K855.Enlarge
open scoped Classical
open RegularWreathProduct
universe u
variable {K U X Y P : Type u} [Group K] [Group U] [Group X] [Group Y] [Group P]

/-- Embed an extension into the unrestricted regular wreath product. -/
theorem extension (f : K →* U) (hs : Function.Surjective f) :
    ∃ e : K →* (f.ker ≀ᵣ U), Function.Injective e := by
  choose s h using hs
  let a (k : K) (z : U) : f.ker := ⟨(s z)⁻¹ * k * s ((f k)⁻¹ * z), by
    simp [MonoidHom.mem_ker, h, mul_assoc]⟩
  let e : K →* (f.ker ≀ᵣ U) := MonoidHom.mk' (fun k => ⟨a k, f k⟩) (by
    intro k l
    apply RegularWreathProduct.ext
    · funext z
      apply Subtype.ext
      change (s z)⁻¹ * (k * l) * s ((f (k * l))⁻¹ * z) =
        ((s z)⁻¹ * k * s ((f k)⁻¹ * z)) *
          ((s ((f k)⁻¹ * z))⁻¹ * l * s ((f l)⁻¹ * ((f k)⁻¹ * z)))
      simp [mul_assoc]
    · exact map_mul f k l)
  refine ⟨e, ?_⟩
  intro k l he
  have hr : f k = f l := congrArg RegularWreathProduct.right he
  have hl : (s 1)⁻¹ * k * s ((f k)⁻¹ * 1) = (s 1)⁻¹ * l * s ((f l)⁻¹ * 1) :=
    congrArg (fun w : f.ker ≀ᵣ U => (w.left 1 : K)) he
  rw [hr] at hl
  exact mul_left_cancel (mul_right_cancel hl)

def lamp : (Y → X) →* (X ≀ᵣ Y) := MonoidHom.mk' (fun g => ⟨g, 1⟩) (by
  intro g h
  ext <;> simp)

def place (i : U →* Y) (a : U → X) (y : Y) : X :=
  if h : ∃ u, i u = y then a h.choose else 1

theorem place_at (i : U →* Y) (hi : Function.Injective i) (a : U → X) (u : U) :
    place i a (i u) = a u := by
  have h : ∃ v, i v = i u := ⟨u, rfl⟩
  rw [place, dite_eq_left h, hi h.choose_spec]

theorem place_off (i : U →* Y) (a : U → X) {y : Y} (hy : ¬∃ u, i u = y) :
    place i a y = 1 := by rw [place, dite_eq_right hy]

theorem place_mul (i : U →* Y) (hi : Function.Injective i)
    (a b : U → X) (u : U) (y : Y) :
    place i (a * fun v => b (u⁻¹ * v)) y = place i a y * place i b ((i u)⁻¹ * y) := by
  by_cases hy : ∃ v, i v = y
  · obtain ⟨v, rfl⟩ := hy
    rw [← map_inv, ← map_mul, place_at i hi, place_at i hi, place_at i hi]
    rfl
  · have hy' : ¬∃ v, i v = (i u)⁻¹ * y := by
      rintro ⟨v, hv⟩
      exact hy ⟨u * v, by simp [hv]⟩
    rw [place_off i _ hy, place_off i _ hy, place_off i _ hy', one_mul]

/-- Put a copy of each lamp on its own auxiliary slice. -/
def spread (i : U →* Y) (e : X →* (P → X)) (a : U → X) (q : Y × P) : X :=
  e (place i a q.1) q.2

def liftW (i : U →* Y) (hi : Function.Injective i) (e : X →* (P → X)) :
    (X ≀ᵣ U) →* (X ≀ᵣ (Y × P)) :=
  MonoidHom.mk' (fun w => ⟨spread i e w.left, (i w.right, 1)⟩) (by
    intro w v
    apply RegularWreathProduct.ext
    · funext q
      rcases q with ⟨y, p⟩
      simp [spread, place_mul i hi]
    · simp)

theorem liftW_injective (i : U →* Y) (hi : Function.Injective i)
    (e : X →* (P → X)) (he : Function.Injective e) :
    Function.Injective (liftW i hi e) := by
  intro w v h
  apply RegularWreathProduct.ext
  · funext u
    apply he
    funext p
    have hh : spread i e w.left (i u,p) = spread i e v.left (i u,p) :=
      congrArg (fun z : X ≀ᵣ (Y × P) => z.left (i u,p)) h
    simpa [spread, place_at i hi] using hh
  · exact hi (congrArg (fun z : X ≀ᵣ (Y × P) => z.right.1) h)

theorem liftW_res {D : QVar.{u}} (i : U →* Y) (hi : Function.Injective i)
    (hr : ∀ u, i u ∈ res D Y) (e : X →* (P → X))
    (hp : ∀ a : U → X, lamp (spread i e a) ∈ res D (X ≀ᵣ (Y × P)))
    (w : X ≀ᵣ U) : liftW i hi e w ∈ res D (X ≀ᵣ (Y × P)) := by
  have htop : inl (i w.right, (1 : P)) ∈ res D (X ≀ᵣ (Y × P)) :=
    res_map ((inl : (Y × P) →* (X ≀ᵣ (Y × P))).comp (MonoidHom.inl Y P)) (hr w.right)
  have hmul : liftW i hi e w = lamp (spread i e w.left) * inl (i w.right, (1 : P)) := by
    ext <;> simp [liftW, lamp]
  rw [hmul]
  exact (res D _).mul_mem (hp _) htop

end K855.Enlarge
