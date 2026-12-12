import K855.LawCore

noncomputable section
namespace K855.Word
universe u v
open scoped Classical
open FreeGroup

variable {P : Type u} [Group P]

def Exact (A : Cls.{u}) (g : ℕ → P) : Prop :=
  ∀ w, lift g w = 1 ↔ Law A w

def tagged (g : ℕ → P) : P → Letters → List ((ℕ × P) × Bool)
| _, [] => []
| s, (a,b)::l =>
    ((a, cond b s (s * (g a)⁻¹)), b) :: tagged g (s * cond b (g a) (g a)⁻¹) l

@[simp] theorem tagged_length (g : ℕ → P) (s : P) (l : Letters) :
    (tagged g s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [tagged, ih]

@[simp] theorem tagged_forget (g : ℕ → P) (s : P) (l : Letters) :
    (tagged g s l).map (fun p => (p.1.1,p.2)) = l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [tagged, ih]

@[simp] theorem tagged_fst (g : ℕ → P) (s : P) (l : Letters) :
    (tagged g s l).map (fun p => p.1.1) = l.map Prod.fst := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [tagged, ih]

theorem tagged_append (g : ℕ → P) (s : P) (l r : Letters) :
    tagged g s (l ++ r) = tagged g s l ++ tagged g (s * lift g (mk l)) r := by
  induction l generalizing s with
  | nil => simp [tagged, lift_mk]
  | cons a l ih => simp [tagged, ih, lift_mk, mul_assoc]

theorem mem_tagged {g : ℕ → P} {s : P} {l : Letters} {a : ℕ} {z : P} :
    (a,z) ∈ (tagged g s l).map Prod.fst ↔
    ∃ (m : Letters) (b : Bool) (r : Letters), l = m ++ (a,b)::r ∧
      cond b (s * lift g (mk m)) (s * lift g (mk m) * (g a)⁻¹) = z := by
  constructor
  · induction l generalizing s with
    | nil => simp [tagged]
    | cons c l ih =>
      rcases c with ⟨x,d⟩
      simp only [tagged, List.map_cons, List.mem_cons, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | h)
      · exact ⟨[],d,l,rfl,by simp [lift_mk]⟩
      · obtain ⟨m,b,r,rfl,e⟩ := ih h
        exact ⟨(x,d)::m,b,r,rfl,by simpa [lift_mk, mul_assoc] using e⟩
  · rintro ⟨m,b,r,rfl,rfl⟩
    simp [tagged_append, tagged]

variable {X : Type v} [Group X]

theorem tagged_eval (f : ℕ → P → X) (g : ℕ → P) (s z : P) (l : Letters) :
    (lift (fun a => (⟨f a, g a⟩ : X ≀ᵣ P)) (mk l)).left (s⁻¹ * z) =
      lift (fun p : ℕ × P => f p.1 (p.2⁻¹ * z)) (mk (tagged g s l)) := by
  induction l generalizing s with
  | nil => simp [lift_mk, tagged]
  | cons c l ih =>
    rcases c with ⟨a,b⟩
    cases b
    · specialize ih (s * (g a)⁻¹)
      simp [lift_mk, tagged, mul_assoc] at ih ⊢
      rw [ih]
    · specialize ih (s * g a)
      simp [lift_mk, tagged, mul_assoc] at ih ⊢
      rw [ih]

theorem lift_right (f : ℕ → P → X) (g : ℕ → P) (w : FreeGroup ℕ) :
    (lift (fun a => (⟨f a, g a⟩ : X ≀ᵣ P)) w).right = lift g w :=
  lift_comp RegularWreathProduct.rightHom (fun a => (⟨f a, g a⟩ : X ≀ᵣ P)) w

end K855.Word
