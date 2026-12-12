import K2148.SideShift
import K2148.SeparatorList

/-! A lift through a specified point on a quotient geodesic survives every
allowed side correction. Closed lifts give thin quotient intervals. -/

namespace K2148.Cay
open Correction Classical
noncomputable section
variable {G Q : Type} [Group G] [Group Q] {H : Subgroup G} {X Y : Cay G} {Z : Cay Q}
  {K D : ℕ} {p : G →* Q} {u : G} {f : G ⧸ H → G} {B : ℝ}
  {M : Marking G (G ⧸ H) B}

def Side (Y : Cay G) (p : G →* Q) (Z : Cay Q) (a b c : Q) : Set G :=
  {x | p x = a⁻¹ * b ∧ Y.d 1 x = Z.d a b ∧ ∃ y, p y = a⁻¹ * c ∧ Y.Between 1 x y}

theorem Push.between (hp : Y.Push p Z) {a b c : Q} {x y z : G}
    (hx : p x = a) (hy : p y = b) (hd : Y.d x y = Z.d a b)
    (he : Y.Between x y z) (hz : p z = c) : Z.Between a b c := by
  subst a b c
  have := hp.1 x z
  have := hp.1 z y
  have := Z.tri (p x) (p z) (p y)
  unfold Between at *
  omega

theorem Push.side (hp : Y.Push p Z) {a b c : Q} (hc : Z.Between a b c) :
    (Y.Side p Z a b c).Nonempty := by
  obtain ⟨y,hy,hdy⟩ := hp.2 a c
  obtain ⟨z,hz,hdz⟩ := hp.2 c b
  have he : p (y*z) = a⁻¹*b := by simp [hy,hz,mul_assoc]
  have h₁ := hp.1 1 (y*z)
  rw [map_one, he, ← Z.left a, mul_one, mul_inv_cancel_left] at h₁
  have h₂ := Y.tri 1 y (y*z)
  have h₃ : Y.d y (y*z) = Z.d c b := by simpa only [mul_one] using (Y.left y 1 z).trans hdz
  unfold Between at hc
  exact ⟨y*z,he,by omega,y,hy,by unfold Between; omega⟩

theorem Push.permitted (hp : Y.Push p Z) (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (ht : ∀ a b, (M.marks a b).map Prod.fst = hf.seps hs a b)
    (he : Equivariant (MonoidHom.id G) f) (hu : f (QuotientGroup.mk 1) = u)
    (hm : u ∈ H) (hz : p u = 1) (a b c : Q) : M.Permitted f (Y.Side p Z a b c) := by
  rintro x ⟨hx,hd,y,hy,hby⟩ g l hl
  rw [ht] at hl
  obtain ⟨q,hq,hq₀,hqx,hqy⟩ := Y.geodesic_through hby
  have ho := (hf.ordered_seps hs g (g*x)).increasing
  rw [← hl] at ho
  obtain ⟨r,hr,hrx,hrp,hr₀⟩ := shift_path hf hs he hu hm hz hq hq₀ g l ho
    (by intro U hU; rw [hqx]; exact (hf.mem_seps hs).mp (hl ▸ hU)) 0
    (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  rw [hqx] at hrx
  have hr0 : r 0 = 1 := (hr₀ 0 le_rfl).trans hq₀
  have he₁ := hrp (Y.d 1 x)
  rw [hqx,hx] at he₁
  have hd₁ := hp.1 1 (r (Y.d 1 x))
  rw [map_one,he₁,← Z.left a,mul_one,mul_inv_cancel_left] at hd₁
  have hd₂ := hr.dist (Nat.zero_le (Y.d 1 x)) le_rfl
  rw [hr0,Nat.sub_zero] at hd₂
  rw [← hrx]
  refine ⟨he₁,by omega,r (Y.d 1 y),by rw [hrp,hqy,hy],?_⟩
  unfold Between at *
  have hle : Y.d 1 y ≤ Y.d 1 x := by omega
  have ha := hr.dist (Nat.zero_le _) hle
  rw [hr0] at ha
  have := hr.dist hle le_rfl
  have := Y.tri 1 (r (Y.d 1 y)) (r (Y.d 1 x))
  omega

def Closes (M : Marking G (G ⧸ H) B) (f : G ⧸ H → G) (p : G →* Q) : Prop :=
  ∀ A B C : Set G, M.Permitted f A → M.Permitted f B → M.Permitted f C →
    ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, p (x*y*z) = 1 →
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a*b*c = 1

theorem Push.thin (hp : Y.Push p Z) (hd : Y.Thin D) (sur : Function.Surjective p)
    (closed : Closes M f p) (ok : ∀ a b c, M.Permitted f (Y.Side p Z a b c)) : Z.Thin D := by
  intro a b c v hv
  obtain ⟨l,hl⟩ := hp.side hv
  obtain ⟨m,hm⟩ := hp.side (a := b) (b := c) (c := b) (by simp [Between,Z.self])
  obtain ⟨n,hn⟩ := hp.side (a := c) (b := a) (c := c) (by simp [Between,Z.self])
  obtain ⟨x,⟨hx,dx,t,ht,hbt⟩, y,⟨hy,dy,_⟩,z,⟨hz,dz,_⟩,he⟩ :=
    closed _ _ _ (ok a b v) (ok b c b) (ok c a c) l hl m hm n hn
      (by simp only [map_mul,hl.1,hm.1,hn.1]; group)
  obtain ⟨g,hg⟩ := sur a
  have h₁ : p (g*x) = b := by rw [map_mul,hg,hx,mul_inv_cancel_left]
  have h₂ : p (g*x*y) = c := by rw [map_mul,h₁,hy,mul_inv_cancel_left]
  have h₃ : p (g*t) = v := by rw [map_mul,hg,ht,mul_inv_cancel_left]
  have d₁ : Y.d g (g*x*y) = Z.d a c := by
    have e : g*x*y*z = g := by
      calc
        _ = g*(x*y*z) := by group
        _ = g := by rw [he,mul_one]
    rw [Z.symm,← dz,Y.symm g,← Y.left (g*x*y) 1 z,mul_one,e]
  have d₂ : Y.d (g*x*y) (g*x) = Z.d c b := by
    rw [Y.symm,Z.symm,← dy,← Y.left (g*x) 1 y,mul_one]
  have hgv : Y.Between g (g*x) (g*t) := by
    have he' : Y.Between (g*1) (g*x) (g*t) := by
      simpa only [Between,Y.left] using hbt
    rwa [mul_one] at he'
  obtain ⟨w,hw,hdw⟩ := hd _ _ (g*x*y) _ hgv
  refine ⟨p w,?_,by rw [← h₃]; exact (hp.1 _ _).trans hdw⟩
  exact hw.imp (fun h => hp.between hg h₂ d₁ h rfl) (fun h => hp.between h₂ h₁ d₂ h rfl)

end
end K2148.Cay
