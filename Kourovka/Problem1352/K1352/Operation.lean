import K1352.Unique

namespace K1352.Forest
noncomputable section
open Classical
variable {I X Y : Type} {T : I → Theory} {F : Forest T X} {j : I} [AddCommGroup X]
variable (m : F.Matching F.beta j)
variable (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)
include hadd

theorem Matching.get_op :
    ∃ op : ∀ {Y : Type}, Model (T j) Y → Y → Y → Y → Y,
      (∀ {Y : Type} (B : Model (T j) Y) (b : Y) (f : X → Y), Pres (F.m j) B f →
        F.Fixed j b f → ∀ x y, m.Rules b f x → m.Rules b f y → m.Rules b f (x+y) →
          op B b (f x) (f y) = f (x+y)) ∧
      ∀ {Y Z : Type} (B : Model (T j) Y) (C : Model (T j) Z) (l : Y → Z),
        Pres B C l → ∀ b x y, l (op B b x y) = op C (l b) (l x) (l y) := by
  let A : Finset ℕ := {0,1}
  have ha : 1 < A.card := by decide
  have svA : F.sv A = F.v 0 + F.v 1 := Finset.sum_pair (by decide)
  have witness {Y : Type} (B : Model (T j) Y) (b r t : Y) :
      ∃ f, Pres (F.m j) B f ∧ F.Fixed j b f ∧
        m.Rules b f (F.v 0) ∧ m.Rules b f (F.v 1) ∧ m.Rules b f (F.v 0 + F.v 1) ∧
        f (F.v 0) = r ∧ f (F.v 1) = t := by
    obtain ⟨f,hf,h0,hv,hR⟩ := m.many hadd B b (fun n => if n = 0 then r else t)
    have h1 (n : ℕ) : m.Rules b f (F.v n) := by
      simpa [sv] using hR {n} (by simp)
    refine ⟨f,hf,h0,h1 0,h1 1,?_,by simpa using hv 0,by simpa using hv 1⟩
    rw [← svA]
    exact hR A (by simp [A])
  let op {Y : Type} (B : Model (T j) Y) (b r t : Y) :=
    (witness B b r t).choose (F.v 0 + F.v 1)
  have pair {Y : Type} (B : Model (T j) Y) (b : Y) (f : X → Y)
      (hf : Pres (F.m j) B f) (h0 : F.Fixed j b f) (x y : X) (hx : m.Rules b f x)
      (hy : m.Rules b f y) (hs : m.Rules b f (x+y)) :
      op B b (f x) (f y) = f (x+y) := by
    let g := (witness B b (f x) (f y)).choose
    have hg : Pres (F.m j) B g ∧ F.Fixed j b g ∧
        m.Rules b g (F.v 0) ∧ m.Rules b g (F.v 1) ∧ m.Rules b g (F.v 0 + F.v 1) ∧
        g (F.v 0) = f x ∧ g (F.v 1) = f y := (witness B b (f x) (f y)).choose_spec
    obtain ⟨hp,hg0,hg1,hg2,hg3,hgx,hgy⟩ := hg
    let k := F.sub (fun n => if n = 0 then x else y)
    have hk : Endo F.m k := F.endo_sub _
    have kx : k (F.v 0) = x := by simp [k]
    have ky : k (F.v 1) = y := by simp [k]
    have ks : k (F.sv A) = x + y := by rw [svA,hadd _ hk,kx,ky]
    have hs' : m.Rules b g (F.sv A) := by rwa [svA]
    have ee := m.unique_sum hadd ha hp (hf.comp (hk j)) hg0 (h0.pull hk)
      (by
        intro n hn
        rcases (show n = 0 ∨ n = 1 by simpa [A] using hn) with rfl | rfl
        · exact hg1
        · exact hg2)
      (by
        intro n hn
        apply Matching.Rules.pull hk
        rcases (show n = 0 ∨ n = 1 by simpa [A] using hn) with rfl | rfl
        · rwa [kx]
        · rwa [ky])
      hs' (Matching.Rules.pull hk (by rwa [ks]))
      (by
        intro n hn
        rcases (show n = 0 ∨ n = 1 by simpa [A] using hn) with rfl | rfl
        · rw [Function.comp_apply, kx, hgx]
        · rw [Function.comp_apply, ky, hgy])
    rw [Function.comp_apply, ks, svA] at ee
    exact ee
  refine ⟨@op, @pair, ?_⟩
  intro Y Z B C l hl b x y
  obtain ⟨f,hf,h0,hx,hy,hs,fx,fy⟩ := witness B b x y
  have h0' : F.Fixed j (l b) (l ∘ f) := fun w hw hr => congrArg l (h0 _ hw hr)
  rw [← fx, ← fy, pair B b f hf h0 _ _ hx hy hs]
  exact (pair C (l b) (l ∘ f) (hl.comp hf) h0' _ _ (hx.push l) (hy.push l) (hs.push l)).symm

end
end K1352.Forest
