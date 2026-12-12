import K1352.SumFinite
import K1352.Sub
import Mathlib.Logic.Equiv.Basic

namespace K1352.Forest

variable {I X : Type} {T : I → Theory} (F : Forest T X)

theorem sum_support_inter {x : X} {s t : Set ℕ} (hs : F.supported x s) (ht : F.supported x t) :
    F.supported x (s ∩ t) := by
  classical
  intro f g hf hg hfg
  let a := fun n => if n ∈ s then f (F.v n) else g (F.v n)
  apply Eq.trans (hs f (F.sub a) hf (F.endo_sub a) ?_)
  · exact ht _ _ (F.endo_sub a) hg (by
      intro n hn
      by_cases h : n ∈ s
      · simpa [a, h] using hfg n ⟨h,hn⟩
      · simp [a,h])
  · intro n hn
    simp [a,hn]

theorem sum_support_of_avoids {x : X} {s : Set ℕ} (h : ∀ n ∉ s, F.avoids n x) :
    F.supported x s := by
  obtain ⟨b,hb,hkids⟩ := F.sum_finite_support x
  suffices H : F.supported x (s ∪ ↑b) → F.supported x s from
    H (F.sum_support_mono hb fun _ ha => .inr ha)
  clear hb hkids
  induction b using Finset.induction_on with
  | empty => simp
  | @insert n b _ ih =>
    intro hx
    apply ih
    by_cases hn : n ∈ s
    · refine F.sum_support_mono hx ?_
      rintro k (hk | hk)
      · exact .inl hk
      rcases Finset.mem_insert.mp hk with rfl | hkb
      · exact .inl hn
      · exact .inr hkb
    · refine F.sum_support_mono (F.sum_support_inter hx (h n hn)) ?_
      rintro k ⟨hk | hk, hkn⟩
      · exact .inl hk
      · exact .inr ((Finset.mem_insert.mp hk).resolve_left hkn)

theorem sum_avoids_of_supported {x : X} {s : Set ℕ} {n : ℕ}
    (hx : F.supported x s) (hn : n ∉ s) : F.avoids n x :=
  F.sum_support_mono hx fun _ hk he => hn (he ▸ hk)

-- A common argument for all vertices under permutations, and for vertices
-- depending on a fixed variable under the shear automorphisms.
theorem sum_transport {p : X → Prop} {f : X → X}
    (hf : Endo F.m f) (hinj : Function.Injective f)
    (hp : ∀ x, p (f x) ↔ p x)
    (hup : ∀ {x y}, y ∈ F.kids x → p y → p x)
    (hv : ∀ n, p (F.v n) → F.root (f (F.v n)) = none)
    (x : X) (hx : p x) :
    F.root (f x) = F.root x ∧ ∀ z ∈ F.kids (f x), p z → ∃ y ∈ F.kids x, f y = z := by
  classical
  induction x using (measure F.ht).wf.induction with
  | h x ih =>
    cases hr : F.root x with
    | none =>
      obtain ⟨n, rfl⟩ := F.isVar x hr
      refine ⟨hv n hx, ?_⟩
      obtain ⟨m, hm⟩ := F.isVar _ (hv n hx)
      simp [hm, F.vkids]
    | some i =>
      have pull (z : X) (hz : z ∈ F.names i (f x)) (hpz : p z) :
          ∃ y ∈ F.kids x, f y = z := by
        obtain ⟨y,hy,hyz⟩ := F.names_map hf i x z hz
        have hy' : y ∈ F.kids x := by simpa [names, hr] using hy
        by_cases he : F.root (f y) = some i
        · have hzy : z ∈ F.kids (f y) := by simpa [names, he] using hyz
          have hpy := (hp y).mp (hup hzy hpz)
          have hry := (ih y (F.lower hy') hpy).1
          exact False.elim (F.alien hr hy' (hry.symm.trans he))
        · exact ⟨y, hy', (show z = f y by simpa [names, he] using hyz).symm⟩
      have hroot : F.root (f x) = some i := by
        by_contra h
        obtain ⟨y,hy,he⟩ := pull (f x) (by simp [names, h]) ((hp x).mpr hx)
        have := F.lower hy
        rw [hinj he] at this
        exact Nat.lt_irrefl _ this
      refine ⟨hroot, ?_⟩
      intro z hz
      exact pull z (by simpa [names, hroot] using hz)

theorem kid_support {x y : X} {s : Set ℕ}
    (hx : F.supported x s) (hy : y ∈ F.kids x) : F.supported y s := by
  classical
  apply F.sum_support_of_avoids
  intro n hn
  obtain ⟨b,hb,hkids⟩ := F.sum_finite_support x
  let m := (insert n b : Finset ℕ).max' (Finset.insert_nonempty _ _) + 1
  have fresh (k : ℕ) (hk : k ∈ insert n b) : k ≠ m :=
    Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_max' _ _ hk))
  let a := fun k => F.v (Equiv.swap n m k)
  let f := F.sub a
  have hf : Endo F.m f := F.endo_sub _
  have hf2 : f ∘ f = id := by
    apply F.ext_endo (fun i => (hf i).comp (hf i)) (fun i => Pres.ident _)
    intro k
    simp [f,a]
  have hinj : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse f f from fun k => congrFun hf2 k)
  have fix : f x = x := by
    refine F.sum_support_inter hx hb f id hf (fun _ => Pres.ident _) ?_
    intro k hk
    have hkn : k ≠ n := fun he => hn (he ▸ hk.1)
    have hkm := fresh k (Finset.mem_insert_of_mem hk.2)
    simp [f, a, Equiv.swap_apply_of_ne_of_ne hkn hkm]
  have move := (F.sum_transport (p := fun _ => True) hf hinj (fun _ => Iff.rfl)
    (fun _ _ => trivial) (fun k _ => by simp [f, a, F.vroot]) x trivial).2
  rw [fix] at move
  obtain ⟨z, hz, rfl⟩ := move y hy trivial
  intro g h hg hh he
  refine hkids z hz (g ∘ f) (h ∘ f) (fun i => (hg i).comp (hf i))
    (fun i => (hh i).comp (hf i)) ?_
  intro k hk
  have hn' : Equiv.swap n m k ≠ n := by
    intro eq
    have := congrArg (Equiv.swap n m) eq
    exact fresh k (Finset.mem_insert_of_mem hk) (by simpa using this)
  simpa [f,a] using he _ hn'

end K1352.Forest
