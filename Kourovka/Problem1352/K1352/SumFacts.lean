import K1352.SumShear

/-! The operation `focus k t` specializes the kth generator to t and the
others to zero. It detects every summand of a nonconstant unary term.
For nested finite sets, one shear adding their difference sum transports
the entire parent-child relation between terms of full support. -/

namespace K1352.Forest
noncomputable section
variable {I X : Type} {T : I → Theory} (F : Forest T X)

theorem single_root (u : F.Unary) (a : ℕ) : F.root (F.real u (F.v a)) = F.root u.val := by
  let f := F.sub (fun k => F.v (Equiv.swap 0 a k))
  have hf : Endo F.m f := F.endo_sub _
  have hf2 : f ∘ f = id := by
    apply F.ext_endo (fun i => (hf i).comp (hf i)) (fun i => Pres.ident _)
    intro k
    simp [f]
  have hinj : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse f f from fun k => congrFun hf2 k)
  have move := (F.sum_transport (p := fun _ => True) hf hinj (fun _ => Iff.rfl)
    (fun _ _ => trivial) (fun k _ => by simp [f, F.vroot]) u.val trivial).1
  have eq := F.sum_real_map hf u (F.v 0)
  rw [F.sum_real_self] at eq
  rw [eq, show f (F.v 0) = F.v a by simp [f]] at move
  exact move

variable [AddCommGroup X]
variable (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)

def focus (k : ℕ) (t : X) := F.sub (fun n => if n = k then t else 0)

theorem endo_focus (k : ℕ) (t : X) : Endo F.m (F.focus k t) := F.endo_sub _

@[simp] theorem focus_at (k : ℕ) (t : X) : F.focus k t (F.v k) = t := by simp [focus]

theorem focus_away {k n : ℕ} (t : X) (h : n ≠ k) : F.focus k t (F.v n) = 0 := by
  simp [focus,h]

theorem beta_eq (u : F.Unary) : F.beta u.val = F.real u (F.sv {0,1}) := by
  rw [sv, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  rfl

include hadd

theorem focus_sv {k : ℕ} {A : Finset ℕ} (hk : k ∈ A) (t : X) :
    F.focus k t (F.sv A) = t := by
  rw [F.sum_map_sv hadd (F.endo_focus _ _), Finset.sum_eq_single_of_mem k hk,
    F.focus_at]
  exact fun _ _ h => F.focus_away _ h

theorem beta_inj : Set.InjOn F.beta {x | F.supported x {0}} := by
  have retract (x : X) (hx : F.supported x {0}) :
      F.focus 0 (F.v 0) (F.beta x) = x := by
    refine hx (F.focus 0 (F.v 0) ∘ F.beta) id
      (fun i => (F.endo_focus _ _ i).comp (F.endo_sub _ i)) (fun _ => Pres.ident _) ?_
    intro n hn
    simp [Set.mem_singleton_iff.mp hn, beta, hadd _ (F.endo_focus _ _), F.focus_away _ (by decide : (1 : ℕ) ≠ 0)]
  intro x hx y hy he
  exact (retract _ hx).symm.trans ((congrArg (F.focus 0 (F.v 0)) he).trans (retract _ hy))

theorem sum_sv_dep (u : F.Unary) {k : ℕ} {A : Finset ℕ} (hk : k ∈ A) :
    ¬ F.avoids k (F.real u (F.sv A)) := by
  intro h
  apply u.property.2
  intro f g hf hg _
  have e := h _ _ (F.endo_focus k (f (F.v 0))) (F.endo_focus k (g (F.v 0))) (by
    intro n hn
    rw [F.focus_away _ hn, F.focus_away _ hn])
  rw [F.sum_real_map (F.endo_focus _ _), F.sum_real_map (F.endo_focus _ _),
    F.focus_sv hadd hk, F.focus_sv hadd hk, ← F.sum_real_map hf,
    ← F.sum_real_map hg, F.sum_real_self] at e
  exact e

theorem beta_root (u : F.Unary) : F.root (F.beta u.val) ≠ none := by
  rw [F.beta_eq]
  intro h
  obtain ⟨n, hn⟩ := F.isVar _ h
  obtain ⟨k,hk,hne⟩ := Finset.exists_mem_ne
    (show 1 < ({0,1} : Finset ℕ).card by decide) n
  apply F.sum_sv_dep hadd u hk
  rw [hn]
  exact F.sum_avoids_var hne.symm

theorem sum_unique {u v : F.Unary} {A B : Finset ℕ} (ha : A.Nonempty) (_hb : B.Nonempty)
    (eq : F.real u (F.sv A) = F.real v (F.sv B)) : A = B ∧ u = v := by
  have he : A = B := by
    ext k
    constructor
    · intro hk
      by_contra hn
      apply F.sum_sv_dep hadd u hk
      rw [eq]
      exact F.sum_avoids_of_supported (F.sum_real_supported v (F.sum_sv_support hadd B)) hn
    · intro hk
      by_contra hn
      apply F.sum_sv_dep hadd v hk
      rw [← eq]
      exact F.sum_avoids_of_supported (F.sum_real_supported u (F.sum_sv_support hadd A)) hn
  subst B
  refine ⟨rfl, Subtype.ext ?_⟩
  obtain ⟨k,hk⟩ := ha
  have e := congrArg (F.focus k (F.v 0)) eq
  rwa [F.sum_real_map (F.endo_focus _ _), F.sum_real_map (F.endo_focus _ _),
    F.focus_sv hadd hk, F.sum_real_self, F.sum_real_self] at e

theorem shear_sv {a : ℕ} {A : Finset ℕ} (ha : a ∈ A) (t : X) :
    F.shear a t (F.sv A) = t + F.sv A := by
  rw [F.sum_map_sv hadd (F.endo_shear _ _), sv, ← Finset.add_sum_erase A _ ha,
    ← Finset.add_sum_erase A F.v ha, F.shear_at]
  have e : ∑ k ∈ A.erase a, F.shear a t (F.v k) = ∑ k ∈ A.erase a, F.v k :=
    Finset.sum_congr rfl fun _ hk => F.shear_away t (Finset.mem_erase.mp hk).1
  rw [e, add_comm (F.v a) t, add_assoc]

theorem shear_sv_sub {a : ℕ} {A B : Finset ℕ} (ha : a ∈ A) (hs : A ⊆ B) :
    F.shear a (F.sv (B \ A)) (F.sv A) = F.sv B := by
  rw [F.shear_sv hadd ha]
  exact Finset.sum_sdiff hs

theorem avoids_sdiff {a : ℕ} {A : Finset ℕ} (ha : a ∈ A) (B : Finset ℕ) :
    F.avoids a (F.sv (B \ A)) :=
  F.sum_avoids_of_supported (F.sum_sv_support hadd _) fun he => (Finset.mem_sdiff.mp he).2 ha

theorem sum_incidence (u v : F.Unary) {A B : Finset ℕ} (ha : 1 < A.card) (hs : A ⊆ B) :
    F.root (F.real u (F.sv A)) = F.root (F.real u (F.sv B)) ∧
    (F.real v (F.sv A) ∈ F.kids (F.real u (F.sv A)) ↔
      F.real v (F.sv B) ∈ F.kids (F.real u (F.sv B))) := by
  obtain ⟨n,hn,a,ha',hne⟩ := Finset.one_lt_card.mp ha
  have hn' := F.avoids_sdiff hadd hn B
  have ht := F.avoids_sdiff hadd ha' B
  have e (w : F.Unary) : F.shear a (F.sv (B \ A)) (F.real w (F.sv A)) =
      F.real w (F.sv B) := by
    rw [F.sum_real_map (F.endo_shear _ _), F.shear_sv_sub hadd ha' hs]
  have e' (w : F.Unary) : F.shear a (-F.sv (B \ A)) (F.real w (F.sv B)) =
      F.real w (F.sv A) := by
    rw [← e w, F.shear_left hadd ht]
  constructor
  · rw [← e u, (F.shear_transport hadd hne ht hn' _ (F.sum_sv_dep hadd u hn)).1]
  · constructor
    · intro h
      have k := F.shear_kid hadd hne ht hn' h (F.sum_sv_dep hadd v hn)
      rwa [e v, e u] at k
    · intro h
      have k := F.shear_kid hadd hne (F.sum_avoids_neg hadd ht)
        (F.sum_avoids_neg hadd hn') h (F.sum_sv_dep hadd v (hs hn))
      rwa [e' v, e' u] at k

theorem sum_compare (u v : F.Unary) (A : Finset ℕ) (ha : 1 < A.card) :
    F.root (F.real u (F.sv A)) = F.root (F.beta u.val) ∧
    (F.real v (F.sv A) ∈ F.kids (F.real u (F.sv A)) ↔
      F.beta v.val ∈ F.kids (F.beta u.val)) := by
  rw [F.beta_eq, F.beta_eq]
  have h := F.sum_incidence hadd u v ha (show A ⊆ A ∪ {0,1} from Finset.subset_union_left)
  have k := F.sum_incidence hadd u v (show 1 < ({0,1} : Finset ℕ).card by decide)
    (show ({0,1} : Finset ℕ) ⊆ A ∪ {0,1} from Finset.subset_union_right)
  exact ⟨h.1.trans k.1.symm, h.2.trans k.2.symm⟩

theorem sum_root (u : F.Unary) (A : Finset ℕ) (ha : 1 < A.card) :
    F.root (F.real u (F.sv A)) = F.root (F.beta u.val) := (F.sum_compare hadd u u A ha).1

end
end K1352.Forest
