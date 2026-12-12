import IAG.Core

/-! Passing to a limit of the construction. Record inverse values too, so
no compatibility of arbitrary finite restrictions has to be assumed. -/
set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup
universe u
variable {X : Type u} {S T : Set X} {a b : Aut X}

def vals (g : Aut X) (x : X) := (g (of x), g⁻¹ (of x))

def cover (a : Aut X) (S T : Set X) : Prop :=
  ∀ x ∈ S, ∃ K : Set X, K.Finite ∧ x ∈ K ∧ K ⊆ T ∧ Cl a K

def stable (h g : Aut X) (A : Set X) : Prop :=
  IA g ∧ LF g A ∧ LF (h * g) A

def progress (h g : Aut X) (S T : Set X) : Prop :=
  IA g ∧ cover g S T ∧ cover (h * g) S T

theorem LF.cl (h : LF a S) : Cl a S := by
  intro x hx
  obtain ⟨T,_,ht,hs,hc⟩ := h x hx
  exact ⟨mono hs (hc x ht).1, mono hs (hc x ht).2⟩

theorem cover.ag (h : cover a S T) (ha : Ag b a T) : cover b S T := by
  intro x hx
  obtain ⟨K, hf, hk, hi, hc⟩ := h x hx
  exact ⟨K,hf,hk,hi,hc.ag (fun i h => ha i (hi h))⟩

theorem Ag.left (h : Ag a b S) (c : Aut X) : Ag (c * a) (c * b) S :=
  fun i hi => congrArg c (h i hi)

theorem stable.ag {h : Aut X} (hs : stable h a S) (hb : IA b) (hag : Ag b a S) :
    stable h b S :=
  ⟨hb, cover.ag hs.2.1 hag, cover.ag hs.2.2 (hag.left h)⟩

open scoped Classical in
private def fromLetters (A : Set X) (f : X → FreeGroup X) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift fun i => if i ∈ A then f i else of i

private theorem inLetters {f : X → FreeGroup X} {i : X} (hi : i ∈ S) :
    fromLetters S f (of i) = f i := by simp [fromLetters, hi]

private theorem outLetters {f : X → FreeGroup X} {i : X} (hi : i ∉ S) :
    fromLetters S f (of i) = of i := by simp [fromLetters, hi]

private theorem letters_left {f g : X → FreeGroup X}
    (he : ∀ i ∈ S, ∃ (v : Aut X) (K : Set X), i ∈ K ∧ K ⊆ S ∧ Cl v K ∧
      (∀ j ∈ K, v (of j) = f j) ∧ (∀ j ∈ K, v⁻¹ (of j) = g j)) :
    Function.LeftInverse (fromLetters S g) (fromLetters S f) := by
  have e : (fromLetters S g).comp (fromLetters S f) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    change fromLetters S g (fromLetters S f (of i)) = of i
    by_cases hi : i ∈ S
    · obtain ⟨v,K,hk,hsub,hc,hf,hg⟩ := he i hi
      have a : ∀ j ∈ K, fromLetters S g (of j) = v⁻¹ (of j) :=
        fun j hj => (inLetters (hsub hj)).trans (hg j hj).symm
      rw [inLetters hi, ← hf i hk, on_span _ (v⁻¹).toMonoidHom a (hc i hk).1]
      exact MulAut.inv_apply_self _ v _
    · rw [outLetters hi, outLetters hi]
  exact DFunLike.congr_fun e

theorem takeLimit (h : Aut X) (B : Set X) (f : X → FreeGroup X × FreeGroup X)
    (hyp : ∀ x ∈ B, ∃ (w : Aut X) (S T : Set X), x ∈ S ∧ S ⊆ T ∧ T ⊆ B ∧
          Set.EqOn (vals w) f T ∧ progress h w S T) :
    ∃ w : Aut X, stable h w B ∧ Set.EqOn (vals w) f B := by
  let u := fun x => (f x).1
  let v := fun x => (f x).2
  have he : ∀ i ∈ B, ∃ (g : Aut X) (K : Set X), i ∈ K ∧ K ⊆ B ∧ Cl g K ∧
      (∀ j ∈ K, g (of j) = u j) ∧ (∀ j ∈ K, g⁻¹ (of j) = v j) := by
    intro i hi
    obtain ⟨g,S,T,hs,_,ht,heq,_,hc,_⟩ := hyp i hi
    obtain ⟨K,_,hk,hi',ha⟩ := hc i hs
    exact ⟨g,K,hk,hi'.trans ht,ha, fun j hj => congrArg Prod.fst (heq (hi' hj)),
      fun j hj => congrArg Prod.snd (heq (hi' hj))⟩
  have left := letters_left he
  have right : Function.RightInverse (fromLetters B v) (fromLetters B u) := by
    apply letters_left
    intro i hi
    obtain ⟨g,K,hk,hsub,hc,hf,hg⟩ := he i hi
    exact ⟨g⁻¹,K,hk,hsub,hc.inv,hg,by rwa [inv_inv]⟩
  let a : Aut X := MulEquiv.ofBijective (fromLetters B u) ⟨left.injective,right.surjective⟩
  have ag : Set.EqOn (vals a) f B := by
    intro i hi
    refine Prod.ext (inLetters (f := u) hi) ?_
    change a⁻¹ (of i) = v i
    apply a.injective
    rw [MulAut.apply_inv_self]
    change of i = fromLetters B u (v i)
    rw [← inLetters (f := v) hi]
    exact (right _).symm
  have ia : IA a := by
    apply ia_of
    intro i
    by_cases hi : i ∈ B
    · obtain ⟨g,S,T,hs,hst,_,heq,hg,_⟩ := hyp i hi
      have ha : a (of i) = g (of i) := congrArg Prod.fst ((ag hi).trans (heq (hst hs)).symm)
      rw [ha, hg]
    · exact congrArg Abelianization.of (outLetters (f := u) hi)
  refine ⟨a, ⟨ia, ?_, ?_⟩, ag⟩
  · intro i hi
    obtain ⟨g,S,T,hs,_,ht,heq,_,hc,_⟩ := hyp i hi
    have eq : Ag a g T := fun j hj => congrArg Prod.fst ((ag (ht hj)).trans (heq hj).symm)
    obtain ⟨K,hf,hk,hs',ha⟩ := hc.ag eq i hs
    exact ⟨K,hf,hk,hs'.trans ht,ha⟩
  · intro i hi
    obtain ⟨g,S,T,hs,_,ht,heq,_,_,hc⟩ := hyp i hi
    have eq : Ag a g T := fun j hj => congrArg Prod.fst ((ag (ht hj)).trans (heq hj).symm)
    obtain ⟨K,hf,hk,hs',ha⟩ := hc.ag (eq.left h) i hs
    exact ⟨K,hf,hk,hs'.trans ht,ha⟩

end IAG
