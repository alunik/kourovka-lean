import K2180.Arena
import K2180.Sparsify

/-! A new assignment at selected sites is an allowed arbitrary assignment
on the old family, with equality at every point, including accumulation points. -/
namespace K2180.Arena
open Local Recursion History Ports Set K2179.Selectors
open K2179.Localized (Site)
open scoped Classical
noncomputable section
variable {A : Base.Alphabet} {C U V : Sites} {α : Type}

def restrict (sub : U.T ⊆ C.T) (v : C.T → Line) : U.T → Line :=
  fun p => v ⟨p,sub p.property⟩

def put (sub : U.T ⊆ C.T) (v : C.T → Line) (r : U.T → Line) (i : C.T) :=
  if h : i.val ∈ U.T then r ⟨i,h⟩ else v i

theorem put_selected (sub : U.T ⊆ C.T) (v : C.T → Line) (r : U.T → Line) :
    restrict sub (put sub v r) = r := by
  funext p
  simp [restrict,put,p.property]

theorem put_elsewhere (s : U.T ⊆ C.T) (t : V.T ⊆ C.T) (h : Disjoint U.T V.T)
    (v : C.T → Line) (r : U.T → Line) :
    restrict t (put s v r) = restrict t v := by
  funext p
  have hn : p.val ∉ U.T := fun hp => disjoint_left.mp h hp p.property
  simp [restrict,put,hn]

theorem put_regular (s : U.T ⊆ C.T) {v : C.T → Line} {r : U.T → Line}
    (hv : Regular (C := C) v) (hr : Regular (C := U) r) :
    Regular (C := C) (put s v r) := by
  obtain ⟨m,hm⟩ := hv
  obtain ⟨n,hn⟩ := hr
  refine ⟨m+n+U.radius,?_⟩
  intro i j e
  have he := U.rule i j (word_shrink e (by omega : U.radius ≤ m+n+U.radius))
  by_cases h : i.val ∈ U.T
  · rw [put,put,dif_pos h,dif_pos (he.mp h)]
    exact hn _ _ (word_shrink e (by omega : n ≤ m+n+U.radius))
  rw [put,put,dif_neg h,dif_neg (mt he.mpr h)]
  exact hm _ _ (word_shrink e (by omega : m ≤ m+n+U.radius))

theorem selected (z : State A C α) (s : U.T ⊆ C.T) :
    Carries (Pattern.ports U z.a z.b) (z.m.s (Base.extra A)) (restrict s z.value) :=
  fun i => z.carries (⟨i.1.val,s i.1.property⟩,i.2)

theorem sub_modify (z : State A C α) (s : U.T ⊆ C.T) (v : U.T → Line) :
    modify (Pattern.ports C z.a z.b) (z.m.s (Base.extra A)) z.value (put s z.value v) =
    modify (Pattern.ports U z.a z.b) (z.m.s (Base.extra A)) (restrict s z.value) v := by
  ext x
  by_cases hx : Hit (Pattern.boxes U z.a) x
  · obtain ⟨⟨p,i⟩,t,rfl⟩ := hx
    refine Eq.trans ?_ ((selected z s).changed v (p,i) t).symm
    have eq := z.carries.changed (put s z.value v) (⟨p.val,s p.property⟩,i) t
    have he : put s z.value v ⟨p.val,s p.property⟩ = v p := congrFun (put_selected s z.value v) p
    change _ = Pattern.boxes C z.b (⟨p.val,s p.property⟩,i) (put s z.value v ⟨p.val,s p.property⟩ t) at eq
    rw [he] at eq
    exact eq
  rw [(selected z s).off v hx]
  by_cases h : Hit (Pattern.boxes C z.a) x
  · obtain ⟨⟨p,i⟩,t,rfl⟩ := h
    have hn : p.val ∉ U.T := fun hp => hx ⟨(⟨p.val,hp⟩,i),t,rfl⟩
    refine (z.carries.changed (put s z.value v) (p,i) t).trans (Eq.trans ?_ (z.carries (p,i) t).symm)
    have he : put s z.value v p = z.value p := dif_neg hn
    exact congrArg (Pattern.boxes C z.b (p,i)) (DFunLike.congr_fun he t)
  exact z.carries.off _ h

def alter (z : State A C α) (s : U.T ⊆ C.T) (v : U.T → Line) (h : Regular (C := U) v) :=
  z.change (put s z.value v) (put_regular s z.regular h)

theorem alter_tuple (z : State A C α) (s : U.T ⊆ C.T) (v : U.T → Line)
    (h : Regular (C := U) v) :
    (alter z s v h).m.s = Function.update z.m.s (Base.extra A)
      (modify (Pattern.ports U z.a z.b) (z.m.s (Base.extra A)) (restrict s z.value) v) := by
  rw [← sub_modify]; rfl

theorem inside (B : Stage A) {z : State A B.C B.α} (hz : z ∈ B.states)
    (s : U.T ⊆ B.C.T) (v : U.T → Line) (h : Regular (C := U) v) :
    alter z s v h ∈ B.states := B.choose z hz _ _

theorem Pair_const {D : ℤ} {r : ℕ} (P : Pair C D r)
    (v : C.T → Line) (e : ∀ p q : C.T, label r p = label r q → v p = v q) :
    ∃ a b, restrict P.subU v = (fun _ => a) ∧ restrict P.subV v = (fun _ => b) := by
  obtain ⟨u,hu⟩ := P.U.nonempty
  obtain ⟨w,hw⟩ := P.V.nonempty
  exact ⟨v ⟨u,P.subU hu⟩,v ⟨w,P.subV hw⟩,
    funext fun p => e _ _ (P.matchU p p.property u hu),
    funext fun p => e _ _ (P.matchV p p.property w hw)⟩

#print axioms sub_modify
end
end K2180.Arena
