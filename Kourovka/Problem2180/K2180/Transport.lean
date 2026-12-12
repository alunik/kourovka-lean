import K2179.Words

/-!
Transport by a single access word. The stack and the target are genuine
increasing bijections of the real line. Supports may be unions of infinitely
many strips, and no assumption at accumulation points is used.
-/
namespace K2180.Transport
open Set
open K2179.Localized (Supported Site chart Placed Separated region)
noncomputable section

abbrev Line := ℝ ≃o ℝ

section Pasting

variable {ι : Type*} {D : ι → Set ℝ} {f : ι → Line}

/-- Paste full-line maps with disjoint supports. No local finiteness is needed. -/
def action (D : ι → Set ℝ) (f : ι → Line) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i, x ∈ D i then f h.choose x else x

theorem action_on (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (f : ι → Line) (i : ι) {x : ℝ} (hx : x ∈ D i) : action D f x = f i x := by
  have h : ∃ j, x ∈ D j := ⟨i,hx⟩
  have hi : h.choose = i := by
    by_contra ne
    exact Set.disjoint_left.mp (hd ne) h.choose_spec hx
  rw [action, dite_eq_left h, hi]

theorem action_off (f : ι → Line) {x : ℝ} (hx : ¬ ∃ i, x ∈ D i) :
    action D f x = x := by rw [action, dite_eq_right hx]

theorem action_strict (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : ∀ i, Supported (D i) (f i)) : StrictMono (action D f) := by
  intro x y hxy
  by_cases hx : ∃ i, x ∈ D i
  · obtain ⟨i,hx⟩ := hx
    rw [action_on hd f i hx]
    by_cases hy : y ∈ D i
    · rw [action_on hd f i hy]
      exact (f i).strictMono hxy
    by_cases hz : ∃ j, y ∈ D j
    · obtain ⟨j,hj⟩ := hz
      have ne : i ≠ j := fun e => hy (e.symm ▸ hj)
      have n : f i x ∉ D j := Set.disjoint_left.mp (hd ne) ((hs i).maps hx)
      have h : f j (f i x) < f j (f i y) := (f j).strictMono ((f i).strictMono hxy)
      rw [hs j _ n, hs i y hy] at h
      rw [action_on hd f j hj]
      exact h
    rw [action_off f hz]
    exact ((f i).strictMono hxy).trans_le (hs i y hy).le
  rw [action_off f hx]
  by_cases hy : ∃ j, y ∈ D j
  · obtain ⟨j,hy⟩ := hy
    rw [action_on hd f j hy]
    exact (hs j x (fun h => hx ⟨j,h⟩)).symm.le.trans_lt ((f j).strictMono hxy)
  rw [action_off f hy]
  exact hxy

theorem action_onto (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : ∀ i, Supported (D i) (f i)) : Function.Surjective (action D f) := by
  intro y
  by_cases hy : ∃ i, y ∈ D i
  · obtain ⟨i,hy⟩ := hy
    exact ⟨(f i).symm y, (action_on hd f i ((hs i).inv.maps hy)).trans
      ((f i).apply_symm_apply y)⟩
  exact ⟨y, action_off f hy⟩

def paste (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : ∀ i, Supported (D i) (f i)) : Line :=
  StrictMono.orderIsoOfSurjective _ (action_strict hd hs) (action_onto hd hs)

theorem paste_on (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : ∀ i, Supported (D i) (f i)) (i : ι) {x : ℝ} (hx : x ∈ D i) :
    paste hd hs x = f i x := action_on hd f i hx

theorem paste_off (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : ∀ i, Supported (D i) (f i)) {x : ℝ} (hx : ¬ ∃ i, x ∈ D i) :
    paste hd hs x = x := action_off f hx

end Pasting

variable {Z I L : Set ℝ} {S h W C R : Line}

theorem supported_mono (hh : Supported I h) (hi : I ⊆ L) : Supported L h :=
  fun x hx => hh x (fun e => hx (hi e))

theorem supported_conj (hh : Supported I h) (hc : MapsTo C I Z) :
    Supported Z (C * h * C⁻¹) := by
  intro x hx
  have hn : C.symm x ∉ I := fun e => hx (by simpa using hc e)
  change C (h (C.symm x)) = x
  rw [hh _ hn, C.apply_symm_apply]

def level (S : Line) (Z : Set ℝ) (n : ℕ) := (S ^ n) '' Z

def Wanders (S : Line) (Z : Set ℝ) : Prop :=
  Pairwise fun n m => Disjoint (level S Z n) (level S Z m)

theorem pow_next (S : Line) (n : ℕ) (x : ℝ) :
    (S ^ (n+1)) x = S ((S ^ n) x) := by rw [pow_succ']; rfl

theorem level_supp (S : Line) (hh : Supported Z h) (n : ℕ) :
    Supported (level S Z n) ((S ^ n) * h * (S ^ n)⁻¹) :=
  supported_conj hh (fun x hx => ⟨x, hx, rfl⟩)

def stack (hw : Wanders S Z) (hh : Supported Z h) : Line :=
  paste hw (level_supp S hh)

theorem stack_on (hw : Wanders S Z) (hh : Supported Z h) (n : ℕ)
    {x : ℝ} (hx : x ∈ Z) : stack hw hh ((S ^ n) x) = (S ^ n) (h x) := by
  rw [stack, paste_on hw (level_supp S hh) n ⟨x,hx,rfl⟩]
  change (S ^ n) (h ((S ^ n).symm ((S ^ n) x))) = _
  rw [OrderIso.symm_apply_apply]

theorem stack_off (hw : Wanders S Z) (hh : Supported Z h)
    {x : ℝ} (hx : ¬ ∃ n, x ∈ level S Z n) : stack hw hh x = x :=
  paste_off hw (level_supp S hh) hx

theorem stack_supported (hw : Wanders S Z) (hh : Supported Z h)
    (hz : Z ⊆ I) (hs : Supported I S) : Supported I (stack hw hh) := by
  intro x hx
  apply stack_off
  rintro ⟨n,y,hy,rfl⟩
  apply hx
  clear hx
  induction n with
  | zero => rw [pow_zero]; exact hz hy
  | succ n ih => rw [pow_next]; exact hs.maps ih

theorem stack_equation (hw : Wanders S Z) (hh : Supported Z h) :
    stack hw hh * S = h * S * stack hw hh := by
  apply DFunLike.ext
  intro x
  change stack hw hh (S x) = h (S (stack hw hh x))
  by_cases hx : ∃ n, x ∈ level S Z n
  · obtain ⟨n,y,hy,rfl⟩ := hx
    rw [stack_on hw hh n hy, ← pow_next, ← pow_next, stack_on hw hh (n+1) hy]
    apply Eq.symm
    apply hh
    intro e
    have hzero : level S Z 0 = Z := by simp [level]
    exact Set.disjoint_left.mp (hw (Nat.succ_ne_zero n))
      ⟨h y, hh.maps hy, rfl⟩ (by rw [hzero]; exact e)
  rw [stack_off hw hh hx]
  by_cases hz : S x ∈ Z
  · simpa using stack_on hw hh 0 hz
  rw [hh _ hz]
  apply stack_off
  rintro ⟨n,y,hy,eq⟩
  cases n with
  | zero => exact hz (by simpa using (eq ▸ hy : S x ∈ Z))
  | succ n =>
    rw [pow_next] at eq
    exact hx ⟨n,y,hy,S.injective eq⟩

theorem stack_comm (hw : Wanders S Z) (hh : Supported Z h) :
    stack hw hh * S * (stack hw hh)⁻¹ * S⁻¹ = h := by
  rw [stack_equation hw hh]; group

/-! ## Controller words -/

/-- The rightmost chart sends the target support into the first output strip. -/
def read {G : Type*} [Group G] (W R S C : G) : G :=
  C⁻¹ * (W * S * W⁻¹ * (R * S * R⁻¹)⁻¹) * C

theorem map_read {G E : Type*} [Group G] [Group E] (F : G →* E) (W R S C : G) :
    F (read W R S C) = read (F W) (F R) (F S) (F C) := by simp [read]

theorem conjugate_agree {V : Line} (hS : Supported I S) (he : EqOn W V I) :
    W * S * W⁻¹ = V * S * V⁻¹ := by
  have aux : ∀ x, W (S x) = V (S (V.symm (W x))) := by
    intro x
    by_cases hx : x ∈ I
    · rw [he (hS.maps hx), he hx, V.symm_apply_apply]
    have hn : V.symm (W x) ∉ I := by
      intro h
      have e : W (V.symm (W x)) = W x := (he h).trans (V.apply_symm_apply _)
      exact hx (W.injective e ▸ h)
    rw [hS x hx, hS _ hn, V.apply_symm_apply]
  apply DFunLike.ext
  intro x
  change W (S (W.symm x)) = V (S (V.symm x))
  rw [aux, W.apply_symm_apply]

theorem read_agree {V : Line} (hS : Supported I S) (he : EqOn W V I) :
    read W R S C = read V R S C := by
  unfold read
  rw [conjugate_agree hS he]

theorem read_stack (hh : Supported L h) (hc : MapsTo C L Z) (hS : Supported I S)
    (hw : Wanders (R * S * R⁻¹) Z)
    (he : EqOn W (stack hw (supported_conj hh hc) * R : Line) I) :
    read W R S C = h := by
  rw [read_agree hS he]
  let P := stack hw (supported_conj hh hc)
  have e : P * (R * S * R⁻¹) * P⁻¹ * (R * S * R⁻¹)⁻¹ = C * h * C⁻¹ :=
    stack_comm hw _
  calc read (P * R) R S C
    _ = C⁻¹ * (P * (R * S * R⁻¹) * P⁻¹ * (R * S * R⁻¹)⁻¹) * C := by unfold read; group
    _ = h := by rw [e]; group

theorem read_exact {G : Type*} [Group G] (F : G →* Line) (w r s c : G)
    (hh : Supported L h) (hc : MapsTo (F c) L Z) (hS : Supported I (F s))
    (hw : Wanders (F r * F s * (F r)⁻¹) Z)
    (he : EqOn (F w) (stack hw (supported_conj hh hc) * F r : Line) I) :
    F (read w r s c) = h := by
  rw [map_read]
  exact read_stack hh hc hS hw he

/-- Partial transports need two slots but only equivariance. -/
theorem read_partial {J : Set ℝ} {F φ : Line}
    (first : ∀ x ∈ J, W (φ.symm (C x)) = C x)
    (second : ∀ x ∈ J, W (S (φ.symm (C x))) = F (h x)) :
    EqOn (F⁻¹ * W * S * W⁻¹ * C) h J := by
  intro x hx
  have e : W.symm (C x) = φ.symm (C x) := by
    apply W.injective
    rw [W.apply_symm_apply, first x hx]
  change F.symm (W (S (W.symm (C x)))) = h x
  rw [e, second x hx, F.symm_apply_apply]

section Lifts
variable {G : Type*} [Group G] {a b c : G →* Line} {π σ : ℝ → ℝ}

/-- Recorded arrows need only form a group in their own right. -/
structure Lift (π : ℝ → ℝ) (a b : G →* Line) : Prop where
  mono : Monotone π
  onto : Function.Surjective π
  semi : ∀ u x, π (b u x) = a u (π x)
  germ : ∀ u U, IsOpen U → (∀ x ∈ U, a u x = x) → ∀ x, π x ∈ U → b u x = x

theorem Lift.comp (h₁ : Lift π a b) (h₂ : Lift σ b c) (hp : Continuous π) :
    Lift (π ∘ σ) a c where
  mono := h₁.mono.comp h₂.mono
  onto := h₁.onto.comp h₂.onto
  semi u x := by simp only [Function.comp_apply, h₂.semi, h₁.semi]
  germ u U ho h := h₂.germ u _ (ho.preimage hp) (h₁.germ u U ho h)

theorem Lift.agree (hl : Lift π a b) {u v : G} {D : Set ℝ}
    (ho : IsOpen D) (he : EqOn (a u) (a v) D) :
    EqOn (b u) (b v) (π ⁻¹' D) := by
  intro x hx
  have e : ∀ y ∈ D, a (v⁻¹ * u) y = y := by
    intro y hy
    rw [map_mul, map_inv]
    change (a v).symm (a u y) = y
    rw [he hy, OrderIso.symm_apply_apply]
  have k := hl.germ _ _ ho e x hx
  rw [map_mul, map_inv] at k
  change (b v).symm (b u x) = x at k
  rw [← k, OrderIso.apply_symm_apply, k]

theorem Lift.eq (hl : Lift π a b) {u v : G} (h : a u = a v) : b u = b v := by
  apply DFunLike.ext
  intro x
  exact hl.agree (u := u) (v := v) isOpen_univ (by rw [h]; exact fun _ _ => rfl)
    (show x ∈ π ⁻¹' univ from trivial)

theorem Lift.support (hl : Lift π a b) {s : G} (hI : IsClosed I)
    (hs : Supported I (a s)) : Supported (π ⁻¹' I) (b s) :=
  fun x hx => hl.germ s Iᶜ hI.isOpen_compl (fun y hy => hs y hy) x hx

/-- The current access word may change arbitrarily away from the lifted
input slots. No assertion about lifting an infinite pasting is used. -/
theorem Lift.read (hl : Lift π a b) {w r s d y : G}
    (h : a (read w r s d) = a y) (hI : IsClosed I) (hs : Supported I (a s))
    (he : EqOn W (b w) (π ⁻¹' I)) :
    Transport.read W (b r) (b s) (b d) = b y := by
  rw [read_agree (hl.support hI hs) he, ← map_read]
  exact hl.eq h

end Lifts

#print axioms stack_comm
#print axioms read_exact
#print axioms Lift.read

/-! ## Several requests with one adjustable word -/

/-- R is a common chart from the whole access input to the whole output.
Choosing the input shifts by conjugation avoids interpolating unrelated
prescriptions over the gaps between the slots. -/
def fetch {G : Type*} [Group G] (W R S C : G) : G :=
  read W R (R⁻¹ * S * R) C

theorem map_fetch {G E : Type*} [Group G] [Group E] (F : G →* E) (w r s c : G) :
    F (fetch w r s c) = fetch (F w) (F r) (F s) (F c) := by
  simp only [fetch, map_read, map_mul, map_inv]

theorem fetch_eq (W R S C : Line) :
    fetch W R S C = C⁻¹ * ((W * R⁻¹) * S * (W * R⁻¹)⁻¹ * S⁻¹) * C := by
  unfold fetch read
  group

theorem fetch_stack (hh : Supported L h) (hc : MapsTo C L Z)
    (hw : Wanders S Z) (hS : Supported I S)
    (he : ∀ x ∈ I, W (R.symm x) = stack hw (supported_conj hh hc) x) :
    fetch W R S C = h := by
  have e : EqOn (W * R⁻¹ : Line) (stack hw (supported_conj hh hc)) I :=
    fun x hx => he x hx
  rw [fetch_eq, conjugate_agree hS e, stack_comm]
  group

/-- Simultaneous readout of a family of supported requests. Each element
of I may itself be a union of infinitely many separated copies. -/
theorem simultaneous {ι : Type*} {J : Set ℝ} {I Z L : ι → Set ℝ}
    {S C H : ι → Line}
    (hd : Pairwise fun i j => Disjoint (I i) (I j))
    (hi : ∀ i, I i ⊆ J) (hz : ∀ i, Z i ⊆ I i)
    (hs : ∀ i, Supported (I i) (S i)) (hw : ∀ i, Wanders (S i) (Z i))
    (hc : ∀ i, MapsTo (C i) (L i) (Z i)) (hh : ∀ i, Supported (L i) (H i)) :
    ∃ P : Line, Supported J P ∧ ∀ W R : Line,
      (∀ x ∈ J, W (R.symm x) = P x) → ∀ i, fetch W R (S i) (C i) = H i := by
  let P := fun i => stack (hw i) (supported_conj (hh i) (hc i))
  have hP : ∀ i, Supported (I i) (P i) :=
    fun i => stack_supported _ _ (hz i) (hs i)
  refine ⟨paste hd hP, ?_, ?_⟩
  · intro x hx
    exact paste_off hd hP (fun ⟨i,hx'⟩ => hx (hi i hx'))
  intro W R h i
  apply fetch_stack (hh i) (hc i) (hw i) (hs i)
  intro x hx
  exact (h _ (hi i hx)).trans (paste_on hd hP i hx)

/-- The access hypothesis can be formulated on the input boxes, in which
case all unprescribed values of W disappear from the output. -/
theorem simultaneous_on {ι : Type*} {J D : Set ℝ} {I Z L : ι → Set ℝ}
    {S C H : ι → Line}
    (hR : MapsTo R.symm J D)
    (hd : Pairwise fun i j => Disjoint (I i) (I j))
    (hi : ∀ i, I i ⊆ J) (hz : ∀ i, Z i ⊆ I i)
    (hs : ∀ i, Supported (I i) (S i)) (hw : ∀ i, Wanders (S i) (Z i))
    (hc : ∀ i, MapsTo (C i) (L i) (Z i)) (hh : ∀ i, Supported (L i) (H i)) :
    ∃ P : Line, Supported J P ∧ ∀ W : Line,
      EqOn W (P * R : Line) D → ∀ i, fetch W R (S i) (C i) = H i := by
  obtain ⟨P,hP,ht⟩ := simultaneous hd hi hz hs hw hc hh
  refine ⟨P,hP,fun W he => ht W R ?_⟩
  intro x hx
  rw [he (hR hx)]
  change P (R (R.symm x)) = P x
  rw [R.apply_symm_apply]

theorem Lift.fetch {G : Type*} [Group G] {a b : G →* Line} {π : ℝ → ℝ}
    (hl : Lift π a b) {w r s d y : G}
    (h : a (fetch w r s d) = a y) (hI : IsClosed I) (hs : Supported I (a s))
    (he : ∀ x, π x ∈ I → W ((b r).symm x) = b w ((b r).symm x)) :
    Transport.fetch W (b r) (b s) (b d) = b y := by
  have e : EqOn (W * (b r)⁻¹ : Line) (b w * (b r)⁻¹ : Line) (π ⁻¹' I) :=
    fun x hx => he x hx
  have hh := hl.eq h
  rw [map_fetch, fetch_eq] at hh
  rw [fetch_eq, conjugate_agree (hl.support hI hs) e, hh]

#print axioms simultaneous_on
#print axioms Lift.fetch


/-! ## Dyadic slots in selected real windows -/
open K2179.Charts (dyad)
open K2179.DyadicPL (Chart Global small_dyadic supported_chart)

structure Box where
  lo : ℝ
  hi : ℝ
  left : lo ∈ dyad
  right : hi ∈ dyad
  proper : lo < hi

namespace Box
def closed (A : Box) := Icc A.lo A.hi
def inner (A : Box) := Ioo A.lo A.hi
def In (A : Box) (l r : ℝ) := l < A.lo ∧ A.hi < r

variable {A B : Box} {l r : ℝ}

theorem In.sub (h : A.In l r) : A.closed ⊆ Ioo l r :=
  fun _ hx => ⟨h.1.trans_le hx.1,hx.2.trans_lt h.2⟩

theorem In.sub' (h : A.In l r) : A.inner ⊆ Ioo l r :=
  fun _ hx => ⟨h.1.trans hx.1,hx.2.trans h.2⟩

theorem In.trans (h : A.In B.lo B.hi) (k : B.In l r) : A.In l r :=
  ⟨k.1.trans h.1,h.2.trans k.2⟩

theorem split (A : Box) :
    ∃ U V : Box, U.In A.lo A.hi ∧ V.In A.lo A.hi ∧ U.hi < V.lo := by
  obtain ⟨δ,hd,hp,he⟩ := small_dyadic (show 0 < (A.hi - A.lo)/6 by linarith [A.proper])
  exact ⟨⟨A.lo+δ,A.lo+δ+δ,dyad.add_mem A.left hd,dyad.add_mem (dyad.add_mem A.left hd) hd,
    by linarith⟩, ⟨A.hi-δ-δ,A.hi-δ,dyad.sub_mem (dyad.sub_mem A.right hd) hd,
    dyad.sub_mem A.right hd, by linarith⟩, ⟨by dsimp; linarith,by dsimp; linarith⟩,
    ⟨by dsimp; linarith,by dsimp; linarith⟩,by dsimp; linarith⟩

theorem slots (A : Box) (n : ℕ) :
    ∃ T : Fin n → Box, (∀ i, (T i).In A.lo A.hi) ∧
      Pairwise (fun i j => Disjoint (T i).closed (T j).closed) := by
  induction n generalizing A with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨U,V,hU,hV,h⟩ := split A
    obtain ⟨T,hT,hd⟩ := ih V
    have dis (i : Fin n) : Disjoint U.closed (T i).closed :=
      Set.disjoint_left.mpr fun _ hx hy =>
        (not_lt_of_ge hx.2) ((h.trans (hT i).1).trans_le hy.1)
    refine ⟨Fin.cons U T, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hU
      | succ i => exact (hT i).trans hV
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact dis _
    · exact (dis _).symm
    · exact hd (fun e => ne (congrArg Fin.succ e))

end Box

variable {T : Set Site} {l r : ℝ}

theorem region_mono (T : Set Site) {D E : Set ℝ} (h : D ⊆ E) : region T D ⊆ region T E := by
  rintro _ ⟨p,hp,t,ht,rfl⟩
  exact ⟨p,hp,t,h ht,rfl⟩

theorem region_disjoint (sep : Separated T (Ioo l r)) {D E : Set ℝ}
    (hd : D ⊆ Ioo l r) (he : E ⊆ Ioo l r) (h : Disjoint D E) :
    Disjoint (region T D) (region T E) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,x,hx,rfl⟩ ⟨q,hq,y,hy,eq⟩
  have pq := sep q hq p hp _ (he hy) _ (hd hx) eq
  subst q
  exact Set.disjoint_left.mp h hx (K2179.Localized.chart_injective p eq ▸ hy)

/-- The fixed margin in model coordinates also controls every accumulation
point of the union in the physical line. -/
theorem closure_inside (T : Set Site) {A : Box} (h : A.In l r) :
    closure (region T A.inner) ⊆ region T (Ioo l r) := by
  intro x hx
  have hδ : 0 < min (A.lo - l) (r - A.hi) := lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  obtain ⟨y,⟨p,hp,t,ht,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hx _ hδ
  rw [Real.dist_eq, abs_lt] at he
  rcases p with ⟨m,s⟩
  have h1 := min_le_left (A.lo-l) (r-A.hi)
  have h2 := min_le_right (A.lo-l) (r-A.hi)
  cases s with
  | false =>
    refine ⟨(m,false),hp,(m:ℝ)-x,?_,by simp [chart]⟩
    simp [chart] at he
    constructor <;> linarith [ht.1,ht.2]
  | true =>
    refine ⟨(m,true),hp,x-(m:ℝ),?_,by simp [chart]⟩
    simp [chart] at he
    constructor <;> linarith [ht.1,ht.2]

theorem placed_pow {D : Set ℝ} {f g : Line} (h : Placed T D f g) (n : ℕ) :
    Placed T D (f^n) (g^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact K2179.Localized.Placed.one _ _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem wanders_placed {D : Set ℝ} {f g : Line} (pl : Placed T D f g)
    (sep : Separated T D) (hz : Z ⊆ D) (hm : ∀ x ∈ Z, ∀ y ∈ Z, x < f y) :
    Wanders g (region T Z) := by
  have less (n m : ℕ) (e : n < m) (x : ℝ) (hx : x ∈ Z) (y : ℝ) (hy : y ∈ Z) :
      (f ^ n) x < (f ^ m) y := by
    have hinc : StrictMono (fun i : ℕ => (f ^ i) y) := by
      apply strictMono_nat_of_lt_succ
      intro i
      rw [pow_succ]
      exact (f ^ i).strictMono (hm y hy y hy)
    have hle : (f ^ (n+1)) y ≤ (f ^ m) y := hinc.monotone e
    apply lt_of_lt_of_le _ hle
    rw [pow_succ]
    exact (f ^ n).strictMono (hm _ hx _ hy)
  intro n m hn
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨p,hp,x,hx,rfl⟩,rfl⟩ ⟨_,⟨q,hq,y,hy,rfl⟩,eq⟩
  rw [(placed_pow pl m).inside q hq y (hz hy), (placed_pow pl n).inside p hp x (hz hx)] at eq
  have pq := sep q hq p hp _ ((placed_pow pl m).supp.maps (hz hy))
    _ ((placed_pow pl n).supp.maps (hz hx)) eq
  subst q
  have he := K2179.Localized.chart_injective p eq
  rcases hn.lt_or_gt with h | h
  · exact (less n m h _ hx _ hy).ne he.symm
  · exact (less m n h _ hy _ hx).ne he

theorem Lift.wanders {G : Type*} [Group G] {π : ℝ → ℝ} {a b : G →* Line}
    (hl : Lift π a b) {s : G} (hw : Wanders (a s) Z) : Wanders (b s) (π ⁻¹' Z) := by
  have level_map (n : ℕ) : MapsTo π (level (b s) (π ⁻¹' Z) n) (level (a s) Z n) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨π x,hx,?_⟩
    simpa only [map_pow] using (hl.semi (s ^ n) x).symm
  intro n m ne
  exact Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (hw ne) (level_map n hx) (level_map m hy)


/-! ## Availability of the fixed dyadic words -/

section Window
variable {G : Type*} [Group G] {a b : G →* Line} {π : ℝ → ℝ}
variable {D E A B : Box}

/-- A selector and the evaluation of static words on the original line. -/
structure Window (a : G →* Line) (T : Set Site) (l r : ℝ) : Prop where
  sep : Separated T (Ioo l r)
  place : ∀ f : Line, Global f → Supported (Ioo l r) f →
    ∃ w : G, Placed T (Ioo l r) f (a w)

theorem Window.of_base {ρ : K2179.Recurrence.Labels} {m n : ℕ}
    {B : K2179.Recurrence.Window m × Bool → Line}
    (hr : K2179.Recurrence.QuasiPeriodic ρ)
    (hB : K2179.LocalRules.GeneratorFamily ρ m K2179.Static.H K2179.Static.basic B)
    (hw : K2179.LocalRules.WindowRule ρ n T) (sep : Separated T (Ioo l r))
    (hb : ∀ i, B i ∈ a.range) : Window a T l r := by
  refine ⟨sep,?_⟩
  intro f hf hs
  have le : Subgroup.closure (Set.range B) ≤ a.range :=
    by rw [Subgroup.closure_le]; rintro _ ⟨i,rfl⟩; exact hb i
  obtain ⟨F,hF,h⟩ := K2179.Localized.mem_realized.mp
    (K2179.LongWindow.on_interval hr hB hw sep hf hs)
  obtain ⟨w,rfl⟩ := le hF
  exact ⟨w,h⟩

/-- Input or output access box, at one oriented occurrence. -/
def atSite (π : ℝ → ℝ) (p : Site) (A : Box) : Set ℝ := π ⁻¹' (chart p '' A.inner)
def band (π : ℝ → ℝ) (T : Set Site) (A : Box) : Set ℝ := π ⁻¹' region T A.inner
def target (π : ℝ → ℝ) (T : Set Site) (A : Box) : Set ℝ := π ⁻¹' region T A.closed

def Carries (π : ℝ → ℝ) (T : Set Site) (D E : Box) (R : Line) : Prop :=
  ∀ p ∈ T, ∀ x, R x ∈ atSite π p E ↔ x ∈ atSite π p D

theorem mem_band {x : ℝ} :
    x ∈ band π T A ↔ ∃ p ∈ T, x ∈ atSite π p A := Iff.rfl

theorem Carries.back (h : Carries π T D E R) :
    MapsTo R.symm (band π T E) (band π T D) := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_band.mp hx
  exact mem_band.mpr ⟨p,hp,(h p hp _).mp (by rw [R.apply_symm_apply]; exact hx)⟩

theorem Window.chart (w : Window a T l r) (hD : D.In l r) (hE : E.In l r) :
    ∃ (v : G) (f : Line), Placed T (Ioo l r) f (a v) ∧ Chart f D.lo D.hi E.lo E.hi := by
  obtain ⟨f,hf,hs,h⟩ := supported_chart D.left D.right E.left E.right D.proper E.proper
    hD.1 hD.2 hE.1 hE.2
  obtain ⟨v,hv⟩ := w.place f hf hs
  exact ⟨v,f,hv,h⟩

theorem Lift.site {v : G} {f : Line} (hl : Lift π a b)
    (hD : D.In l r) (hv : Placed T (Ioo l r) f (a v)) (hf : Chart f D.lo D.hi E.lo E.hi)
    {p : Site} (hp : p ∈ T) : MapsTo (b v) (atSite π p D) (atSite π p E) := by
  rintro x ⟨t,ht,eq⟩
  have ht' : f t ∈ E.inner := by
    change E.lo < f t ∧ f t < E.hi
    rw [← hf.left,← hf.right]
    exact ⟨f.strictMono ht.1,f.strictMono ht.2⟩
  exact ⟨f t,ht', by rw [hl.semi,← eq,hv.inside _ hp _ (hD.sub' ht)]⟩

theorem Lift.carries {v : G} {f : Line} (hl : Lift π a b)
    (hD : D.In l r) (hE : E.In l r) (hv : Placed T (Ioo l r) f (a v))
    (hf : Chart f D.lo D.hi E.lo E.hi) : Carries π T D E (b v) := by
  intro p hp x
  refine ⟨?_, fun hx => hl.site hD hv hf hp hx⟩
  intro hx
  have hi : Placed T (Ioo l r) f.symm (a v⁻¹) := by rw [map_inv]; exact hv.inv
  have hy := hl.site hE hi hf.symm hp hx
  rw [map_inv] at hy
  change (b v).symm (b v x) ∈ _ at hy
  rwa [OrderIso.symm_apply_apply] at hy

theorem Lift.target_map {v : G} {f : Line} (hl : Lift π a b)
    (hD : D.In l r) (hv : Placed T (Ioo l r) f (a v))
    (hf : Chart f D.lo D.hi E.lo E.hi) : MapsTo (b v) (target π T D) (target π T E) := by
  rintro x ⟨p,hp,t,ht,eq⟩
  exact ⟨p,hp,f t,hf.maps ht,by rw [hl.semi,← eq,hv.inside _ hp _ (hD.sub ht)]⟩

/-- A static shift and transfer word. F is a closed support downstairs
with room inside the chosen access slot, including at all limiting fibers. -/
theorem Window.shift (w : Window a T l r) (hA : A.In l r) (hB : B.In l r) :
    ∃ (s c : G) (Z : Box) (F : Set ℝ), Z.In A.lo A.hi ∧ IsClosed F ∧
      F ⊆ region T A.inner ∧ Supported F (a s) ∧
      ∀ {b : G →* Line} {π : ℝ → ℝ}, Lift π a b →
        Wanders (b s) (target π T Z) ∧ MapsTo (b c) (target π T B) (target π T Z) := by
  obtain ⟨U,_,hu,_,_⟩ := A.split
  obtain ⟨Z,V,hz,hv,hgap⟩ := U.split
  have hu' := hu.trans hA
  have hz' := hz.trans hu'
  obtain ⟨f,hf,hs,h⟩ := supported_chart Z.left Z.right V.left V.right Z.proper V.proper
    hz.1 hz.2 hv.1 hv.2
  obtain ⟨s,pl⟩ := w.place f hf (supported_mono hs hu'.sub')
  obtain ⟨c,g,pg,hg⟩ := w.chart hB hz'
  have hmove : Wanders (a s) (region T Z.closed) := by
    apply wanders_placed pl w.sep hz'.sub
    intro x hx y hy
    have hlow : V.lo ≤ f y := (h.maps hy).1
    exact (hx.2.trans_lt hgap).trans_le hlow
  refine ⟨s,c,Z,closure (region T U.inner),hz.trans hu,isClosed_closure,
    closure_inside T hu, supported_mono (pl.shrink hu'.sub' hs).outside subset_closure,?_⟩
  intro b π hl
  exact ⟨hl.wanders hmove,hl.target_map hB pg hg⟩

end Window

#print axioms Window.of_base
#print axioms Window.shift


/-! ## A simultaneous prescription maps each particular input onto its output -/

variable {π : ℝ → ℝ}
theorem preserve_sides (hπ : Monotone π) (honto : Function.Surjective π)
    {P : Line} {z : ℝ} (h : ∀ y, π y = z → P y = y) (x : ℝ) :
    (π x < z → π (P x) < z) ∧ (z < π x → z < π (P x)) := by
  obtain ⟨y,hy⟩ := honto z
  have he : π (P y) = z := by rw [h y hy,hy]
  have same (k : π (P x) = z) : π x = z := by
    have u : P x = x := P.injective (h (P x) k)
    rwa [u] at k
  constructor
  · intro hx
    have less := hπ.reflect_lt (hx.trans_eq hy.symm)
    exact lt_of_le_of_ne ((hπ (P.monotone less.le)).trans he.le) (fun k => hx.ne (same k))
  · intro hx
    have less := hπ.reflect_lt (hy.trans_lt hx)
    exact lt_of_le_of_ne (he.symm.le.trans (hπ (P.monotone less.le)))
      (fun k => hx.ne (same k.symm).symm)

theorem preserve_site (hπ : Monotone π) (honto : Function.Surjective π)
    {P : Line} {A : Box} (sep : Separated T (Ioo l r)) (ha : A.In l r)
    (hP : Supported (band π T A) P) {p : Site} (hp : p ∈ T) :
    MapsTo P (atSite π p A) (atSite π p A) := by
  have guard (z : ℝ) (hz : z ∈ A.closed) (hn : z ∉ A.inner) :
      ∀ y, π y = chart p z → P y = y := by
    intro y hy
    apply hP
    rintro ⟨q,hq,t,ht,e⟩
    have eq := e.trans hy
    have pq := sep q hq p hp _ (ha.sub' ht) _ (ha.sub hz) eq
    subst q
    exact hn (K2179.Localized.chart_injective p eq ▸ ht)
  have h₁ := guard A.lo ⟨le_rfl,A.proper.le⟩ (fun h => lt_irrefl _ h.1)
  have h₂ := guard A.hi ⟨A.proper.le,le_rfl⟩ (fun h => lt_irrefl _ h.2)
  rintro x ⟨t,ht,hx⟩
  have lo := preserve_sides hπ honto h₁ x
  have hi := preserve_sides hπ honto h₂ x
  rcases p with ⟨m,s⟩
  cases s with
  | false =>
    simp only [chart,Bool.false_eq_true,ite_false] at hx lo hi
    have u := lo.1 (by linarith [ht.1])
    have v := hi.2 (by linarith [ht.2])
    exact ⟨(m:ℝ)-π (P x),⟨by linarith,by linarith⟩,by simp [chart]⟩
  | true =>
    simp only [chart,ite_true] at hx lo hi
    have u := lo.2 (by linarith [ht.1])
    have v := hi.1 (by linarith [ht.2])
    exact ⟨π (P x)-(m:ℝ),⟨by linarith,by linarith⟩,by simp [chart]⟩

theorem Carries.post {P : Line} {D E : Box} (h : Carries π T D E R)
    (hπ : Monotone π) (honto : Function.Surjective π)
    (sep : Separated T (Ioo l r)) (he : E.In l r) (hP : Supported (band π T E) P) :
    Carries π T D E (P * R) := by
  intro p hp x
  change P (R x) ∈ _ ↔ _
  rw [← h p hp x]
  refine ⟨fun hx => ?_,fun hx => preserve_site hπ honto sep he hP hp hx⟩
  have hy := preserve_site hπ honto sep he hP.inv hp hx
  change P.symm (P (R x)) ∈ _ at hy
  rwa [P.symm_apply_apply] at hy

section Full

variable {G : Type*} [Group G] {a : G →* Line} {D E B : Box}

/-- A single choice of a transfer and shift for each request, before
the contents are known. A new collapse and new contents are allowed,
with exactly the same static words. -/
theorem Window.prepare (w : Window a T l r) (hD : D.In l r) (hE : E.In l r)
    (hB : B.In l r) (n : ℕ) :
    ∃ (v : G) (s c : Fin n → G),
      ∀ {b : G →* Line} {π : ℝ → ℝ}, Lift π a b →
      ∀ H : Fin n → Line, (∀ i, Supported (target π T B) (H i)) →
        ∃ U : Line, Carries π T D E U ∧ ∀ W : Line, EqOn W U (band π T D) →
          ∀ i, fetch W (b v) (b (s i)) (b (c i)) = H i := by
  obtain ⟨v,f,hv,hf⟩ := w.chart hD hE
  obtain ⟨A,hA,hd⟩ := E.slots n
  choose s c Z F hZ hclosed hsmall hs hu using fun i => w.shift ((hA i).trans hE) hB
  refine ⟨v,s,c,?_⟩
  intro b π hl H hh
  have hR := hl.carries hD hE hv hf
  have ds : Pairwise (fun i j => Disjoint (band π T (A i)) (band π T (A j))) := by
    intro i j ne
    have hsub (k : Fin n) : (A k).inner ⊆ (A k).closed := Ioo_subset_Icc_self
    have h := region_disjoint w.sep ((hA i).trans hE).sub' ((hA j).trans hE).sub'
      ((hd ne).mono (hsub i) (hsub j))
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp h hx hy
  have small (i : Fin n) : band π T (A i) ⊆ band π T E :=
    preimage_mono (region_mono T (hA i).sub')
  have small' (i : Fin n) : target π T (Z i) ⊆ band π T (A i) :=
    preimage_mono (region_mono T (hZ i).sub)
  have supp (i : Fin n) : Supported (band π T (A i)) (b (s i)) :=
    supported_mono (hl.support (hclosed i) (hs i)) (preimage_mono (hsmall i))
  obtain ⟨P,hP,he⟩ := simultaneous_on hR.back ds small small' supp
    (fun i => (hu i hl).1) (fun i => (hu i hl).2) hh
  exact ⟨P * b v,hR.post hl.mono hl.onto w.sep hE hP,he⟩

end Full

#print axioms Window.prepare

end
end K2180.Transport
