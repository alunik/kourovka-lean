import K2180.Transport
import K2180.History

/-! Programs in physical coordinates and compilation into the original marked alphabet. -/
namespace K2180.Transport
open Set
open K2179.Localized (Supported Site chart Placed Separated region)
noncomputable section

variable {Z I L : Set ℝ} {S h W C R : Line}
variable {T : Set Site} {l r : ℝ} {π : ℝ → ℝ}

/-! ## The prescription in the old access coordinates -/

section Access

variable {D E : Box} {U : Line}

def Carries.iso (h : Carries π T D E U) (p : T) :
    atSite π p D ≃o atSite π p E where
  toFun x := ⟨U x, (h p p.property _).mpr x.property⟩
  invFun y := ⟨U.symm y, (h p p.property _).mp (by rw [U.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (U.symm_apply_apply x)
  right_inv y := Subtype.ext (U.apply_symm_apply y)
  map_rel_iff' := by intro x y; exact U.le_iff_le

/-- The parameter interval can be a genuine fiber, with no coarse extent. -/
structure Access (π : ℝ → ℝ) (T : Set Site) (D E : Box) where
  input : ∀ p : T, ℝ ≃o atSite π p D
  output : ∀ p : T, ℝ ≃o atSite π p E

namespace Access

variable (A : Access π T D E)

def Reads (W : Line) (q : T → Line) : Prop :=
  ∀ p x, W (A.input p x) = (A.output p (q p x) : ℝ)

def program (h : Carries π T D E U) : T → Line :=
  fun p => ((A.input p).trans (h.iso p)).trans (A.output p).symm

theorem prescribed (h : Carries π T D E U) : A.Reads U (A.program h) := by
  intro p x
  change U (A.input p x) =
    (A.output p ((A.output p).symm (h.iso p (A.input p x))) : ℝ)
  rw [OrderIso.apply_symm_apply]
  rfl

theorem agree {q : T → Line} (hw : A.Reads W q) (hu : A.Reads U q) :
    EqOn W U (band π T D) := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_band.mp hx
  let j : T := ⟨p,hp⟩
  let y : atSite π j D := ⟨x,hx⟩
  obtain ⟨z,hz⟩ := (A.input j).surjective y
  have h : W (A.input j z) = U (A.input j z) := (hw j z).trans (hu j z).symm
  rw [hz] at h
  exact h

end Access

end Access

/-! ## From marked words to marked words -/

variable {d : ℕ}

theorem lift_history {s t : History.Tuple d} (p : History.Lift s t) :
    Lift p.π (FreeGroup.lift s) (FreeGroup.lift t) where
  mono := p.mono
  onto := p.onto
  semi u x := by
    obtain ⟨w,rfl⟩ : ∃ w, FreeGroup.mk w = u := ⟨u.toWord,by rw [FreeGroup.mk_toWord]⟩
    change p.π (eval t w x) = eval s w (p.π x)
    rw [History.apply_eval,History.apply_eval]
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [Correction.run,List.map_cons,List.prod_cons] at ih ⊢
      change p.π (History.signed t i ((w.map (History.signed t)).prod x)) =
        History.signed s i ((w.map (History.signed s)).prod (p.π x))
      rw [p.toCollapse.signed_map, ih]
  germ u D ho h x hx := by
    obtain ⟨w,rfl⟩ : ∃ w, FreeGroup.mk w = u := ⟨u.toWord,by rw [FreeGroup.mk_toWord]⟩
    have hn (s : History.Tuple d) : eval s [] = 1 := by simp [eval]
    have he : EqOn (fun y => eval s w y) (fun y => eval s [] y) D := by
      rw [hn]; exact fun _ hy => h _ hy
    have he' : eval t w x = eval t [] x := p.germs w [] D ho he (show x ∈ p.π ⁻¹' D from hx)
    rw [hn] at he'
    exact he'

theorem Lift.restrict {G H : Type*} [Group G] [Group H] {a b : G →* Line}
    (h : Lift π a b) (k : H →* G) : Lift π (a.comp k) (b.comp k) :=
  ⟨h.mono,h.onto,fun u => h.semi (k u),fun u => h.germ (k u)⟩



/-! ## Completion of arbitrary partial transports inside a window -/

theorem extend_open {a b c d l r : ℝ} (h : Ioo a b ≃o Ioo c d)
    (hab : a < b) (hcd : c < d) (ha : l < a) (hb : b < r) (hc : l < c) (hd : d < r) :
    ∃ H : Line, Supported (Icc l r) H ∧ ∀ x : Ioo a b, H x = (h x : ℝ) := by
  classical
  obtain ⟨L,hL,eL⟩ := K2179.Barriers.two_points ha hc
  obtain ⟨R,eR,hR⟩ := K2179.Barriers.two_points hb hd
  let f (x : ℝ) : ℝ := if hx : x ∈ Ioo a b then h ⟨x,hx⟩ else if x ≤ a then L x else R x
  have left (x : ℝ) (hx : x ≤ a) : f x = L x := by
    have hn : x ∉ Ioo a b := fun k => (not_lt_of_ge hx) k.1
    dsimp only [f]
    rw [dite_eq_right hn, ite_eq_left hx]
  have right (x : ℝ) (hx : b ≤ x) : f x = R x := by
    have hn : x ∉ Ioo a b := fun k => (not_lt_of_ge hx) k.2
    dsimp only [f]
    rw [dite_eq_right hn, ite_eq_right (hab.trans_le hx).not_ge]
  have mid (x : ℝ) (hx : x ∈ Ioo a b) : f x = h ⟨x,hx⟩ := by
    dsimp only [f]
    rw [dite_eq_left hx]
  have lower (x : ℝ) (hx : a < x) : c < f x := by
    rcases lt_or_ge x b with k|k
    · rw [mid _ ⟨hx,k⟩]
      exact (h _).property.1
    rw [right _ k]
    exact hcd.trans_le (eR.symm.le.trans (R.monotone k))
  have upper (x : ℝ) (hx : x < b) : f x < d := by
    rcases lt_or_ge a x with k|k
    · rw [mid _ ⟨k,hx⟩]
      exact (h _).property.2
    rw [left _ k]
    exact ((L.monotone k).trans eL.le).trans_lt hcd
  have mono : StrictMono f := by
    intro x y hxy
    rcases le_or_gt y a with hy|hy
    · rw [left _ hy,left _ (hxy.le.trans hy)]
      exact L.strictMono hxy
    rcases le_or_gt b x with hx|hx
    · rw [right _ hx,right _ (hx.trans hxy.le)]
      exact R.strictMono hxy
    rcases le_or_gt x a with hxa|hxa
    · rw [left _ hxa]
      exact ((L.monotone hxa).trans eL.le).trans_lt (lower _ hy)
    rcases le_or_gt b y with hyb|hyb
    · rw [right _ hyb]
      exact (upper _ hx).trans_le (eR.symm.le.trans (R.monotone hyb))
    rw [mid x ⟨hxa,hx⟩,mid y ⟨hy,hyb⟩]
    exact h.strictMono (show (⟨x,hxa,hx⟩ : Ioo a b) < ⟨y,hy,hyb⟩ from hxy)
  have onto : Function.Surjective f := by
    intro y
    rcases le_or_gt y c with hle|hlt
    · have he : L.symm y ≤ a := L.symm_apply_le.mpr (hle.trans eL.symm.le)
      exact ⟨_,(left _ he).trans (L.apply_symm_apply _)⟩
    rcases le_or_gt d y with hle'|hlt'
    · have he : b ≤ R.symm y := R.le_symm_apply.mpr (eR.le.trans hle')
      exact ⟨_,(right _ he).trans (R.apply_symm_apply _)⟩
    obtain ⟨z,hz⟩ := h.surjective ⟨y,hlt,hlt'⟩
    exact ⟨z,(mid _ z.property).trans (congrArg Subtype.val hz)⟩
  let F : Line := StrictMono.orderIsoOfSurjective f mono onto
  let t : K2179.Barriers.Tile := ⟨l,r,(ha.trans (hab.trans hb)).le⟩
  obtain ⟨H,hin,hout⟩ := K2179.Barriers.fragment (f := F) (t := t)
      ((left _ ha.le).trans hL) ((right _ hb.le).trans hR)
  refine ⟨H,hout,fun x => (hin _ ?_).trans (mid x x.property)⟩
  exact ⟨(ha.trans x.property.1).le,(x.property.2.trans hb).le⟩

/-- Request in actual coordinates. The physical intervals can collapse to
single points of the original line. -/
structure Partial (J : Set ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  l : ℝ
  r : ℝ
  iso : Ioo a b ≃o Ioo c d
  pos : a < b
  pos' : c < d
  la : l < a
  br : b < r
  lc : l < c
  dr : d < r
  enclosed : Icc l r ⊆ J

theorem Partial.extend {J : Set ℝ} (D : Partial J) :
    ∃ H : Line, Supported J H ∧ ∀ x : Ioo D.a D.b, H x = (D.iso x : ℝ) := by
  obtain ⟨H,hH,h⟩ := extend_open D.iso D.pos D.pos' D.la D.br D.lc D.dr
  exact ⟨H,supported_mono hH D.enclosed,h⟩

def cell (π : ℝ → ℝ) (p : Site) (A : Box) := π ⁻¹' (chart p '' A.closed)

theorem extend_family {B : Box} (sep : Separated T (Ioo l r)) (hb : B.In l r)
    (D : ∀ p : T, Partial (cell π p B)) :
    ∃ H : Line, Supported (target π T B) H ∧
      ∀ p x, H (x : Ioo (D p).a (D p).b) = ((D p).iso x : ℝ) := by
  have dis : Pairwise (fun p q : T => Disjoint (cell π p B) (cell π q B)) := by
    intro p q h
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,e⟩ ⟨v,hv,f⟩
    exact h (Subtype.ext (sep p p.property q q.property _ (hb.sub hu) _ (hb.sub hv)
      (e.trans f.symm)))
  choose h hs he using fun p => (D p).extend
  refine ⟨paste dis hs,?_,?_⟩
  · intro x hx
    apply paste_off
    rintro ⟨p,t,ht,e⟩
    exact hx ⟨p,p.property,t,ht,e⟩
  intro p x
  exact (paste_on dis hs p ((D p).enclosed
    ⟨((D p).la.trans x.property.1).le,(x.property.2.trans (D p).br).le⟩)).trans (he p x)


/-! ## Compilation into a fixed finite alphabet -/

section Marked

variable {ι : Type} {initial : ι → Line} {D E B : Box}

theorem lift_map (s : History.Tuple d) (k : ι → Fin d) :
    (FreeGroup.lift s).comp (FreeGroup.map k) = FreeGroup.lift (s ∘ k) := by
  apply FreeGroup.ext_hom
  intro x
  simp [FreeGroup.map.of]

theorem lift_static {s t : History.Tuple d} (p : History.Lift s t) (k : ι → Fin d) :
    Lift p.π (FreeGroup.lift (s ∘ k)) (FreeGroup.lift (t ∘ k)) := by
  rw [← lift_map, ← lift_map]
  exact (lift_history p).restrict _

def compile (k : ι → Fin d) (w : Word d) (r s c : FreeGroup ι) : Word d :=
  (fetch (FreeGroup.mk w) (FreeGroup.map k r) (FreeGroup.map k s) (FreeGroup.map k c)).toWord

theorem eval_compile (k : ι → Fin d) (w : Word d) (r s c : FreeGroup ι)
    (u : History.Tuple d) :
    eval u (compile k w r s c) = fetch (eval u w) (FreeGroup.lift (u ∘ k) r)
      (FreeGroup.lift (u ∘ k) s) (FreeGroup.lift (u ∘ k) c) := by
  simp only [eval,compile,FreeGroup.mk_toWord,map_fetch,← lift_map,MonoidHom.comp_apply]

/-- The chosen words are uniform over every assignment to the extra letter
and every later marked lift. The controller programs are actual real-line
automorphisms in the old per-site input and output charts. -/
theorem Window.words (w : Window (FreeGroup.lift initial) T l r)
    (hD : D.In l r) (hE : E.In l r) (hB : B.In l r)
    (k : ι → Fin d) (access : Word d) (n : ℕ) :
    ∃ out : Fin n → Word d,
      ∀ {static : ι → Line} {π : ℝ → ℝ}, Lift π (FreeGroup.lift initial) (FreeGroup.lift static) →
      ∀ (A : Access π T D E) (H : Fin n → Line), (∀ i, Supported (target π T B) (H i)) →
      ∃ q : T → Line, ∀ u : History.Tuple d, u ∘ k = static →
        A.Reads (eval u access) q → ∀ i, eval u (out i) = H i := by
  obtain ⟨v,s,c,h⟩ := w.prepare hD hE hB n
  refine ⟨fun i => compile k access v (s i) (c i),?_⟩
  intro static π hl A H hH
  obtain ⟨U,hU,e⟩ := h hl H hH
  refine ⟨A.program hU,?_⟩
  intro u hu ha i
  rw [eval_compile,hu]
  exact e _ (A.agree ha (A.prescribed hU)) i

theorem Window.partial_words (w : Window (FreeGroup.lift initial) T l r)
    (hD : D.In l r) (hE : E.In l r) (hB : B.In l r)
    (k : ι → Fin d) (access : Word d) (n : ℕ) :
    ∃ out : Fin n → Word d,
      ∀ {static : ι → Line} {π : ℝ → ℝ}, Lift π (FreeGroup.lift initial) (FreeGroup.lift static) →
      ∀ (A : Access π T D E) (P : Fin n → ∀ p : T, Partial (cell π p B)),
      ∃ q : T → Line, ∀ u : History.Tuple d, u ∘ k = static →
        A.Reads (eval u access) q → ∀ i, Supported (target π T B) (eval u (out i)) ∧
          ∀ p x, eval u (out i) (x : Ioo (P i p).a (P i p).b) = ((P i p).iso x : ℝ) := by
  obtain ⟨out,he⟩ := w.words hD hE hB k access n
  refine ⟨out,?_⟩
  intro static π hl A P
  choose H hs hh using fun i => extend_family w.sep hB (P i)
  obtain ⟨q,hq⟩ := he hl A H hs
  refine ⟨q,?_⟩
  intro u hu ha i
  rw [hq u hu ha i]
  exact ⟨hs i,hh i⟩

theorem Window.ternary (A : K2179.Stages.Alphabet)
    {n : ℕ} (hw : K2179.LocalRules.WindowRule K2179.Recurrence.ternary n T)
    (sep : Separated T (Ioo l r)) :
    Window (FreeGroup.lift A.B) T l r :=
  Window.of_base K2179.Recurrence.ternary_quasiPeriodic A.generators hw sep
    (fun i => ⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩)

end Marked

#print axioms lift_history
#print axioms Window.words
#print axioms Window.partial_words
#print axioms Window.ternary

/-! ## Repeating a prescription on equal or reflected windows -/

section Transfer

/-- A relation can be the graph of a translation or reflection restricted
to the two working windows. Only the finitely many selected words, on
those windows, need to preserve it. -/
def Compatible (ρ : ℝ → ℝ → Prop) (f : Line) : Prop :=
  ∀ ⦃x y : ℝ⦄, ρ x y → ρ (f x) (f y)

def Matches (ρ : ℝ → ℝ → Prop) (U : Set ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, ρ x y → (x ∈ U ↔ y ∈ U)

variable {ρ : ℝ → ℝ → Prop} {f g : Line}

theorem Compatible.mul (h : Compatible ρ f) (k : Compatible ρ g) :
    Compatible ρ (f * g) := fun _ _ e => h (k e)

theorem Compatible.pow (h : Compatible ρ f) (n : ℕ) : Compatible ρ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ e => e
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Compatible.paste {ι : Type*} {D : ι → Set ℝ} {f : ι → Line}
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hs : ∀ i, Supported (D i) (f i)) (hf : ∀ i, Compatible ρ (f i))
    (hm : ∀ i, Matches ρ (D i)) : Compatible ρ (Transport.paste hd hs) := by
  intro x y e
  by_cases h : ∃ i, x ∈ D i
  · obtain ⟨i,hi⟩ := h
    rw [paste_on hd hs i hi,paste_on hd hs i ((hm i e).mp hi)]
    exact hf i e
  have h' : ¬∃ i, y ∈ D i := fun ⟨i,hi⟩ => h ⟨i,(hm i e).mpr hi⟩
  rw [paste_off hd hs h,paste_off hd hs h']
  exact e

theorem Compatible.stack (hw : Wanders S Z) (hh : Supported Z h)
    (hs : Compatible ρ S) (ht : Compatible ρ S⁻¹)
    (hh' : Compatible ρ h) (hz : Matches ρ Z) :
    Compatible ρ (Transport.stack hw hh) := by
  refine Compatible.paste (ρ := ρ) hw (level_supp S hh) ?_ ?_
  · intro n
    have hi : Compatible ρ (S ^ n)⁻¹ := by rw [← inv_pow]; exact ht.pow n
    exact ((hs.pow n).mul hh').mul hi
  intro n x y e
  have hi : Compatible ρ (S ^ n)⁻¹ := by rw [← inv_pow]; exact ht.pow n
  have eq (z : ℝ) : z ∈ level S Z n ↔ (S ^ n).symm z ∈ Z := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      rwa [OrderIso.symm_apply_apply]
    exact fun k => ⟨_,k,OrderIso.apply_symm_apply _ _⟩
  rw [eq x,eq y]
  exact hz (hi e)

/-- Local transfer of the program back to the parameter. The coordinate
change σ may be a reflection. -/
theorem Access.transfer {D E : Box} (A : Access π T D E) {p q : T} {U : Line}
    (h : Carries π T D E U) (hU : Compatible ρ U) (σ : ℝ → ℝ)
    (hin : ∀ x, ρ (A.input p x) (A.input q (σ x)))
    (hout : ∀ x y, ρ (A.output p x) (A.output q y) → σ x = y) (x : ℝ) :
    σ (A.program h p x) = A.program h q (σ x) := by
  have he := hU (hin x)
  rw [A.prescribed h p x,A.prescribed h q (σ x)] at he
  exact hout _ _ he

end Transfer
section LocalControllers

/-- Finitary assumptions for matching two entire controller programs.
They concern only the selected footprints and finitely many shifts and
transfers. The infinitely many translated levels need no separate tests. -/
structure LocalData {ι : Type*} (ρ : ℝ → ℝ → Prop)
    (I Z : ι → Set ℝ) (R : Line) (S C H : ι → Line) : Prop where
  slots : ∀ i, Matches ρ (I i)
  strip : ∀ i, Matches ρ (Z i)
  transfer : Compatible ρ R
  shift : ∀ i, Compatible ρ (S i)
  back : ∀ i, Compatible ρ (S i)⁻¹
  chart : ∀ i, Compatible ρ (C i)
  inverse : ∀ i, Compatible ρ (C i)⁻¹
  target : ∀ i, Compatible ρ (H i)

theorem local_simultaneous {ι : Type*} {J D : Set ℝ} {I Z L : ι → Set ℝ}
    {S C H : ι → Line}
    (hR : MapsTo R.symm J D)
    (hd : Pairwise fun i j => Disjoint (I i) (I j))
    (hi : ∀ i, I i ⊆ J) (hz : ∀ i, Z i ⊆ I i)
    (hs : ∀ i, Supported (I i) (S i)) (hw : ∀ i, Wanders (S i) (Z i))
    (hc : ∀ i, MapsTo (C i) (L i) (Z i)) (hh : ∀ i, Supported (L i) (H i)) :
    ∃ P : Line, Supported J P ∧
      (∀ W : Line, EqOn W (P * R : Line) D → ∀ i, fetch W R (S i) (C i) = H i) ∧
      ∀ ρ, LocalData ρ I Z R S C H → Compatible ρ (P * R) := by
  let V := fun i => stack (hw i) (supported_conj (hh i) (hc i))
  have hV : ∀ i, Supported (I i) (V i) :=
    fun i => stack_supported _ _ (hz i) (hs i)
  refine ⟨paste hd hV,?_,?_,?_⟩
  · intro x hx
    exact paste_off hd hV (fun ⟨i,hx'⟩ => hx (hi i hx'))
  · intro W he i
    apply fetch_stack (hh i) (hc i) (hw i) (hs i)
    intro x hx
    rw [he (hR (hi i hx))]
    change paste hd hV (R (R.symm x)) = _
    rw [R.apply_symm_apply]
    exact paste_on hd hV i hx
  intro ρ t
  apply Compatible.mul _ t.transfer
  apply Compatible.paste hd hV _ t.slots
  intro i
  exact Compatible.stack (hw i) (supported_conj (hh i) (hc i)) (t.shift i) (t.back i)
    (((t.chart i).mul (t.target i)).mul (t.inverse i)) (t.strip i)

end LocalControllers


/-! ## Products of the completed outputs of different types -/
section Layers
variable {ι : Type} {u : History.Tuple d} {F : ι → Line} {D : ι → Set ℝ} {w : ι → Word d}

def combine (w : ι → Word d) (L : List ι) : Word d := L.flatMap w

theorem combine_outside (hw : ∀ i, eval u (w i) = F i)
    (hs : ∀ i, Supported (D i) (F i)) (L : List ι) (x : ℝ) (hx : ∀ i ∈ L, x ∉ D i) :
    eval u (combine w L) x = x := by
  induction L with
  | nil => simp [combine,eval]
  | cons i L ih =>
    have h : combine w (i::L) = w i ++ combine w L := by simp [combine]
    rw [h,History.append,hw]
    change F i (eval u (combine w L) x) = x
    rw [ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)),hs _ x (hx i (by simp))]

theorem combine_inside (hw : ∀ i, eval u (w i) = F i)
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hs : ∀ i, Supported (D i) (F i))
    {L : List ι} (hn : L.Nodup) {i : ι} (hi : i ∈ L) {x : ℝ} (hx : x ∈ D i) :
    eval u (combine w L) x = F i x := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    have h : combine w (j::L) = w j ++ combine w L := by simp [combine]
    rw [h,History.append,hw]
    change F j (eval u (combine w L) x) = F i x
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with e|e
    · subst j
      apply congrArg (F i)
      apply combine_outside hw hs
      intro k hk
      have ne : i ≠ k := fun eq => hne (eq.symm ▸ hk)
      exact Set.disjoint_left.mp (hd ne) hx
    rw [ih hn e]
    have ne : i ≠ j := fun eq => hne (eq ▸ e)
    exact hs j _ (Set.disjoint_left.mp (hd ne) ((hs i).maps hx))

/-- The type words may overlap during execution. Only their final
supports are required to be disjoint. -/
theorem combine_eq (hw : ∀ i, eval u (w i) = F i)
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hs : ∀ i, Supported (D i) (F i))
    (L : List ι) (hn : L.Nodup) (all : ∀ i, i ∈ L) :
    eval u (combine w L) = paste hd hs := by
  apply DFunLike.ext
  intro x
  by_cases hx : ∃ i, x ∈ D i
  · obtain ⟨i,hi⟩ := hx
    exact (combine_inside hw hd hs hn (all i) hi).trans (paste_on hd hs i hi).symm
  rw [paste_off hd hs hx]
  exact combine_outside hw hs L x (fun i _ hi => hx ⟨i,hi⟩)

end Layers

/-! ## The compiled word after a lift followed by a change -/

theorem lifted_change {ι : Type} {u v t : History.Tuple d} (p : History.Lift u v)
    (k : ι → Fin d) (w : Word d) (r s c : FreeGroup ι) {F D : Set ℝ}
    (hF : IsClosed F) (hs : Supported F (FreeGroup.lift (u ∘ k) s))
    (hR : MapsTo (FreeGroup.lift (u ∘ k) r).symm F D)
    (hstatic : t ∘ k = v ∘ k) (he : EqOn (fun x => eval t w x) (fun x => eval v w x) (p.π ⁻¹' D)) :
    eval t (compile k w r s c) = eval v (compile k w r s c) := by
  let q := lift_static p k
  have h : EqOn (eval t w * (FreeGroup.lift (v ∘ k) r)⁻¹ : Line)
      (eval v w * (FreeGroup.lift (v ∘ k) r)⁻¹ : Line) (p.π ⁻¹' F) := by
    intro x hx
    apply he
    change p.π ((FreeGroup.lift (v ∘ k) r)⁻¹ x) ∈ D
    have sem := q.semi r⁻¹ x
    rw [map_inv,map_inv] at sem
    rw [sem]
    exact hR hx
  rw [eval_compile,eval_compile,hstatic,fetch_eq,fetch_eq,conjugate_agree (q.support hF hs) h]

#print axioms combine_eq
#print axioms lifted_change

section Natural

variable {G : Type*} [Group G] {a : G →* Line} {D E B : Box}

/-- A stronger preparation which retains the slot coordinates for
comparing programs on repeated windows. -/
theorem Window.prepare_local (w : Window a T l r) (hD : D.In l r) (hE : E.In l r)
    (hB : B.In l r) (n : ℕ) :
    ∃ (v : G) (s c : Fin n → G) (I Z : Fin n → Box),
      ∀ {b : G →* Line} {π : ℝ → ℝ}, Lift π a b →
      ∀ H : Fin n → Line, (∀ i, Supported (target π T B) (H i)) →
        ∃ U : Line, Carries π T D E U ∧ (∀ W : Line, EqOn W U (band π T D) →
          ∀ i, fetch W (b v) (b (s i)) (b (c i)) = H i) ∧
          (∀ i, ∃ F : Set ℝ, IsClosed F ∧ Supported F (b (s i)) ∧
            MapsTo (b v).symm F (band π T D)) ∧
          ∀ ρ, LocalData ρ (fun i => band π T (I i)) (fun i => target π T (Z i))
            (b v) (fun i => b (s i)) (fun i => b (c i)) H → Compatible ρ U := by
  obtain ⟨v,f,hv,hf⟩ := w.chart hD hE
  obtain ⟨A,hA,hd⟩ := E.slots n
  choose s c Z F hZ hclosed hsmall hs hu using fun i => w.shift ((hA i).trans hE) hB
  refine ⟨v,s,c,A,Z,?_⟩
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
  obtain ⟨P,hP,he,hlocal⟩ := local_simultaneous hR.back ds small small' supp
    (fun i => (hu i hl).1) (fun i => (hu i hl).2) hh
  refine ⟨P * b v,hR.post hl.mono hl.onto w.sep hE hP,he,?_,hlocal⟩
  intro i
  refine ⟨π ⁻¹' F i,(hclosed i).preimage (hl.mono.continuous_of_surjective hl.onto),
    hl.support (hclosed i) (hs i),?_⟩
  exact fun x hx => hR.back (small i (show x ∈ band π T (A i) from hsmall i hx))


theorem Window.local_words {ι : Type} {initial : ι → Line}
    (w : Window (FreeGroup.lift initial) T l r)
    (hD : D.In l r) (hE : E.In l r) (hB : B.In l r)
    (k : ι → Fin d) (access : Word d) (n : ℕ) :
    ∃ (v : FreeGroup ι) (s c : Fin n → FreeGroup ι) (I Z : Fin n → Box),
      ∀ {static : ι → Line} {π : ℝ → ℝ}, Lift π (FreeGroup.lift initial) (FreeGroup.lift static) →
      ∀ (A : Access π T D E) (H : Fin n → Line), (∀ i, Supported (target π T B) (H i)) →
      ∃ q : T → Line, (∀ u : History.Tuple d, u ∘ k = static →
        A.Reads (eval u access) q →
          ∀ i, eval u (compile k access v (s i) (c i)) = H i) ∧
      (∀ {u u' t : History.Tuple d}, u ∘ k = static → ∀ p : History.Lift u u',
        t ∘ k = u' ∘ k → EqOn (fun x => eval t access x) (fun x => eval u' access x) (p.π ⁻¹' band π T D) →
        ∀ i, eval t (compile k access v (s i) (c i)) =
          eval u' (compile k access v (s i) (c i))) ∧
      ∀ ρ, LocalData ρ (fun i => band π T (I i)) (fun i => target π T (Z i))
          (FreeGroup.lift static v) (fun i => FreeGroup.lift static (s i))
          (fun i => FreeGroup.lift static (c i)) H →
        ∀ (j j' : T) (σ : ℝ → ℝ), (∀ x, ρ (A.input j x) (A.input j' (σ x))) →
          (∀ x y, ρ (A.output j x) (A.output j' y) → σ x = y) →
          ∀ x, σ (q j x) = q j' (σ x) := by
  obtain ⟨v,s,c,I,Z,h⟩ := w.prepare_local hD hE hB n
  refine ⟨v,s,c,I,Z,?_⟩
  intro static π hl A H hH
  obtain ⟨U,hU,e,fixed,transfer⟩ := h hl H hH
  refine ⟨A.program hU,?_,?_,?_⟩
  · intro u hu ha i
    rw [eval_compile,hu]
    exact e _ (A.agree ha (A.prescribed hU)) i
  · intro u u' t hu p ht ha i
    obtain ⟨F,hF,hs,hR⟩ := fixed i
    rw [← hu] at hs hR
    exact lifted_change p k access v (s i) (c i) hF hs hR ht ha
  intro ρ hρ j j' σ hi ho
  exact A.transfer hU (transfer ρ hρ) σ hi ho

end Natural

#print axioms Window.local_words

/-! ## The static lift invariant under the two allowed operations -/
section Invariant
variable {ι : Type} {initial : ι → Line} {k : ι → Fin d} {u v : History.Tuple d}

def Static (initial : ι → Line) (k : ι → Fin d) (u : History.Tuple d) (π : ℝ → ℝ) : Prop :=
  Lift π (FreeGroup.lift initial) (FreeGroup.lift (u ∘ k))

theorem Static.start (hs : u ∘ k = initial) : Static initial k u id := by
  unfold Static
  rw [hs]
  exact ⟨monotone_id,Function.surjective_id,fun _ _ => rfl,fun _ _ _ h x hx => h x hx⟩

theorem Static.patch (h : Static initial k u π) (hs : v ∘ k = u ∘ k) :
    Static initial k v π := by
  unfold Static
  rw [hs]
  exact h

theorem Static.lift (h : Static initial k u π) (p : History.Lift u v) :
    Static initial k v (π ∘ p.π) := by
  unfold Static at h
  exact h.comp (lift_static p k) (h.mono.continuous_of_surjective h.onto)

end Invariant

#print axioms Static.lift

/-! The hypotheses on access words are open equalities. -/
theorem open_site (hπ : Continuous π) (p : Site) (A : Box) :
    IsOpen (atSite π p A) := by
  let undo (x : ℝ) := if p.2 then x - (p.1 : ℝ) else (p.1 : ℝ) - x
  have inv (x : ℝ) : undo (chart p x) = x := by
    rcases p with ⟨m,b⟩
    cases b <;> simp [undo,chart]
  have back (x : ℝ) : chart p (undo x) = x := by
    rcases p with ⟨m,b⟩
    cases b <;> simp [undo,chart]
  have cont : Continuous undo := by
    rcases p with ⟨m,b⟩
    cases b <;> simp only [undo,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have e : atSite π p A = (undo ∘ π) ⁻¹' A.inner := by
    ext x
    constructor
    · rintro ⟨t,ht,h⟩
      change undo (π x) ∈ A.inner
      rwa [← h,inv]
    exact fun hx => ⟨_,hx,back _⟩
  rw [e]
  exact isOpen_Ioo.preimage (cont.comp hπ)

theorem open_band (hπ : Continuous π) (T : Set Site) (A : Box) :
    IsOpen (band π T A) := by
  have e : band π T A = ⋃ p : T, atSite π p A := by
    ext x
    rw [mem_band,mem_iUnion]
    exact ⟨fun ⟨p,hp,hx⟩ => ⟨⟨p,hp⟩,hx⟩,fun ⟨p,hx⟩ => ⟨p,p.property,hx⟩⟩
  rw [e]
  exact isOpen_iUnion fun p => open_site hπ _ _

end
end K2180.Transport
