import K516.Tower
import K516.FreeLinear
import K516.Moves
import K516.Finite
import K516.Words

noncomputable section
namespace K516

variable {L H : Type} [Group L] [Group H]

private def middle : L →* W L where
  toFun a := ⟨![1, a, 1], 1⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    fin_cases i <;> rfl
  map_mul' a b := by
    apply SemidirectProduct.ext _ (one_mul _).symm
    funext i
    change ![1,a * b,1] i = ![1,a,1] i * ![1,b,1] (i + 0)
    rw [add_zero]
    fin_cases i <;> simp

theorem inputA_words {p q : ℕ → L} (hp : WordSequence p) (hq : WordSequence q) :
    WordSequence fun n => inputA (p n) (q n) := by
  let r : T L F := ⟨![1,1,CP.right L F x], 1⟩
  have e : (fun n => inputA (p n) (q n)) =
      fun n => j (CP.left L F (p n)) * middle (CP.left L F (q n)) * r := by
    funext n
    refine SemidirectProduct.ext ?_ (by simp [inputA, first, j, middle,r])
    funext i
    fin_cases i <;> simp [inputA, first, j, middle, r]
  rw [e]
  exact (((hp.map (CP.left L F)).map j).mul ((hq.map (CP.left L F)).map middle)).mul
    (.const r)

theorem inputB_words (p q : ℕ → L) : WordSequence fun n => inputB (p n) (q n) :=
  .const (inputB (p 0) (q 0))

def Edge (p q : ℕ → L) (E : Effective H) (a : ℕ × ℕ) (n : ℕ) (b : ℕ × ℕ) : Prop :=
  ∃ f : T L F →* H, E.decode a.1 = f (inputA (p n) (q n)) ∧
    E.decode a.2 = f (inputB (p n) (q n)) ∧
    E.decode b.1 = f (nest L x) ∧ E.decode b.2 = f (nest L y)

def Safe (E : Effective H) (a : ℕ × ℕ) := FreePair (E.decode a.1) (E.decode a.2)

theorem reflect_free (f : L →* H) {p q : L} (h : FreePair (f p) (f q)) : FreePair p q := by
  have e : FreeGroup.lift (fun b : Bool => if b then f q else f p) =
      f.comp (FreeGroup.lift (fun b : Bool => if b then q else p)) := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp
  unfold FreePair at *
  rw [e] at h
  exact fun _ _ he => h (congrArg f he)

theorem Edge.safe {p q : ℕ → L} {E : Effective H} {a b : ℕ × ℕ} {n : ℕ}
    (h : Edge p q E a n b) (ha : Safe E a) : FreePair (p n) (q n) ∧ Safe E b := by
  obtain ⟨f,h₁,h₂,h₃,h₄⟩ := h
  unfold Safe at *
  rw [h₁, h₂] at ha
  rw [h₃, h₄]
  obtain ⟨hp,hb⟩ := step_backward f ha
  exact ⟨reflect_free (CP.left L F) hp,hb⟩

open Relation

theorem path_labels {p q : ℕ → L} {E : Effective H}
    (he : REPred fun t : (ℕ × ℕ) × ℕ × (ℕ × ℕ) => Edge p q E t.1 t.2.1 t.2.2)
    (s : ℕ → ℕ) (hs : ∀ n, FreePair (p n) (q n) → ∃ i, s i = n)
    (v : ℕ → ℕ × ℕ) (hv : Safe E (v 0))
    (hm : ∀ i, Edge p q E (v i) (s i) (v (i+1))) :
    REPred (fun n => FreePair (p n) (q n)) := by
  let R := fun a b => ∃ n, Edge p q E a n b
  have hreach (i) : ReflTransGen R (v 0) (v i) := by
    induction i with
    | zero => exact .refl
    | succ i h => exact h.tail ⟨s i, hm i⟩
  refine (paths_re (R := Edge p q E) he (v 0)).of_eq ?_
  intro n
  constructor
  · rintro ⟨a,b,ha,h⟩
    suffices hsafe : Safe E a from (h.safe hsafe).1
    clear h
    induction ha with
    | refl => exact hv
    | tail _ e ih => obtain ⟨i, hi⟩ := e; exact (hi.safe ih).2
  · intro hn
    obtain ⟨i,rfl⟩ := hs n hn
    exact ⟨_,_,hreach i,hm i⟩

open Tower

theorem tower_obstruction [Countable L] [Group.IsFinitelyPresented L] (hL : ComplexLinear L)
    {p q : ℕ → L} (hp : WordSequence p) (hq : WordSequence q)
    (s : ℕ → ℕ) (hs : ∀ i, FreePair (p (s i)) (q (s i)))
    (hs' : ∀ n, FreePair (p n) (q n) → ∃ i, s i = n)
    (hne : ¬ REPred fun n => FreePair (p n) (q n)) :
    ∃ (G : Type) (_ : Group G) (_ : Countable G), LocallyLinear G ∧ ¬ EmbedsInFP G := by
  let u (i : ℕ) : stage L i →* stage L (i+1) := push (entry (p (s i)) (q (s i))) i
  have hu (i) : Function.Injective (u i) := push_inj _ (entry_inj (hs i)) i
  let _ : ∀ i, Countable (stage L i) := Tower.countable L
  refine ⟨Chain.Lim u, inferInstance, Chain.countable u,
    Chain.locallyLinear u hu (Tower.linear hL complexLinear_F), ?_⟩
  rintro ⟨H,inst,hfp,f,hf⟩
  obtain ⟨E⟩ := Effective.exists_of_fp H
  let a (i : ℕ) : F →* H := f.comp ((Chain.inc u i).comp (Tower.inner L i))
  let b (i : ℕ) : T L F →* H := f.comp ((Chain.inc u (i+1)).comp (move L i))
  have link (i : ℕ) (z : F) :
      a i z = b i (entry (p (s i)) (q (s i)) z) := by
    dsimp only [a,b, MonoidHom.comp_apply]
    rw [natural]
    exact congrArg f (Chain.compat u i (Tower.inner L i z)).symm
  have out (i : ℕ) (z : F) : a (i+1) z = b i (nest L z) := by
    dsimp only [a,b, MonoidHom.comp_apply]
    rw [Tower.next]
  choose code hcode using E.onto
  let v (i : ℕ) := (code (a i x), code (a i y))
  have h0 : Safe E (v 0) := by
    simp only [Safe, v, hcode]
    have ea : FreeGroup.lift (fun c : Bool => if c then a 0 y else a 0 x) = a 0 := by
      apply FreeGroup.ext_hom
      intro c
      cases c <;> simp [x,y]
    unfold FreePair
    rw [ea]
    exact hf.comp (Chain.inc_inj u hu 0)
  have hm (i : ℕ) : Edge p q E (v i) (s i) (v (i+1)) := by
    refine ⟨b i, ?_, ?_, ?_, ?_⟩
    · simp only [v, hcode, link i x, entry_x]
    · simp only [v, hcode, link i y, entry_y]
    · exact (hcode _).trans (out i x)
    · exact (hcode _).trans (out i y)
  let _ : Group.IsFinitelyPresented (T L F) := fp_wcp L
  have he : REPred fun t : (ℕ × ℕ) × ℕ × (ℕ × ℕ) => Edge p q E t.1 t.2.1 t.2.2 :=
    moves_re E (inputA_words hp hq) (inputB_words p q) (nest L x) (nest L y)
  exact hne (path_labels he s hs' v h0 hm)

/-- A version of the undecidability theorem sufficient for the construction. -/
def LinearFreenessProblem : Prop :=
  ∃ (L : Type) (_ : Group L) (_ : Countable L) (_ : Group.IsFinitelyPresented L),
    ComplexLinear L ∧ ∃ p q : ℕ → L, WordSequence p ∧ WordSequence q ∧
      ¬ REPred (fun n => FreePair (p n) (q n))

theorem of_linear_freeness (h : LinearFreenessProblem) :
    ∃ (G : Type) (_ : Group G) (_ : Countable G), LocallyLinear G ∧ ¬ EmbedsInFP G := by
  obtain ⟨L,gl,cl,fl,hl,p,q,hp,hq,hne⟩ := h
  let S := {n : ℕ // FreePair (p n) (q n)}
  have : Nonempty S := by
    by_contra hS
    have he (n) : ¬FreePair (p n) (q n) := fun hn => hS ⟨⟨n,hn⟩⟩
    apply hne
    have ht : REPred (fun _ : ℕ => ∃ _ : ℕ, (0 : ℕ) = 1) :=
      re_prim_exists (p := fun (_ _ : ℕ) => (0 : ℕ) = 1)
        (Primrec.eq.comp (Primrec.const _) (Primrec.const _))
    exact ht.of_eq (fun n => by simp [he n])
  obtain ⟨s,hs⟩ := exists_surjective_nat S
  refine tower_obstruction hl hp hq (fun i => (s i).val) (fun i => (s i).property) ?_ hne
  intro n hn
  obtain ⟨i,hi⟩ := hs ⟨n,hn⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end K516
