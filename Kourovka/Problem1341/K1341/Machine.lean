import Mathlib.Computability.Halting

namespace K1341

/-- Horn clauses for arithmetic and evaluation. The four composite tags
are offsets 0, 2, 1, 3 from four times the successor of the payload. -/
def Rules {D : Type} (o : D) (s : D → D) (Ad Mu Pa Ev : D → D → D → Prop) : Prop :=
  (∀ x, Ad x o x) ∧
  (∀ x y z, Ad x y z → Ad x (s y) (s z)) ∧
  (∀ x, Mu x o o) ∧
  (∀ x y z t, Mu x y z → Ad z x t → Mu x (s y) t) ∧
  (∀ x y d t u, Ad (s x) d y → Mu y y t → Ad t x u → Pa x y u) ∧
  (∀ x y d t u v, Ad y d x → Mu x x t → Ad t x u → Ad u y v → Pa x y v) ∧
  (∀ n, Ev o n o) ∧
  (∀ n, Ev (s o) n (s n)) ∧
  (∀ x y n, Pa x y n → Ev (s (s o)) n x) ∧
  (∀ x y n, Pa x y n → Ev (s (s (s o))) n y) ∧
  (∀ f g p k n x y z, Pa f g p → Mu (s (s (s (s o)))) (s p) k →
    Ev f n x → Ev g n y → Pa x y z → Ev k n z) ∧
  (∀ f g p k n x y, Pa f g p → Mu (s (s (s (s o)))) (s p) k →
    Ev g n x → Ev f x y → Ev (s (s k)) n y) ∧
  (∀ f g p k a n x, Pa f g p → Mu (s (s (s (s o)))) (s p) k →
    Pa a o n → Ev f a x → Ev (s k) n x) ∧
  (∀ f g p k a m n x t u y v, Pa f g p → Mu (s (s (s (s o)))) (s p) k →
    Pa a m n → Ev (s k) n x → Pa m x t → Pa a t u → Ev g u y →
    Pa a (s m) v → Ev (s k) v y) ∧
  (∀ f k a m n, Mu (s (s (s (s o)))) (s f) k → Pa a m n → Ev f n o →
    Ev (s (s (s k))) n m) ∧
  (∀ f k a m n x v y, Mu (s (s (s (s o)))) (s f) k → Pa a m n → Ev f n (s x) →
    Pa a (s m) v → Ev (s (s (s k))) v y → Ev (s (s (s k))) n y)

def num {D : Type} (o : D) (s : D → D) (n : ℕ) : D := s^[n] o

open Nat.Partrec (Code)

@[simp] theorem num_zero {D : Type} (o : D) (s : D → D) : num o s 0 = o := rfl

@[simp] theorem num_succ {D : Type} (o : D) (s : D → D) (n : ℕ) :
    num o s n.succ = s (num o s n) :=
  Function.iterate_succ_apply' s n o

theorem encode_ofNatCode (n : ℕ) : (Code.ofNatCode n).encodeCode = n := by
  change Encodable.encode (Denumerable.ofNat Code n) = n
  simp

theorem ofNatCode_encode (c : Code) : Code.ofNatCode c.encodeCode = c := by
  change Denumerable.ofNat Code (Encodable.encode c) = c
  simp

theorem halting_not_computable :
    ¬ComputablePred (fun n : ℕ => ((Code.ofNatCode n).eval 0).Dom) := by
  intro h
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  refine ComputablePred.computable_iff.mpr ⟨_, hf.comp Computable.encode, funext fun c => ?_⟩
  simpa only [ofNatCode_encode, Code.encodeCode_eq] using congrFun he c.encodeCode

private theorem tag_pair (f g : Code) :
    (Code.pair f g).encodeCode = 4 * (Nat.pair f.encodeCode g.encodeCode).succ := by
  rw [Code.encodeCode]
  omega

private theorem tag_comp (f g : Code) :
    (Code.comp f g).encodeCode = (4 * (Nat.pair f.encodeCode g.encodeCode).succ).succ.succ := by
  rw [Code.encodeCode]
  omega

private theorem tag_prec (f g : Code) :
    (Code.prec f g).encodeCode = (4 * (Nat.pair f.encodeCode g.encodeCode).succ).succ := by
  rw [Code.encodeCode]
  omega

private theorem tag_rfind (f : Code) :
    (Code.rfind' f).encodeCode = (4 * f.encodeCode.succ).succ.succ.succ := by
  rw [Code.encodeCode]
  omega

set_option backward.isDefEq.respectTransparency false in
private theorem stop {f : Code} {a m : ℕ}
    (h : 0 ∈ f.eval (Nat.pair a m)) :
    m ∈ (Code.rfind' f).eval (Nat.pair a m) := by
  simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.map_eq_map, Part.mem_map_iff,
    Nat.mem_rfind]
  exact ⟨0, ⟨by simpa using h, fun {i} => (Nat.not_lt_zero _).elim⟩, by simp⟩

set_option backward.isDefEq.respectTransparency false in
private theorem advance {f : Code} {a m x y : ℕ}
    (h : x.succ ∈ f.eval (Nat.pair a m))
    (h' : y ∈ (Code.rfind' f).eval (Nat.pair a m.succ)) :
    y ∈ (Code.rfind' f).eval (Nat.pair a m) := by
  simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.map_eq_map, Part.mem_map_iff,
    Nat.mem_rfind] at h' ⊢
  obtain ⟨j, ⟨hj, hj'⟩, rfl⟩ := h'
  refine ⟨j + 1, ⟨by simpa [Nat.succ_add, add_assoc] using hj, fun {i} hi => ?_⟩, by omega⟩
  cases i with
  | zero => exact ⟨x.succ, by simpa using h, by simp⟩
  | succ i =>
    obtain ⟨z, hz, hne⟩ := hj' (Nat.lt_of_succ_lt_succ hi)
    exact ⟨z, by simpa [Nat.succ_add, add_assoc] using hz, by simp [hne]⟩

private theorem all_codes (n : ℕ) : ∃ c : Code, c.encodeCode = n :=
  ⟨_, encode_ofNatCode n⟩

theorem nat_rules : Rules 0 Nat.succ (fun x y z => x + y = z) (fun x y z => x * y = z)
    (fun x y z => Nat.pair x y = z) (fun c n x => x ∈ (Code.ofNatCode c).eval n) := by
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y _ rfl
    rfl
  · rintro x y _ _ rfl rfl
    rfl
  · rintro x _ d _ _ rfl rfl rfl
    rw [Nat.pair, ite_eq_left (by omega)]
  · rintro _ y d _ _ _ rfl rfl rfl rfl
    rw [Nat.pair, ite_eq_right (by omega)]
  · intro n
    simp [Code.ofNatCode, Code.eval, pure, PFun.pure]
  · intro n
    simp [Code.ofNatCode, Code.eval]
  · rintro x y _ rfl
    simp [Code.ofNatCode, Code.eval]
  · rintro x y _ rfl
    simp [Code.ofNatCode, Code.eval]
  · rintro f g _ _ n x y _ rfl rfl hx hy rfl
    obtain ⟨f, rfl⟩ := all_codes f
    obtain ⟨g, rfl⟩ := all_codes g
    rw [← tag_pair, ofNatCode_encode]
    rw [ofNatCode_encode] at hx hy
    simp only [Code.eval, Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff,
      Part.mem_map_iff]
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro f g _ _ n x y rfl rfl hx hy
    obtain ⟨f, rfl⟩ := all_codes f
    obtain ⟨g, rfl⟩ := all_codes g
    rw [← tag_comp, ofNatCode_encode]
    rw [ofNatCode_encode] at hx hy
    change y ∈ Part.bind (g.eval n) (fun i => f.eval i)
    apply Part.mem_bind_iff.mpr
    exact ⟨x, hx, hy⟩
  · rintro f g _ _ a _ x rfl rfl rfl hx
    obtain ⟨f, rfl⟩ := all_codes f
    obtain ⟨g, rfl⟩ := all_codes g
    rw [← tag_prec, ofNatCode_encode, Code.eval_prec_zero]
    rwa [ofNatCode_encode] at hx
  · rintro f g _ _ a m _ x _ _ y _ rfl rfl rfl hx rfl rfl hy rfl
    obtain ⟨f, rfl⟩ := all_codes f
    obtain ⟨g, rfl⟩ := all_codes g
    rw [← tag_prec, ofNatCode_encode] at hx ⊢
    rw [ofNatCode_encode] at hy
    rw [Code.eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff]
    exact ⟨x, hx, hy⟩
  · rintro f _ a m _ rfl rfl hx
    obtain ⟨f, rfl⟩ := all_codes f
    rw [← tag_rfind, ofNatCode_encode]
    apply stop
    rwa [ofNatCode_encode] at hx
  · rintro f _ a m _ x _ y rfl rfl hx rfl hy
    obtain ⟨f, rfl⟩ := all_codes f
    rw [← tag_rfind, ofNatCode_encode] at hy ⊢
    rw [ofNatCode_encode] at hx
    exact advance hx hy

private theorem pair_surj (n : ℕ) : ∃ a b, Nat.pair a b = n :=
  ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩

set_option backward.isDefEq.respectTransparency false in
/-- Any model of the clauses contains every genuine evaluation on numerals.
Neither functionality of the relations nor distinctness of numerals is needed. -/
theorem Rules.eval {D : Type} {o : D} {s : D → D} {Ad Mu Pa Ev : D → D → D → Prop}
    (h : Rules o s Ad Mu Pa Ev) {c : Code} {n x : ℕ} (hx : x ∈ c.eval n) :
    Ev (num o s c.encodeCode) (num o s n) (num o s x) := by
  obtain ⟨ha0, has, hm0, hms, hlt, hge, hz, hs, hl, hr, hp, hc, hpr0, hprs, hstop, hadv⟩ := h
  have add (a b : ℕ) : Ad (num o s a) (num o s b) (num o s (a + b)) := by
    induction b with
    | zero => exact ha0 _
    | succ b ih =>
      rw [Nat.add_succ a b, num_succ, num_succ]
      exact has _ _ _ ih
  have mul (a b : ℕ) : Mu (num o s a) (num o s b) (num o s (a * b)) := by
    induction b with
    | zero => exact hm0 _
    | succ b ih =>
      rw [Nat.mul_succ, num_succ]
      exact hms _ _ _ _ ih (add _ _)
  have pair (a b : ℕ) : Pa (num o s a) (num o s b) (num o s (Nat.pair a b)) := by
    rw [Nat.pair]
    split
    next e =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.succ ≤ b from e)
      have h := add a.succ d
      rw [← hd, num_succ] at h
      exact hlt _ _ _ _ _ h (mul b b) (add _ _)
    next e =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
      have h := add b d
      rw [← hd] at h
      exact hge _ _ _ _ _ _ h (mul a a) (add _ _) (add _ _)
  have four (p : ℕ) : Mu (s (s (s (s o)))) (s (num o s p)) (num o s (4 * p.succ)) := by
    rw [← num_succ o s p]
    exact mul 4 p.succ
  rw [Code.evaln_complete] at hx
  obtain ⟨k, hx⟩ := hx
  induction k generalizing c n x with
  | zero => simp [Code.evaln] at hx
  | succ k ih =>
    induction c generalizing n x <;>
      simp only [Code.evaln, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.guard_eq_some', exists_const] at hx
    case zero =>
      obtain ⟨_, he⟩ := hx
      have he' : 0 = x := Option.some.inj he
      subst x
      exact hz _
    case succ =>
      obtain ⟨_, he⟩ := hx
      have he' : n.succ = x := Option.some.inj he
      subst x
      rw [num_succ]
      exact hs _
    case left =>
      obtain ⟨_, he⟩ := hx
      have he' : n.unpair.1 = x := Option.some.inj he
      subst x
      have h := pair n.unpair.1 n.unpair.2
      rw [Nat.pair_unpair] at h
      exact hl _ _ _ h
    case right =>
      obtain ⟨_, he⟩ := hx
      have he' : n.unpair.2 = x := Option.some.inj he
      subst x
      have h := pair n.unpair.1 n.unpair.2
      rw [Nat.pair_unpair] at h
      exact hr _ _ _ h
    case pair f g hf hg =>
      simp_rw [Seq.seq, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
        exists_exists_and_eq_and] at hx
      obtain ⟨_, y, hy, z, hz, rfl⟩ := hx
      rw [tag_pair]
      exact hp _ _ _ _ _ _ _ _ (pair _ _) (four _) (hf hy) (hg hz) (pair _ _)
    case comp f g hf hg =>
      obtain ⟨_, y, hy, hx⟩ := hx
      rw [tag_comp, num_succ, num_succ]
      exact hc _ _ _ _ _ _ _ (pair _ _) (four _) (hg hy) (hf hx)
    case prec f g hf hg =>
      obtain ⟨a, m, rfl⟩ := pair_surj n
      rw [tag_prec, num_succ]
      cases m with
      | zero =>
        simp only [Nat.unpaired, Nat.unpair_pair] at hx
        exact hpr0 _ _ _ _ _ _ _ (pair _ _) (four _) (pair a 0) (hf hx.2)
      | succ m =>
        simp only [Nat.unpaired, Nat.unpair_pair, Option.bind_eq_some_iff] at hx
        obtain ⟨_, y, hy, hx⟩ := hx
        have hy' := ih hy
        rw [tag_prec, num_succ] at hy'
        have hv := pair a m.succ
        rw [num_succ] at hv
        exact hprs _ _ _ _ _ _ _ _ _ _ _ _ (pair _ _) (four _) (pair a m) hy'
          (pair _ _) (pair _ _) (hg hx) hv
    case rfind' f hf =>
      obtain ⟨a, m, rfl⟩ := pair_surj n
      rw [tag_rfind, num_succ, num_succ, num_succ]
      simp only [Nat.unpair_pair] at hx
      obtain ⟨_, y, hy, hx⟩ := hx
      cases y with
      | zero =>
        have he : m = x := Option.some.inj hx
        subst x
        exact hstop _ _ _ _ _ (four _) (pair a m) (hf hy)
      | succ y =>
        have hx' := ih hx
        rw [tag_rfind, num_succ, num_succ, num_succ] at hx'
        have hy' := hf hy
        rw [num_succ] at hy'
        have hv := pair a m.succ
        rw [num_succ] at hv
        exact hadv _ _ _ _ _ _ _ _ (four _) (pair a m) hy' hv hx'

end K1341
