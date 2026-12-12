import K2179.Separation

/-!
# Finite residuals through recursive signed transfers

A family accepts arbitrary forward and backward oracle maps. Its finite
residuals are required only up to the first oracle call. After this call
the oracle itself may have unrestricted complexity.

The recursive theorem assumes the equations on each slot and the identity
off the slots. Existence, invertibility and dense patches are separate
questions, as in the paired insertion construction.
-/

namespace K2179.Transfer

open K2179.Sep

abbrev Oracle := Bool → Bits → Bits
abbrev Family := Oracle → Bits → Bits

def blank : Oracle := fun _ x => x

/-- One complete invocation on a cylinder, uniform over all oracles. -/
def Call (F : Family) (b : Bool) (u v : Word) : Prop :=
  ∀ q x, F q (front u x) = front v (q b x)

def calls (F : Family) (b : Bool) : Code := {u | ∃ v, Call F b u v}

def Hit (F : Family) (x : Bits) : Prop :=
  ∃ b u v y, Call F b u v ∧ x = front u y

/-- No dependence on the oracle off its call cylinders. -/
def Local (F : Family) : Prop :=
  ∀ x, (¬ Hit F x) → ∀ q, F q x = F blank x

/-- The language description, allowing infinitely many requests. -/
structure Description (F : Family) (L : Bool → Code) : Prop where
  regular : ∀ b, Reg (L b)
  chart : ∀ b u, u ∈ L b → ∃ v, Call F b u v
  outside : ∀ x, (¬ ∃ b u y, u ∈ L b ∧ x = front u y) → ∀ q, F q x = F blank x

/-- A finite-state template with regular request languages. -/
def Rational (F : Family) : Prop :=
  FiniteState (F blank) ∧ ∃ L, Description F L

/-- A complete request has already been read by the end of this word. -/
def Stopped (F : Family) (w : Word) : Prop :=
  ∃ b u v d, Call F b u v ∧ w = u ++ d

/-- Uniform residual factorization before the first request. -/
def AtState (F : Family) (u o : Word) (G : Family) : Prop :=
  ∀ q x, F q (front u x) = front o (G q x)

def Resolves (F : Family) (S : Set Family) (w : Word) : Prop :=
  Stopped F w ∨ ∃ G ∈ S, ∃ o, AtState F w o G

def Bounded (F : Family) : Prop :=
  ∃ S : Set Family, S.Finite ∧ ∀ w, Resolves F S w

/-- An arbitrary constant oracle rules out any strict extension of a call. -/
theorem Call.no_extension {F : Family} {b c : Bool} {u v w d : Word}
    (h : Call F b u v) (k : Call F c (u ++ d) w) : d = [] := by
  have hw : w = v ++ d := by
    apply prefix_eq
    intro x
    change front w (blank c x) = _
    rw [← k blank x, front_append, h blank _, front_append]
    rfl
  cases d with
  | nil => rfl
  | cons a d =>
    let q : Oracle := fun _ _ _ => !a
    have e := k q (fun _ => false)
    rw [front_append, h q _, hw, front_append] at e
    exact (Bool.not_ne_self a (congrFun (front_inj v e) 0)).elim

theorem Call.sign {F : Family} {b c : Bool} {u v w : Word}
    (h : Call F b u v) (k : Call F c u w) : b = c := by
  have hv : v = w := prefix_eq v w (fun x => (h blank x).symm.trans (k blank x))
  let q : Oracle := fun i _ _ => i
  have he := (h q (fun _ => false)).symm.trans (k q (fun _ => false))
  rw [hv] at he
  exact congrFun (front_inj w he) 0

theorem free_calls (F : Family) : Free (⋃ b, calls F b) := by
  intro u hu v hv x y he
  obtain ⟨b, w, hw⟩ := Set.mem_iUnion.mp hu
  obtain ⟨c, z, hz⟩ := Set.mem_iUnion.mp hv
  rcases comparable u v x y he with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [hz.no_extension hw, List.append_nil]
  · rw [hw.no_extension hz, List.append_nil]

theorem AtState.residual_calls {F G : Family} {u o : Word} (h : AtState F u o G)
    (b : Bool) : residual (calls F b) u = calls G b := by
  ext d
  constructor
  · rintro ⟨w, hw⟩
    have he : ∀ x, front w x = front o (G blank (front d x)) := by
      intro x
      change front w (blank b x) = _
      rw [← hw blank x, front_append, h blank _]
    obtain ⟨r, rfl, _⟩ := factors w o _ he
    refine ⟨r, ?_⟩
    intro q x
    apply front_inj o
    rw [← h q _, ← front_append u, hw q _, front_append]
  · rintro ⟨r, hr⟩
    refine ⟨o ++ r, ?_⟩
    intro q x
    rw [front_append, h q _, hr q _, front_append]

theorem Stopped.residual_calls {F : Family} {w : Word} (h : Stopped F w) (b : Bool) :
    residual (calls F b) w ⊆ {[]} := by
  obtain ⟨c, u, v, d, h, rfl⟩ := h
  rintro r ⟨z, hz⟩
  rw [List.append_assoc] at hz
  exact (List.append_eq_nil_iff.mp (h.no_extension hz)).2

theorem Bounded.regular {F : Family} (h : Bounded F) (b : Bool) : Reg (calls F b) := by
  obtain ⟨S, hs, hS⟩ := h
  apply ((Set.finite_singleton ([] : Word)).powerset.union
    (hs.image (fun G => calls G b))).subset
  rintro _ ⟨u, rfl⟩
  rcases hS u with h | ⟨G, hG, o, ho⟩
  · exact Or.inl (h.residual_calls b)
  · exact Or.inr ⟨G, hG, (ho.residual_calls b).symm⟩

theorem Bounded.template {F : Family} (h : Bounded F) : FiniteState (F blank) := by
  obtain ⟨S, hs, hS⟩ := h
  refine ⟨_, (hs.image (fun G => G blank)).insert (id : Bits → Bits), ?_⟩
  intro u
  rcases hS u with ⟨b, p, v, d, hp, rfl⟩ | ⟨G, hG, o, ho⟩
  · refine ⟨id, Or.inl rfl, v ++ d, ?_⟩
    intro x
    rw [front_append, hp blank _, front_append]
    rfl
  · exact ⟨G blank, Or.inr ⟨G, hG, rfl⟩, o, ho blank⟩

theorem Bounded.rational {F : Family} (h : Bounded F) (hl : Local F) : Rational F := by
  refine ⟨h.template, calls F, h.regular, fun _ _ e => e, ?_⟩
  intro x hx
  apply hl x
  rintro ⟨b, u, v, y, hv, he⟩
  exact hx ⟨b, u, y, ⟨v, hv⟩, he⟩

/-! ## From ordinary residuals to residuals uniform in the oracle -/

/-- After an unfinished input prefix, a residual family is determined
by its blank state and its remaining two request languages. -/
def slices (t : Bits → Bits) (L : Bool → Code) : Set Family :=
  {G | G blank = t ∧ (∀ b u, u ∈ L b → ∃ v, Call G b u v) ∧
    ∀ x, (¬ ∃ b u y, u ∈ L b ∧ x = front u y) → ∀ q, G q x = t x}

theorem slices_subsingleton (t : Bits → Bits) (L : Bool → Code) :
    (slices t L).Subsingleton := by
  rintro G ⟨hG, hG₁, hG₂⟩ H ⟨hH, hH₁, hH₂⟩
  funext q x
  by_cases hx : ∃ b u y, u ∈ L b ∧ x = front u y
  · obtain ⟨b, u, y, hu, rfl⟩ := hx
    obtain ⟨v, hv⟩ := hG₁ b u hu
    obtain ⟨w, hw⟩ := hH₁ b u hu
    have e : v = w := by
      apply prefix_eq
      intro z
      change front v (blank b z) = front w (blank b z)
      rw [← hv blank z, ← hw blank z, hG, hH]
    rw [hv q _, hw q _, e]
  · exact (hG₂ x hx q).trans (hH₂ x hx q).symm

theorem Description.lift {F : Family} {L : Bool → Code} (h : Description F L)
    {p o : Word} {t : Bits → Bits} (hr : Reads (F blank) p o t)
    (hn : ¬ Stopped F p) :
    ∃ G ∈ slices t (fun b => residual (L b) p), AtState F p o G := by
  let R := fun b => residual (L b) p
  have ask : ∀ b d, d ∈ R b → ∃ s, ∀ q x,
      F q (front p (front d x)) = front o (front s (q b x)) := by
    intro b d hd
    obtain ⟨v, hv⟩ := h.chart b (p ++ d) hd
    have hv' : ∀ x, front v x = front o (t (front d x)) := by
      intro x
      change front v (blank b x) = _
      rw [← hv blank x, front_append, hr _]
    obtain ⟨s, rfl, _⟩ := factors v o _ hv'
    exact ⟨s, fun q x => by rw [← front_append, hv q x, front_append]⟩
  have miss : ∀ x, (¬ ∃ b d y, d ∈ R b ∧ x = front d y) → ∀ q,
      F q (front p x) = front o (t x) := by
    intro x hx q
    refine (h.outside (front p x) ?_ q).trans (hr x)
    rintro ⟨b, u, y, hu, he⟩
    rcases comparable p u x y he with ⟨d, hd⟩ | ⟨d, rfl⟩
    · obtain ⟨v, hv⟩ := h.chart b u hu
      exact hn ⟨b, u, v, d, hv, hd⟩
    · rw [front_append] at he
      exact hx ⟨b, d, y, hu, front_inj p he⟩
  have img : ∀ q x, ∃ y, F q (front p x) = front o y := by
    intro q x
    by_cases hx : ∃ b d y, d ∈ R b ∧ x = front d y
    · obtain ⟨b, d, y, hd, rfl⟩ := hx
      obtain ⟨s, hs⟩ := ask b d hd
      exact ⟨_, hs q y⟩
    · exact ⟨_, miss x hx q⟩
  choose G hG using img
  refine ⟨G, ⟨?_, ?_, ?_⟩, hG⟩
  · funext x
    exact front_inj o ((hG blank x).symm.trans (hr x))
  · intro b d hd
    obtain ⟨s, hs⟩ := ask b d hd
    exact ⟨s, fun q x => front_inj o ((hG q _).symm.trans (hs q x))⟩
  · intro x hx q
    exact front_inj o ((hG q x).symm.trans (miss x hx q))

theorem Rational.locality {F : Family} (h : Rational F) : Local F := by
  obtain ⟨_, L, hL⟩ := h
  intro x hx
  apply hL.outside x
  rintro ⟨b, u, y, hu, he⟩
  obtain ⟨v, hv⟩ := hL.chart b u hu
  exact hx ⟨b, u, v, y, hv, he⟩

theorem Rational.bounded {F : Family} (h : Rational F) : Bounded F := by
  obtain ⟨⟨S, hs, hS⟩, L, hL⟩ := h
  let _ : ∀ b, Finite (Set.range (residual (L b))) :=
    fun b => Set.Finite.to_subtype (hL.regular b)
  let J := ∀ b, Set.range (residual (L b))
  let A := fun (t : Bits → Bits) (j : J) => slices t (fun b => (j b).val)
  have hf : (⋃ t ∈ S, ⋃ j : J, A t j).Finite :=
    hs.biUnion (fun t _ => Set.finite_iUnion (fun j : J =>
      (slices_subsingleton t (fun b => (j b).val)).finite))
  refine ⟨_, hf, ?_⟩
  intro p
  by_cases hn : Stopped F p
  · exact Or.inl hn
  obtain ⟨t, ht, o, ho⟩ := hS p
  obtain ⟨G, hG, hG'⟩ := hL.lift ho hn
  let j : J := fun b => ⟨residual (L b) p, p, rfl⟩
  exact Or.inr ⟨G, Set.mem_iUnion₂.mpr ⟨t, ht, Set.mem_iUnion.mpr ⟨j, hG⟩⟩, o, hG'⟩

theorem rational_iff (F : Family) : Rational F ↔ Bounded F ∧ Local F :=
  ⟨fun h => ⟨h.bounded, h.locality⟩, fun h => h.1.rational h.2⟩

/-! ## Relaying a call with no return instruction -/

def bind (F : Family) (H : Bool → Family) : Family := fun q => F (fun b => H b q)

theorem AtState.append {F G K : Family} {p o u v : Word}
    (h : AtState F p o G) (k : AtState G u v K) : AtState F (p ++ u) (o ++ v) K := by
  intro q x
  rw [front_append, h q _, k q _, front_append]

theorem AtState.call {F G : Family} {p o u v : Word} {b : Bool}
    (h : AtState F p o G) (k : Call G b u v) : Call F b (p ++ u) (o ++ v) := by
  intro q x
  rw [front_append, h q _, k q _, front_append]

theorem AtState.hit {F G : Family} {p o : Word} {x : Bits}
    (h : AtState F p o G) (hx : Hit G x) : Hit F (front p x) := by
  obtain ⟨b, u, v, y, k, rfl⟩ := hx
  exact ⟨b, _, _, y, h.call k, (front_append p u y).symm⟩

theorem AtState.resolves {F G : Family} {p o w : Word} {S : Set Family}
    (h : AtState F p o G) (k : Resolves G S w) : Resolves F S (p ++ w) := by
  rcases k with ⟨b, u, v, d, hu, rfl⟩ | ⟨K, hK, v, hv⟩
  · exact Or.inl ⟨b, _, _, d, h.call hu, (List.append_assoc ..).symm⟩
  · exact Or.inr ⟨K, hK, _, h.append hv⟩

theorem Call.relay {F : Family} {b : Bool} {u v : Word}
    (h : Call F b u v) (H : Bool → Family) : AtState (bind F H) u v (H b) :=
  fun q x => h (fun c => H c q) x

theorem Resolves.relay {F : Family} {A S : Set Family} {w : Word} {H : Bool → Family}
    (h : Resolves F A w) (ha : ∀ G ∈ A, bind G H ∈ S)
    (hk : ∀ b (d : Word), d.length ≤ w.length → Resolves (H b) S d) :
    Resolves (bind F H) S w := by
  rcases h with ⟨b, u, v, d, hu, rfl⟩ | ⟨G, hG, o, ho⟩
  · exact (hu.relay H).resolves (hk b d (by simp))
  · exact Or.inr ⟨bind G H, ha G hG, o, fun q x => ho (fun c => H c q) x⟩

theorem Resolves.mono {F : Family} {A S : Set Family} {w : Word}
    (h : Resolves F A w) (hs : A ⊆ S) : Resolves F S w := by
  rcases h with h | ⟨G, hG, o, ho⟩
  · exact Or.inl h
  · exact Or.inr ⟨G, hs hG, o, ho⟩

theorem Bounded.substitute {F : Family} {H : Bool → Family}
    (hf : Bounded F) (hh : ∀ b, Bounded (H b)) : Bounded (bind F H) := by
  obtain ⟨A, ha, hA⟩ := hf
  choose S hs hS using hh
  refine ⟨_, (ha.image (fun G => bind G H)).union (Set.finite_iUnion hs), ?_⟩
  intro w
  apply (hA w).relay
  · exact fun G hG => Or.inl ⟨G, hG, rfl⟩
  · exact fun b d _ => (hS b d).mono (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨b, h⟩))

theorem Local.substitute {F : Family} {H : Bool → Family}
    (hf : Local F) (hh : ∀ b, Local (H b)) : Local (bind F H) := by
  intro x hx q
  by_cases hit : Hit F x
  · obtain ⟨b, u, v, y, h, rfl⟩ := hit
    have hk := h.relay H
    rw [hk q _, hk blank _, hh b y (fun e => hx (hk.hit e)) q]
  · exact (hf x hit (fun b => H b q)).trans (hf x hit (fun b => H b blank)).symm

/-- Substituting the new parameter family back into a previously available generator. -/
theorem Rational.substitute {F : Family} {H : Bool → Family}
    (hf : Rational F) (hh : ∀ b, Rational (H b)) : Rational (bind F H) :=
  (hf.bounded.substitute fun b => (hh b).bounded).rational
    (hf.locality.substitute fun b => (hh b).locality)

/-! ## Recursion on a finite set of slots -/

variable {ι : Type*}

/-- The equations for a paired solution, with a free oracle at the extra slot.
The parameter order in H is sign, oracle, then input stream. -/
structure Slots (d : Option ι → Word) (T : ι → Bool → Family) (H : Bool → Family) : Prop where
  positive : ∀ i, 0 < (d (some i)).length
  direct : ∀ b, Call (H b) b (d none) (d none)
  target : ∀ i b, AtState (H b) (d (some i)) (d (some i)) (bind (T i b) H)
  outside : ∀ b q x, (¬ ∃ i y, x = front (d i) y) → H b q x = x

variable {d : Option ι → Word} {T : ι → Bool → Family} {H : Bool → Family}

/-- An unfinished slot is one of finitely many proper prefixes. After a slot
has been entered, each subsequent recursive call consumes a positive number
of letters. No stack of pending output operations needs to be remembered. -/
theorem Slots.bounded [Finite ι] (h : Slots d T H) (ht : ∀ i b, Bounded (T i b)) :
    ∀ b, Bounded (H b) := by
  choose A ha hA using ht
  let P := ⋃ j, {w : Word | w ∈ (d j).inits}
  have hp : P.Finite := Set.finite_iUnion (fun j => (d j).inits.finite_toSet)
  let I : Family := fun _ x => x
  let S₀ := ⋃ b, (fun w q x => H b q (front w x)) '' P
  let S₁ := ⋃ i, ⋃ b, (fun G => bind G H) '' A i b
  let S := insert I (S₀ ∪ S₁)
  have hs₀ : S₀.Finite :=
    Set.finite_iUnion (fun b => hp.image (fun w q x => H b q (front w x)))
  have hs₁ : S₁.Finite := Set.finite_iUnion (fun i =>
    Set.finite_iUnion (fun b => (ha i b).image (fun G => bind G H)))
  have hs : S.Finite := (hs₀.union hs₁).insert I
  have run : ∀ n : ℕ, ∀ (w : Word), w.length < n → ∀ b, Resolves (H b) S w := by
    intro n
    induction n with
    | zero => exact fun _ hw => (Nat.not_lt_zero _ hw).elim
    | succ n ih =>
      intro w hw b
      by_cases done : ∃ j v, w = d j ++ v
      · obtain ⟨j, v, rfl⟩ := done
        cases j with
        | none => exact Or.inl ⟨b, _, _, v, h.direct b, rfl⟩
        | some i =>
          apply (h.target i b).resolves
          apply (hA i b v).relay
          · intro G hG
            exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i,
              Set.mem_iUnion.mpr ⟨b, G, hG, rfl⟩⟩))
          · intro c r hr
            have hpos := h.positive i
            rw [List.length_append] at hw
            exact ih r (by omega) c
      by_cases somePrefix : w ∈ P
      · exact Or.inr ⟨fun q x => H b q (front w x),
          Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨b, w, somePrefix, rfl⟩)), [], fun _ _ => rfl⟩
      · refine Or.inr ⟨I, Or.inl rfl, w, ?_⟩
        intro q x
        apply h.outside
        rintro ⟨j, y, he⟩
        rcases comparable w (d j) _ _ he with ⟨v, hv⟩ | ⟨v, hv⟩
        · exact done ⟨j, v, hv⟩
        · exact somePrefix (Set.mem_iUnion.mpr ⟨j, (List.mem_inits _ _).mpr ⟨v, hv.symm⟩⟩)
  exact fun b => ⟨S, hs, fun w => run _ w (Nat.lt_succ_self _) b⟩

/-- Prefixing one nonempty word promotes agreement below n to agreement
at coordinate n. -/
theorem front_gain (p : Word) (hp : 0 < p.length) (x y : Bits) (n : ℕ)
    (h : ∀ i < n, x i = y i) : front p x n = front p y n := by
  by_cases lt : n < p.length
  · exact front_before _ _ _ lt
  have shift : ∀ (u : Word) (z : Bits) (i : ℕ), front u z (i + u.length) = z i := by
    intro u z i
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.length_cons, ← Nat.add_assoc]
      exact ih
  have e : n - p.length + p.length = n := by omega
  exact (congrArg (front p x) e.symm).trans ((shift p x _).trans
    ((h _ (by omega)).trans ((shift p y _).symm.trans (congrArg (front p y) e))))

/-- Even an input that makes infinitely many transfers, never reaching
the free slot, has output independent of the oracle. -/
theorem Slots.locality (h : Slots d T H) (ht : ∀ i b, Local (T i b)) :
    ∀ b, Local (H b) := by
  have ind : ∀ n : ℕ, ∀ b x, (¬ Hit (H b) x) → ∀ q, H b q x n = H b blank x n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b x hx q
      by_cases occupied : ∃ j y, x = front (d j) y
      · obtain ⟨j, y, rfl⟩ := occupied
        cases j with
        | none => exact (hx ⟨b, _, _, y, h.direct b, rfl⟩).elim
        | some i =>
          have slot := h.target i b
          by_cases hy : Hit (T i b) y
          · obtain ⟨c, u, v, z, hu, rfl⟩ := hy
            have step := slot.append (hu.relay H)
            rw [← front_append] at hx ⊢
            rw [step q _, step blank _]
            have pos : 0 < (d (some i) ++ v).length := by
              rw [List.length_append]
              exact Nat.add_pos_left (h.positive i) _
            exact front_gain _ pos _ _ n
              (fun m hm => ih m hm c z (fun hz => hx (step.hit hz)) q)
          · rw [slot q _, slot blank _]
            have ee : bind (T i b) H q y = bind (T i b) H blank y :=
              (ht i b y hy _).trans (ht i b y hy _).symm
            rw [ee]
      · rw [h.outside b q x occupied, h.outside b blank x occupied]
  exact fun b x hx q => funext (fun n => ind n b x hx q)

theorem Slots.rational [Finite ι] (h : Slots d T H) (ht : ∀ i b, Rational (T i b)) :
    ∀ b, Rational (H b) := by
  intro b
  exact (h.bounded (fun i c => (ht i c).bounded) b).rational
    (h.locality (fun i c => (ht i c).locality) b)

theorem Slots.closure [Finite ι] (h : Slots d T H) (ht : ∀ i b, Rational (T i b)) :
    ∀ b, FiniteState (H b blank) ∧ (∀ c, Reg (calls (H b) c)) ∧
      Free (⋃ c, calls (H b) c) ∧ Local (H b) := by
  intro b
  have hb := h.bounded (fun i c => (ht i c).bounded) b
  exact ⟨hb.template, hb.regular, free_calls _, h.locality (fun i c => (ht i c).locality) b⟩

/-! ## Packing countably many identical copies -/

def Occupied (U : Code) (x : Bits) : Prop := ∃ u ∈ U, ∃ y, x = front u y

/-- A router handing each cylinder of U to the forward parameter. -/
noncomputable def gate (U : Code) : Family := by
  classical
  exact fun q x => if h : Occupied U x then
    front h.choose (q false h.choose_spec.2.choose) else x

theorem gate_out {U : Code} {x : Bits} (h : ¬ Occupied U x) (q : Oracle) : gate U q x = x := by
  classical
  simp only [gate, dite_eq_right h]

theorem gate_in {U : Code} (hu : Free U) (u : Word) (h : u ∈ U) :
    Call (gate U) false u u := by
  classical
  intro q x
  have hit : Occupied U (front u x) := ⟨u, h, x, rfl⟩
  have he := hit.choose_spec.2.choose_spec
  have heq := hu u h hit.choose hit.choose_spec.1 _ _ he
  have hx : x = hit.choose_spec.2.choose := by
    apply front_inj u
    exact he.trans (congrArg (fun w => front w hit.choose_spec.2.choose) heq.symm)
  simp only [gate, dite_eq_left hit]
  exact congrArg₂ (fun w y => front w (q false y)) heq.symm hx.symm

theorem gate_rational {U : Code} (hu : Free U) (ru : Reg U) : Rational (gate U) := by
  let L : Bool → Code := fun b => if b then ∅ else U
  have hb : gate U blank = id := by
    funext x
    by_cases h : Occupied U x
    · obtain ⟨u, h, y, rfl⟩ := h
      exact gate_in hu u h blank y
    · exact gate_out h _
  refine ⟨?_, L, ?_, ?_, ?_⟩
  · rw [hb]
    exact ⟨{id}, Set.finite_singleton _, fun u => ⟨id, rfl, u, fun _ => rfl⟩⟩
  · intro b
    cases b with
    | false => exact ru
    | true =>
      have he : Reg ∅ := by
        apply (Set.finite_singleton (∅ : Code)).subset
        rintro _ ⟨w, rfl⟩
        rfl
      exact he
  · rintro (_ | _) u hu'
    · exact ⟨u, gate_in hu u hu'⟩
    · exact (show False from hu').elim
  · intro x hx q
    have h : ¬ Occupied U x := by
      rintro ⟨u, h, y, hy⟩
      exact hx ⟨false, u, y, h, hy⟩
    rw [gate_out h, gate_out h]

/-- Closure under the stack operation for an arbitrary regular prefix code. -/
theorem Rational.copies {U : Code} {F G : Family} (hf : Rational F)
    (hu : Free U) (ru : Reg U)
    (hi : ∀ u ∈ U, AtState G u u F)
    (ho : ∀ x, (¬ Occupied U x) → ∀ q, G q x = x) : Rational G := by
  have eq : G = bind (gate U) (fun _ => F) := by
    funext q x
    by_cases h : Occupied U x
    · obtain ⟨u, h, y, rfl⟩ := h
      exact (hi u h q y).trans ((gate_in hu u h).relay (fun _ => F) q y).symm
    · exact (ho x h q).trans (gate_out h (fun _ => F q)).symm
  rw [eq]
  exact (gate_rational hu ru).substitute (fun _ => hf)

def ones : Code := {w | ∀ b ∈ w, b = true}
def positiveRuns : Code := {w | w ≠ [] ∧ w ∈ ones}

theorem regular_runs : Reg positiveRuns := by
  apply (((Set.finite_singleton (∅ : Code)).insert ones).insert positiveRuns).subset
  rintro _ ⟨p, rfl⟩
  by_cases hp : p = []
  · subst p
    exact Or.inl rfl
  by_cases h : p ∈ ones
  · apply Or.inr
    apply Or.inl
    ext r
    change (p ++ r ≠ [] ∧ ∀ b ∈ p ++ r, b = true) ↔ ∀ b ∈ r, b = true
    constructor
    · exact fun h' b hb => h'.2 b (List.mem_append_right _ hb)
    · intro hr
      refine ⟨fun he => hp (List.append_eq_nil_iff.mp he).1, ?_⟩
      intro b hb
      exact (List.mem_append.mp hb).elim (h b) (hr b)
  · refine Or.inr (Or.inr ?_)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact h (fun b hb => hr.2 b (List.mem_append_left _ hb))

/-- The stack used for extraction has addresses 10, 110, 1110, and so on. -/
def address (n : ℕ) : Word := List.replicate (n + 1) true ++ [false]

theorem regular_stack : Reg (Set.range address) := by
  have eq : Set.range address = suffixCode positiveRuns [false] := by
    ext w
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨List.replicate (n + 1) true,
        ⟨by simp, fun _ hb => List.eq_of_mem_replicate hb⟩, rfl⟩
    · rintro ⟨u, ⟨hu, ho⟩, rfl⟩
      have pos : 0 < u.length := List.length_pos_iff.mpr hu
      refine ⟨u.length - 1, ?_⟩
      rw [address, Nat.sub_add_cancel pos, ← List.eq_replicate_length.mpr ho]
  rw [eq]
  exact regular_runs.suffix _

theorem free_stack : Free (Set.range address) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x y h
  have step : ∀ a b : ℕ,
      front (List.replicate a true ++ [false]) x =
      front (List.replicate b true ++ [false]) y → a = b := by
    intro a
    induction a with
    | zero =>
      rintro (_ | b) e
      · rfl
      · exact (Bool.false_ne_true (congrFun e 0)).elim
    | succ a ih =>
      rintro (_ | b) e
      · exact (Bool.false_ne_true (congrFun e.symm 0)).elim
      · exact congrArg Nat.succ (ih b (funext fun k => congrFun e (k + 1)))
  exact congrArg address (Nat.succ.inj (step (i+1) (j+1) h))

theorem Rational.stack {F G : Family} (hf : Rational F)
    (hi : ∀ n, AtState G (address n) (address n) F)
    (ho : ∀ x, (¬ ∃ n y, x = front (address n) y) → ∀ q, G q x = x) : Rational G := by
  apply hf.copies free_stack regular_stack
  · rintro _ ⟨n, rfl⟩
    exact hi n
  · intro x hx
    apply ho x
    rintro ⟨n, y, hy⟩
    exact hx ⟨address n, ⟨n, rfl⟩, y, hy⟩


/-- Recursion also accepts an entire stack of copies of each target. -/
theorem Slots.stacked [Finite ι] {G : ι → Bool → Family} (h : Slots d G H)
    (ht : ∀ i b, Rational (T i b))
    (hi : ∀ i b n, AtState (G i b) (address n) (address n) (T i b))
    (ho : ∀ i b x, (¬ ∃ n y, x = front (address n) y) → ∀ q, G i b q x = x) :
    ∀ b, Rational (H b) :=
  h.rational (fun i b => (ht i b).stack (hi i b) (ho i b))

/-- Output words of requests of a given sign. -/
def results (F : Family) (b : Bool) : Code := {v | ∃ u, Call F b u v}

theorem results_eq (F : Family) (b : Bool) :
    results F b = outputs (F blank) (calls F b) := by
  ext v
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, ⟨v, hu⟩, hu blank⟩
  · rintro ⟨u, ⟨w, hw⟩, hv⟩
    have e : v = w := prefix_eq v w (fun x => (hv x).symm.trans (hw blank x))
    exact ⟨u, e.symm ▸ hw⟩

/-- For homeomorphic templates, the output labels are regular as well. -/
theorem Rational.regular_results {F : Family} (h : Rational F)
    (f : Bits ≃ₜ Bits) (he : F blank = f) (b : Bool) : Reg (results F b) := by
  have hf := h.1
  rw [he] at hf
  rw [results_eq, he]
  exact (h.bounded.regular b).outputs f hf

#print axioms K2179.Transfer.rational_iff
#print axioms K2179.Transfer.Rational.substitute
#print axioms K2179.Transfer.Slots.closure
#print axioms K2179.Transfer.Slots.rational
#print axioms K2179.Transfer.Rational.stack
#print axioms K2179.Transfer.Slots.stacked
#print axioms K2179.Transfer.Rational.regular_results

end K2179.Transfer
