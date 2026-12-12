import ProdMin.StrongBase

/-!
Assembling upper and lower blocks of walks, following the argument of
Rinot, *Complicated colorings*, Theorem 3.1. We also allow
an arbitrary finite set of forbidden lower points at each upper point.
-/
noncomputable section
namespace ProdMin.Strong
open Cardinal Order Set

/-- Raise a walk cutoff to clear the finitely many forbidden points below the
intermediate point. Forbidden points above it are harmless. -/
private lemma walkCut {A K : Type} [LinearOrder A] [Infinite K]
    (W : A → A → List A)
    (walk : ∀ d b, High K d → d < b →
      ∃ x < d, ∀ a, x < a → a < d → W a b = W d b ++ W a d)
    {d b : A} (hd : High K d) (hdb : d < b) (D : Finset A) :
    ∃ r < d, ∀ a, r < a → a < d → a ∉ D ∧ W a b = W d b ++ W a d := by
  obtain ⟨t, ht, hw⟩ := walk d b hd hdb
  let f : D → A := fun y => if y.val < d then y.val else t
  have hf (y : D) : f y < d := by
    dsimp [f]
    split
    · assumption
    · exact ht
  obtain ⟨z, hz, hbound⟩ := hd (range f) (mk_range_le.trans_lt finite_lt) (by
    rintro _ ⟨y, rfl⟩
    exact hf y)
  refine ⟨max t z, max_lt ht hz, fun a ha had => ⟨?_, hw a ((le_max_left _ _).trans_lt ha) had⟩⟩
  intro hmem
  have haz : a < z := by simpa [f, had] using hbound _ ⟨⟨a, hmem⟩, rfl⟩
  exact haz.not_ge ((le_max_right _ _).trans ha.le)

/-- All cross walks split at the same intermediate point. Upper walks have
a common tagged suffix in each block, and lower walks carry that block's tag.
The decomposition is required only for upper indices smaller than lower ones. -/
theorem assemble {A K : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    [Nonempty A] [NoMaxOrder A] [LinearOrder K] [WellFoundedLT K]
    [IsRegularCardinalOrder K] [Nonempty K] [NoMaxOrder K] [Infinite K]
    (h : #A = succ #K) (W : A → A → List A)
    (head : ∀ a b, a < b → ∃ L, W a b = b :: L)
    (walk : ∀ d b, High K d → d < b →
      ∃ x < d, ∀ a, x < a → a < d → W a b = W d b ++ W a d)
    (tag : A → K × A) (γ : A) (ht : ∀ i, Rich K {d | tag d = (i, γ)})
    {m : ℕ} (x : A → Fin m → A) (hx : ∀ a u, a < x a u) (D : A → Finset A) :
    ∃ (a b : K → A) (U V : K → Fin m → List (K × A)) (P : K → List (K × A)),
      (∀ i u, ∃ L, U i u = L ++ ((i, γ) :: P i)) ∧
      (∀ i u, (i, γ) ∈ V i u) ∧
      ∀ i j, i < j → ∀ u v, x (a j) u < x (b i) v ∧ x (a j) u ∉ D (x (b i) v) ∧
        (W (x (a j) u) (x (b i) v)).map tag = U i v ++ V j u := by
  have hk : #K < #A := by rw [h]; exact lt_succ _
  -- Press down the cutoff for walks through each upper block's tag.
  let Good (d c : A) := ∀ u a, c < a → a < d → W a (x d u) = W d (x d u) ++ W a d
  have hp (i : K) : ∃ c, ∀ r, ∃ b, tag b = (i, γ) ∧ High K b ∧ r < b ∧ Good b c := by
    apply press (ht i) Good
    intro d _ hd
    choose t ht' hw using fun u => walk d _ hd (hx d u)
    obtain ⟨c, hc, htc⟩ := hd.fn finite_lt t ht'
    exact ⟨c, hc, fun u a ha had => hw u a ((htc u).trans ha) had⟩
  choose cut hc using hp
  obtain ⟨ζ, hζ⟩ := boundFn hk cut
  -- Below ε there are cofinally many suitable points of every tag, each
  -- closed under taking blocks of x. Above ε the uniform cutoffs apply.
  choose g hg using fun a => boundFn (finite_lt.trans hk) (x a)
  choose δ htag hhigh hlt hlim using fun (r : A) (j : K) => (ht j).avoid g r
  choose big hbig using fun r => boundFn hk (δ r)
  obtain ⟨ε, _, hε, hζε, hlift⟩ := (rich_all hk).avoid big ζ
  choose b hbTag _ hbAbove hbWalk using fun i => hc i ε
  choose tail htail using fun i => head ε (b i) (hbAbove i)
  -- For lower block j we need the walks through ε only for i < j.
  choose q hq hqwalk using fun i v =>
    walkCut W walk hε ((hbAbove i).trans (hx (b i) v)) (D (x (b i) v))
  choose r hr hrq using fun i => hε.fn finite_lt (q i) (hq i)
  have prior (j : K) : ∃ z < ε, ∀ i, i < j → r i < z := by
    obtain ⟨z, hz, hh⟩ := hε.fn (mk_Iio_lt j (ord_cardinalMk (α := K)))
      (fun i : Iio j => r i) (fun i => hr i)
    exact ⟨z, hz, fun i hij => hh ⟨i, hij⟩⟩
  choose z hz hprior using prior
  -- Put a whole lower block above z j, sufficiently close to δ (z j) j
  -- that its walks from ε all pass through this point.
  have low (j : K) : ∃ a, ∀ u, z j < x a u ∧ x a u < ε ∧ (j, γ) ∈ (W (x a u) ε).map tag := by
    have hδε := (hbig (z j) j).trans (hlift _ (hz j))
    have hd := hhigh (z j) j
    obtain ⟨t, ht', hw⟩ := walk _ ε hd hδε
    obtain ⟨a, ha, hm⟩ := hd.fn finite_lt (fun _ : Unit => max t (z j))
      (fun _ => max_lt ht' (hlt (z j) j))
    refine ⟨a, fun u => ?_⟩
    have hxa := (hm ()).trans (hx a u)
    have hxd := (hg a u).trans (hlim (z j) j _ ha)
    refine ⟨(le_max_right _ _).trans_lt hxa, hxd.trans hδε, ?_⟩
    obtain ⟨L, hL⟩ := head _ _ hxd
    have htj : tag (δ (z j) j) = (j, γ) := htag (z j) j
    rw [hw _ ((le_max_left _ _).trans_lt hxa) hxd, hL, List.map_append, List.map_cons, htj]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  choose a ha using low
  refine ⟨a, b, (fun i v => (W ε (x (b i) v)).map tag),
    (fun j u => (W (x (a j) u) ε).map tag), (fun i => (tail i).map tag), ?_, ?_, ?_⟩
  · intro i u
    refine ⟨(W (b i) (x (b i) u)).map tag, ?_⟩
    dsimp only
    rw [hbWalk i u ε ((hζ i).trans hζε) (hbAbove i), htail i,
      List.map_append, List.map_cons, hbTag i]
  · exact fun i u => (ha i u).2.2
  · intro i j hij u v
    obtain ⟨hlo, hhi, _⟩ := ha j u
    obtain ⟨avoid, hsplit⟩ := hqwalk i v _ (((hrq i v).trans (hprior j i hij)).trans hlo) hhi
    exact ⟨hhi.trans ((hbAbove i).trans (hx _ _)), avoid, by rw [hsplit, List.map_append]⟩

end ProdMin.Strong
