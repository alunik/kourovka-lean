import K1537.Base
import K1537.MaxCent

/-! Hypercentrality by the centralizer argument of Bludov's Lemma 2.1.
All centralizers here are taken in the ambient group, even when we work
inside a locally nilpotent subgroup. -/

open Subgroup

namespace K1537
namespace HyperProof
variable {G : Type*} [Group G] {H A V : Subgroup G} {a x y g t : G}

private lemma br_one (x y : G) : br x y = 1 ↔ x * y = y * x := by
  rw [show br x y = (y * x)⁻¹ * (x * y) by simp [br, mul_assoc],
    inv_mul_eq_one, eq_comm]

private lemma br_inv (x y : G) : br x y = (br y x)⁻¹ := by
  simp [br, mul_assoc]

private lemma mem_cent {s : Set G} : x ∈ centralizer s ↔ ∀ z ∈ s, br z x = 1 := by
  simp only [mem_centralizer_iff, br_one]

private lemma br_mem (ha : a ∈ A) (hg : g ∈ A) : br a g ∈ A :=
  A.mul_mem (A.mul_mem (A.mul_mem (A.inv_mem ha) (A.inv_mem hg)) ha) hg

private def Stable (H A : Subgroup G) : Prop :=
  A ≤ H ∧ ∀ u ∈ A, ∀ v ∈ H, v⁻¹ * u * v ∈ A

private lemma Stable.step (hA : Stable H A) (ht : t ∈ A) (hg : g ∈ H) :
    br t g ∈ A := by
  rw [show br t g = t⁻¹ * (g⁻¹ * t * g) by simp [br, mul_assoc]]
  exact A.mul_mem (A.inv_mem ht) (hA.2 t ht g hg)

private lemma stable_self (H : Subgroup G) : Stable H H :=
  ⟨le_rfl, fun _ hu _ hv => H.mul_mem (H.mul_mem (H.inv_mem hv) hu) hv⟩

private def orb (H : Subgroup G) (a : G) : Set G := {u | ∃ z ∈ H, z⁻¹ * a * z = u}

private def env (H : Subgroup G) (a : G) : Subgroup G := closure (orb H a)

private lemma own (H : Subgroup G) (a : G) : a ∈ env H a :=
  subset_closure (show a ∈ orb H a from ⟨1, H.one_mem, by simp⟩)

private lemma env_le (hA : Stable H A) (ha : a ∈ A) : env H a ≤ A := by
  apply (closure_le _).mpr
  rintro _ ⟨z, hz, rfl⟩
  exact hA.2 a ha z hz

private lemma env_stable (ha : a ∈ H) : Stable H (env H a) := by
  refine ⟨env_le (stable_self H) ha, ?_⟩
  intro u hu v hv
  have horb : ∀ r ∈ H, ∀ w ∈ orb H a, r⁻¹ * w * r ∈ orb H a := by
    rintro r hr _ ⟨z, hz, rfl⟩
    exact ⟨z * r, H.mul_mem hz hr, by simp [mul_assoc]⟩
  have hn : v ∈ normalizer (orb H a) := by
    rw [mem_set_normalizer_iff'']
    intro w
    refine ⟨horb v hv w, fun hw => ?_⟩
    simpa [mul_assoc] using horb v⁻¹ (H.inv_mem hv) _ hw
  exact (mem_normalizer_iff''.mp (normalizer_le_normalizer_closure _ hn) u).mp hu

private lemma stable_inf_cent (hV : Stable H V) (hA : Stable H A) :
    Stable H (V ⊓ cent A) := by
  refine ⟨inf_le_left.trans hV.1, ?_⟩
  rintro u ⟨hu, hc⟩ v hv
  refine ⟨hV.2 u hu v hv, mem_centralizer_iff.mpr ?_⟩
  intro z hz
  have hz' : v * z * v⁻¹ ∈ A := by
    simpa using hA.2 z hz v⁻¹ (H.inv_mem hv)
  calc
    z * (v⁻¹ * u * v) = v⁻¹ * ((v * z * v⁻¹) * u) * v := by simp [mul_assoc]
    _ = v⁻¹ * (u * (v * z * v⁻¹)) * v := by rw [mem_centralizer_iff.mp hc _ hz']
    _ = _ := by simp [mul_assoc]

/- The commutators [t,g] generate an H-invariant subgroup. The
following form avoids constructing that subgroup explicitly. -/
private lemma br_cent_env
    (hc : ∀ r ∈ H, br t r ∈ centralizer ({y} : Set G)) (hg : g ∈ H) :
    br t g ∈ cent (env H y) := by
  change br t g ∈ centralizer (closure (orb H y) : Set G)
  rw [centralizer_closure, mem_centralizer_iff]
  rintro _ ⟨h, hh, rfl⟩
  have h1 : h * br t g * h⁻¹ ∈ centralizer ({y} : Set G) := by
    rw [show h * br t g * h⁻¹ = (br t h⁻¹)⁻¹ * br t (g * h⁻¹) by simp [br, mul_assoc]]
    exact mul_mem (inv_mem (hc _ (H.inv_mem hh))) (hc _ (H.mul_mem hg (H.inv_mem hh)))
  calc
    h⁻¹ * y * h * br t g = h⁻¹ * (y * (h * br t g * h⁻¹)) * h := by simp [mul_assoc]
    _ = h⁻¹ * (h * br t g * h⁻¹ * y) * h := by
      rw [mem_centralizer_iff.mp h1 y rfl]
    _ = _ := by simp [mul_assoc]

private lemma cov (hA : Stable H A) (ht : t ∈ A) (hg : g ∈ H) (hy : y ∈ H)
    (hc : br y g ∈ cent A) : br (g⁻¹ * t * g) y = g⁻¹ * br t y * g := by
  have hh := hA.2 t ht (g * y) (H.mul_mem hg hy)
  have h1 := mem_centralizer_iff.mp hc _ hh
  calc
    br (g⁻¹ * t * g) y =
        (g⁻¹ * t * g)⁻¹ * (br y g)⁻¹ * (br y g * ((g * y)⁻¹ * t * (g * y))) := by
      simp [br, mul_assoc]
    _ = (g⁻¹ * t * g)⁻¹ * (br y g)⁻¹ * ((g * y)⁻¹ * t * (g * y) * br y g) := by
      rw [h1]
    _ = _ := by simp [br, mul_assoc]

private lemma equiv_br (hA : Stable H A) (ht : t ∈ A) (hg : g ∈ H) (hy : y ∈ H)
    (hc : br y g ∈ cent A) (hc' : br y t ∈ cent A) :
    br (br t g) y = br (br t y) g := by
  have ht' : br t y ∈ cent A := by rw [br_inv]; exact inv_mem hc'
  have hcomm := mem_centralizer_iff.mp ht' _ (hA.step ht hg)
  calc
    br (br t g) y = (br t y * br t g)⁻¹ * br t g * br (g⁻¹ * t * g) y := by
      simp [br, mul_assoc]
    _ = (br t g * br t y)⁻¹ * br t g * br (g⁻¹ * t * g) y := by rw [hcomm]
    _ = _ := by rw [cov hA ht hg hy hc]; simp [br, mul_assoc]

/- Follow commutators inside a nilpotent overgroup. The auxiliaries
P and s need no closure properties other than the displayed step. -/
private lemma last_outside {M J : Subgroup G} {s : Set G} (P : G → Prop)
    (hn : Group.IsNilpotent M) (hs : s ⊆ M) (ha : a ∈ M) (haP : P a) (haJ : a ∉ J)
    (step : ∀ v, P v → ∀ z ∈ s, P (br v z)) :
    ∃ t, P t ∧ t ∉ J ∧ ∀ z ∈ s, br t z ∈ J := by
  by_contra h
  have build : ∀ n, ∃ t ∈ M.lowerCentralSeries n, P t ∧ t ∉ J := by
    intro n
    induction n with
    | zero => exact ⟨a, ha, haP, haJ⟩
    | succ n ih =>
      obtain ⟨v, hv, hvP, hvJ⟩ := ih
      have hex : ∃ z ∈ s, br v z ∉ J := by
        by_contra hno
        exact h ⟨v, hvP, hvJ, fun z hz => by
          by_contra hbad
          exact hno ⟨z, hz, hbad⟩⟩
      obtain ⟨z, hz, hbr⟩ := hex
      refine ⟨br v z, ?_, step _ hvP z hz, hbr⟩
      rw [lowerCentralSeries_succ]
      simpa only [commutatorElement_def, inv_inv, br] using
        commutator_mem_commutator ((M.lowerCentralSeries n).inv_mem hv) (M.inv_mem (hs hz))
  obtain ⟨n, hn'⟩ := (isNilpotent_iff_lowerCentralSeries M).mp hn
  obtain ⟨v, hv, _, hvJ⟩ := build n
  rw [hn', mem_bot] at hv
  exact hvJ (hv ▸ J.one_mem)

private lemma detector (mc : MC G) (H : Subgroup G) :
    ∃ s : Set G, s.Finite ∧ s ⊆ H ∧ centralizer s ≤ cent H := by
  let F : Set (Subgroup G) :=
    {K | ∃ u : Set G, u.Finite ∧ u ⊆ H ∧ K = centralizer u}
  have hne : F.Nonempty := ⟨_, ∅, Set.finite_empty, Set.empty_subset _, rfl⟩
  obtain ⟨_, ⟨s, hs, hsH, rfl⟩, hmin⟩ := mc F hne (by
    rintro _ ⟨u, _, _, rfl⟩
    exact ⟨u, rfl⟩)
  refine ⟨s, hs, hsH, ?_⟩
  intro z hz
  apply mem_centralizer_iff.mpr
  intro w hw
  have hi : centralizer (insert w s) ∈ F :=
    ⟨_, hs.insert w, Set.insert_subset hw hsH, rfl⟩
  have hz' := hmin _ hi (centralizer_le (Set.subset_insert w s)) hz
  exact mem_centralizer_iff.mp hz' w (Set.mem_insert _ _)

private def ys (V A : Subgroup G) (s : Set G) : Set G :=
  {v | v ∈ V ∧ ∀ l ∈ closure s, br v l ∈ cent A}

private lemma ys_out {s : Set G} (h : LN H) (hV : Stable H V) (hVK : ¬ V ≤ cent A)
    (hs : s.Finite) (hsH : s ⊆ H) : ∃ v ∈ ys V A s, v ∉ cent A := by
  obtain ⟨v, hv, hvA⟩ := Set.not_subset.mp (show ¬ (V : Set G) ⊆ cent A from hVK)
  have hs' : (closure s : Set G) ⊆ closure (insert v s) :=
    closure_mono (Set.subset_insert _ _)
  have hv' : v ∈ closure (insert v s) := subset_closure (Set.mem_insert _ _)
  have hL := (closure_le H).mpr hsH
  obtain ⟨w, hw, hwA, hwL⟩ := last_outside (fun z => z ∈ V)
    (h _ (hs.insert v) (Set.insert_subset (hV.1 hv) hsH)) hs' hv' hv hvA
    (fun _ hu _ hz => hV.step hu (hL hz))
  exact ⟨w, ⟨hw, hwL⟩, hwA⟩

private lemma ys_le {U : Subgroup G} {r s : Set G} (hU : U ≤ V) (hs : s ⊆ r) :
    ys U A r ⊆ ys V A s :=
  fun _ hv => ⟨hU hv.1, fun l hl => hv.2 l (closure_mono hs hl)⟩

private lemma best_ys (mc : MC G) (h : LN H) (hA : Stable H A) (hK : ¬ H ≤ cent A) :
    ∃ (V : Subgroup G) (s : Set G) (a : G), Stable H V ∧ (¬ V ≤ cent A) ∧
      s.Finite ∧ s ⊆ H ∧ centralizer s ≤ cent H ∧
      a ∈ A ∧ a ∈ closure s ∧ a ∉ centralizer (ys V A s) ∧
      ∀ (U : Subgroup G) (r : Set G), Stable H U → (¬ U ≤ cent A) →
        U ≤ V → r.Finite → r ⊆ H → s ⊆ r → centralizer (ys U A r) ≤ centralizer (ys V A s) := by
  let F : Set (Subgroup G) := {K | ∃ (V : Subgroup G) (s : Set G),
    Stable H V ∧ (¬ V ≤ cent A) ∧ s.Finite ∧ s ⊆ H ∧ K = centralizer (ys V A s)}
  have hne : F.Nonempty :=
    ⟨_, H, ∅, stable_self H, hK, Set.finite_empty, Set.empty_subset _, rfl⟩
  obtain ⟨_, ⟨V, s, hv, hvk, hs, hsH, rfl⟩, hm⟩ := maxCent mc F hne (by
    rintro _ ⟨W, r, _, _, _, _, rfl⟩
    exact ⟨_, rfl⟩)
  obtain ⟨v, hyv, hvn⟩ := ys_out h hv hvk hs hsH
  obtain ⟨a, ha, han⟩ : ∃ a ∈ A, a * v ≠ v * a := by
    by_contra he
    apply hvn
    exact mem_centralizer_iff.mpr fun a ha => by
      by_contra hne'
      exact he ⟨a, ha, hne'⟩
  obtain ⟨d, hd, hdH, hdC⟩ := detector mc H
  let b := insert a (d ∪ s)
  have hb : b.Finite := (hd.union hs).insert _
  have hs' : s ⊆ b := Set.Subset.trans Set.subset_union_right (Set.subset_insert _ _)
  have hbH : b ⊆ H := Set.insert_subset (hA.1 ha) (Set.union_subset hdH hsH)
  have best : ∀ (U : Subgroup G) (r : Set G), Stable H U → (¬ U ≤ cent A) →
      U ≤ V → r.Finite → r ⊆ H → s ⊆ r → centralizer (ys U A r) ≤ centralizer (ys V A s) :=
    fun U r hu huK huV hr hrH hsr =>
      hm _ ⟨U, r, hu, huK, hr, hrH, rfl⟩ (centralizer_le (ys_le huV hsr))
  refine ⟨V, b, a, hv, hvk, hb, hbH, ?_, ha, subset_closure (Set.mem_insert _ _), ?_, ?_⟩
  · exact (centralizer_le (show d ⊆ b from
      Set.Subset.trans Set.subset_union_left (Set.subset_insert _ _))).trans hdC
  · intro h1
    have h2 := best V b hv hvk le_rfl hb hbH hs' h1
    exact han (mem_centralizer_iff.mp h2 v hyv).symm
  · intro U r hu huK huV hr hrH hbr
    exact (best U r hu huK huV hr hrH (hs'.trans hbr)).trans
      (centralizer_le (ys_le le_rfl hs'))

/- The two uses of equivariance below swap the roles of t and y.
First enlarge s by one element at a time, then shrink V. -/
private lemma finds (mc : MC G) (h : LN H) (hA : Stable H A) (hK : ¬ H ≤ cent A) :
    ∃ y ∈ H, y ∉ cent A ∧ ∀ g ∈ H, br y g ∈ cent A := by
  obtain ⟨V, s, a, hv, hvk, hs, hsH, hd, ha, hal, han, hm⟩ := best_ys mc h hA hK
  have hL := (closure_le H).mpr hsH
  obtain ⟨t, ⟨htA, htL⟩, htC, hts⟩ := last_outside (s := (closure s : Set G))
    (fun u => u ∈ A ∧ u ∈ closure s) (h _ hs hsH) (fun _ hx => hx) hal ⟨ha, hal⟩ han
    (fun _ hu _ hz => ⟨hA.step hu.1 (hL hz), br_mem hu.2 hz⟩)
  have ht := hA.1 htA
  have hty : ∀ y ∈ ys V A s, br t y ∈ cent H := by
    intro y hy
    apply hd
    apply mem_cent.mpr
    intro l hl
    have hl' : l ∈ closure s := subset_closure hl
    rw [br_inv, ← equiv_br hA htA (hL hl') (hv.1 hy.1) (hy.2 l hl') (hy.2 t htL)]
    have hc := mem_centralizer_iff.mp (hts l hl') y hy
    rw [(br_one _ _).mpr hc.symm, inv_one]
  have htg : ∀ g ∈ H, br t g ∈ centralizer (ys V A s) := by
    intro g hg
    let r := insert g s
    have hsr : s ⊆ r := Set.subset_insert _ _
    apply hm V r hv hvk le_rfl (hs.insert g) (Set.insert_subset hg hsH) hsr
    apply mem_cent.mpr
    intro y hy
    have hy0 : y ∈ ys V A s := ys_le le_rfl hsr hy
    have hg' : g ∈ closure r := subset_closure (Set.mem_insert _ _)
    have ht' : t ∈ closure r := closure_mono hsr htL
    rw [br_inv, equiv_br hA htA hg (hv.1 hy.1) (hy.2 g hg') (hy.2 t ht')]
    have hc := mem_centralizer_iff.mp (hty y hy0) g hg
    rw [(br_one _ _).mpr hc.symm, inv_one]
  obtain ⟨y, hy, hyn⟩ := ys_out h hv hvk hs hsH
  have hyH := hv.1 hy.1
  refine ⟨y, hyH, hyn, ?_⟩
  have htpy : ∀ r ∈ H, br t r ∈ cent (env H y) := fun _ hr =>
    br_cent_env (fun u hu => centralizer_le (Set.singleton_subset_iff.mpr hy) (htg u hu)) hr
  have hp : ∀ r ∈ H, br y r ∈ centralizer ({t} : Set G) := by
    intro r hr
    rw [mem_centralizer_singleton_iff, ← br_one,
      equiv_br (env_stable hyH) (own H y) hr ht (htpy _ hr) (htpy _ hyH)]
    have hc : br y t ∈ cent H := by
      rw [br_inv]
      exact (cent H).inv_mem (hty y hy)
    exact (br_one _ _).mpr (mem_centralizer_iff.mp hc _ hr).symm
  let U := V ⊓ cent (env H t)
  have hu : Stable H U := stable_inf_cent hv (env_stable ht)
  have huk : U ≤ cent A := by
    by_contra hno
    apply htC
    apply hm U s hu hno inf_le_left hs hsH (fun _ hx => hx)
    apply mem_centralizer_iff.mpr
    intro u hu'
    exact (mem_centralizer_iff.mp hu'.1.2 t (own H t)).symm
  exact fun g hg => huk ⟨hv.step hy.1 hg, br_cent_env hp hg⟩

/- A live set is a set of nonidentity elements from which the process
of taking nontrivial successive commutators can always continue. -/
private def Live (H : Subgroup G) (U : Set G) : Prop :=
  U ⊆ H ∧ 1 ∉ U ∧ ∀ u ∈ U, ∃ g ∈ H, br u g ∈ U

private def bad (H : Subgroup G) : Set G := {u | ∃ U, Live H U ∧ u ∈ U}

private lemma live_bad (H : Subgroup G) : Live H (bad H) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨U, hU, hu⟩
    exact hU.1 hu
  · rintro ⟨U, hU, hu⟩
    exact hU.2.1 hu
  · rintro u ⟨U, hU, hu⟩
    obtain ⟨g, hg, hb⟩ := hU.2.2 _ hu
    exact ⟨g, hg, U, hU, hb⟩

private lemma no_bad (mc : MC G) (h : LN H) : ¬ (bad H).Nonempty := by
  intro hn
  have hb := live_bad H
  let F := (fun u => cent (env H u)) '' bad H
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := maxCent mc F (hn.image _) (by
    rintro _ ⟨u, _, rfl⟩
    exact ⟨_, rfl⟩)
  have haH := hb.1 ha
  let A := env H a
  have hA : Stable H A := env_stable haH
  have hk : ¬ H ≤ cent A := by
    intro hk
    obtain ⟨g, hg, hbg⟩ := hb.2.2 _ ha
    have h1 := mem_cent.mp (hk hg) a (own H a)
    exact hb.2.1 (h1 ▸ hbg)
  obtain ⟨y, hy, hyn, hyg⟩ := finds mc h hA hk
  let U := {z | ∃ u ∈ bad H, u ∈ A ∧ br u y = z}
  have hU : Live H U := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, _, rfl⟩
      exact br_mem (hb.1 hu) hy
    · rintro ⟨u, hu, huA, hu1⟩
      apply hyn
      apply hm (cent (env H u)) ⟨u, hu, rfl⟩ (cent_rev (env_le hA huA))
      change y ∈ centralizer (closure (orb H u) : Set G)
      rw [centralizer_closure, mem_cent]
      rintro _ ⟨g, hg, rfl⟩
      rw [cov hA huA hg hy (hyg g hg), hu1]
      simp
    · rintro _ ⟨u, hu, huA, rfl⟩
      obtain ⟨g, hg, hbg⟩ := hb.2.2 _ hu
      exact ⟨g, hg, br u g, hbg, hA.step huA hg,
        equiv_br hA huA hg hy (hyg g hg) (hyg u (hb.1 hu))⟩
  let M : Set G := insert a {y}
  have hmH : M ⊆ H := Set.insert_subset haH (Set.singleton_subset_iff.mpr hy)
  have ham : a ∈ closure M := subset_closure (Set.mem_insert _ _)
  have hys : ({y} : Set G) ⊆ closure M :=
    Set.Subset.trans (Set.subset_insert _ _) subset_closure
  have hbot : a ∉ (⊥ : Subgroup G) := fun he => hb.2.1 ((mem_bot.mp he) ▸ ha)
  obtain ⟨z, hz, _, hzfinal⟩ := last_outside (fun t => t ∈ bad H ∧ t ∈ A)
    (h M ((Set.finite_singleton y).insert a) hmH) hys ham ⟨ha, own H a⟩ hbot (by
      intro u hu g hg
      obtain rfl : g = y := hg
      exact ⟨⟨U, hU, u, hu.1, hu.2, rfl⟩, hA.step hu.2 hy⟩)
  have h1 : br z y = 1 := mem_bot.mp (hzfinal y rfl)
  exact hU.2.1 ⟨z, hz.1, hz.2, h1⟩

end HyperProof

open HyperProof

theorem ln_hyper {G : Type*} [Group G] (mc : MC G) (H : Subgroup G) (h : LN H) : Hyper H := by
  intro J hj
  have hex : ∃ x ∈ H, x ∉ J ∧ ∀ g ∈ H, br x g ∈ J := by
    by_contra hno
    let U := (H : Set G) \ (J : Set G)
    have hu : Live H U := by
      refine ⟨fun _ hx => hx.1, fun h1 => h1.2 J.one_mem, ?_⟩
      intro u hu
      by_contra failed
      apply hno
      refine ⟨u, hu.1, hu.2, ?_⟩
      intro g hg
      by_contra hg'
      exact failed ⟨g, hg, br_mem hu.1 hg, hg'⟩
    obtain ⟨x, hx, hxJ⟩ := Set.not_subset.mp (show ¬ (H : Set G) ⊆ J from hj.not_ge)
    exact no_bad mc h ⟨x, U, hu, hx, hxJ⟩
  obtain ⟨x, hx, hxJ, hb⟩ := hex
  refine ⟨x, hx, hxJ, ?_, hb⟩
  apply mem_normalizer_iff.mpr
  intro u
  constructor
  · intro hu
    rw [show x * u * x⁻¹ = u * br x (u * x⁻¹) by simp [br, mul_assoc]]
    exact J.mul_mem hu (hb _ (H.mul_mem (hj.le hu) (H.inv_mem hx)))
  · intro hu
    have h' := J.mul_mem hu (J.inv_mem (hb _ (hj.le hu)))
    rwa [show x * u * x⁻¹ * (br x (x * u * x⁻¹))⁻¹ = u by simp [br, mul_assoc]] at h'

end K1537
