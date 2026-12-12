import K2180.GenericPlacement

/-! The direct connection from the bridge labels to ports on the enlarged
line. Every active input has a chart, even when the same variable appears
countably many times. No labels are needed on the complement. -/
noncomputable section
namespace K2180.Generic.Fibers
open Set History Ports
open scoped Classical

variable {I : Type} {d : ℕ} (L : Fibers I d)

def copyPorts (a : Fin d) (S : Set I) : Copies S I where
  input i := L.box i.val
  output i := L.box (L.act a i.val)
  place i := i.val
  ins := fun _ _ _ _ e => Subtype.ext (L.sep e)
  outs := fun _ _ _ _ e => Subtype.ext ((L.act a).injective (L.sep e))

def calls (a : Fin d) (S : Set I) (b : Letter d) : Set I :=
  {j | b.1 = a ∧ L.entry b j ∈ S}

def mark (a : Fin d) (S : Set I) (b : Fin d) (j : I) : ℤ :=
  if b = a ∧ j ∈ S then 1 else 0

def install (s : Tuple d) (a : Fin d) (S : Set I) (q : I → Line) : Tuple d :=
  replace s a (L.copyPorts a S) (fun _ => 1) q

lemma port_mask (a : Fin d) (S : Set I) (b : Letter d) :
    portSet (L.copyPorts a S) a b ⊆ L.D (L.calls a S) b := by
  rcases b with ⟨b,_|_⟩
  · rintro z ⟨h,hz⟩
    change b = a at h
    subst b
    obtain ⟨i,y,he⟩ : Recursion.Hit (L.copyPorts a S).output z := hz
    refine ⟨L.act a i.val,⟨rfl,?_⟩, y,he⟩
    change (L.act a).symm (L.act a i.val) ∈ S
    rw [Equiv.symm_apply_apply]
    exact i.property
  · rintro z ⟨h,hz⟩
    change b = a at h
    subst b
    obtain ⟨i,y,he⟩ : Recursion.Hit (L.copyPorts a S).input z := hz
    exact ⟨i.val,⟨rfl,i.property⟩,y,he⟩

variable {L} {s : Tuple d}

lemma Coherent.ports (h : L.Coherent s) (a : Fin d) (S : Set I) :
    Carries (L.copyPorts a S) (s a) (fun _ => 1) :=
  fun i y => h a i.val y

lemma Coherent.install_rewrite (h : L.Coherent s) (a : Fin d) (S : Set I)
    (q : I → Line) :
    L.install s a S q = L.twist s (Powers (mark a S) q) := by
  funext b
  ext z
  by_cases hz : Recursion.Hit L.box z
  · obtain ⟨j,y,rfl⟩ := hz
    rw [twist_pos h]
    by_cases hb : b = a
    · subst b
      rw [install,replace,Function.update_self]
      by_cases hj : j ∈ S
      · have he := ((h.ports a S).changed q) ⟨j,hj⟩ y
        simpa [copyPorts,Powers,mark,hj] using he
      · have hn : ¬ Recursion.Hit (L.copyPorts a S).input (L.box j y) := by
          rintro ⟨k,u,e⟩
          have eq : k.val = j := L.sep e
          exact hj (eq ▸ k.property)
        rw [(h.ports a S).off q hn,h a j y]
        simp [Powers,mark,hj]
    · rw [install,replace,Function.update_of_ne hb,h b j y]
      simp [Powers,mark,hb]
  · change L.install s a S q b z =
      s b (Recursion.paste L.sep (Powers (mark a S) q b) z)
    rw [Recursion.paste_off _ _ hz]
    by_cases hb : b = a
    · subst b
      rw [install,replace,Function.update_self]
      apply (h.ports a S).off q
      rintro ⟨i,y,he⟩
      exact hz ⟨i.val,y,he⟩
    · rw [install,replace,Function.update_of_ne hb]

lemma Coherent.install_change (h : L.Coherent s) (a : Fin d) (S : Set I) (q q' : I → Line) :
    L.install s a S q' = replace (L.install s a S q) a (L.copyPorts a S) q q' := by
  funext b
  by_cases hb : b = a
  · subst b
    simp only [install,replace,Function.update_self]
    exact ((h.ports a S).undo _ _).symm
  · simp only [install,replace,Function.update_of_ne hb]

lemma Coherent.install_carries (h : L.Coherent s) (a : Fin d) (S : Set I) (q : I → Line) :
    Carries (L.copyPorts a S) (L.install s a S q a) q := by
  rw [install,replace,Function.update_self]
  exact (h.ports a S).changed q

theorem Coherent.install_along (h : L.Coherent s) {w : Word d} {W : Set I} {a : Fin d}
    {S : Set I} {q expected : I → Line} {H : I → ℤ}
    (ha : L.Aligned w W (mark a S) q expected)
    (hd : ∀ b i, mark a S b i = H (L.act b i) - H i) :
    L.Along (L.install s a S q) w W H expected := by
  rw [h.install_rewrite]
  exact ha.along h hd

end K2180.Generic.Fibers

namespace K2180.Generic.Fibers
open Set History Ports
open scoped Classical
noncomputable section

variable {I : Type} {d : ℕ} {L : Fibers I d} {s : Tuple d} {a : Fin d} {S W : Set I}
  {actual actual' expected expected' : I → Line} {H : I → ℤ} {w : Word d}

lemma port_iff (b : Letter d) (j : I) (y : ℝ) :
    L.box j y ∈ portSet (L.copyPorts a S) a b ↔ j ∈ L.calls a S b := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨i,hi,u,e⟩ := L.port_mask a S b h
    exact (show i = j from L.sep e) ▸ hi
  · rcases b with ⟨b,_|_⟩
    · rintro ⟨he,hi⟩
      change b = a at he
      subst b
      change (L.act a).symm j ∈ S at hi
      refine ⟨rfl,?_⟩
      change Recursion.Hit (L.copyPorts a S).output _
      refine ⟨⟨(L.act a).symm j,hi⟩,y,?_⟩
      change L.box (L.act a ((L.act a).symm j)) y = _
      rw [Equiv.apply_symm_apply]
    · rintro ⟨he,hi⟩
      exact ⟨he,⟨⟨j,hi⟩,y,rfl⟩⟩

lemma marked_step (h : Carries (L.copyPorts a S) (s a) actual)
    (b : Letter d) (j : I) (hj : j ∈ L.calls a S b) (y : ℝ) :
    signed s b (L.box j y) =
      L.box (L.turn b j) (L.step (Powers (mark a S) actual) b j y) := by
  rcases b with ⟨b,_|_⟩
  · obtain ⟨he,hi⟩ := hj
    change b = a at he
    subst b
    change (L.act a).symm j ∈ S at hi
    have hh := h.inv ⟨(L.act a).symm j,hi⟩ y
    change (s a)⁻¹ (L.box (L.act a ((L.act a).symm j)) y) =
      L.box ((L.act a).symm j) ((actual ((L.act a).symm j))⁻¹ y) at hh
    rw [Equiv.apply_symm_apply] at hh
    change (s a)⁻¹ (L.box j y) =
      L.box ((L.act a).symm j) ((Powers (mark a S) actual a ((L.act a).symm j))⁻¹ y)
    simp [Powers,mark,hi]
    exact hh
  · obtain ⟨he,hi⟩ := hj
    change b = a at he
    subst b
    change j ∈ S at hi
    change s a (L.box j y) = L.box (L.act a j) (Powers (mark a S) actual a j y)
    simp [Powers,mark,hi]
    exact h ⟨j,hi⟩ y

/-- No pasting equation is assumed for the old tuple. Only the values on
the open copies and the old local trace are used in this update. -/
theorem Along.replaced (h : L.Along s w W H expected)
    (hc : Carries (L.copyPorts a S) (s a) actual)
    (ha : L.Aligned w W (mark a S) actual' expected')
    (hd : ∀ b i, mark a S b i = H (L.act b i) - H i) :
    L.Along (replace s a (L.copyPorts a S) actual actual') w W H expected' := by
  intro i hi b u v he y
  let j := L.walk v i
  by_cases hj : j ∈ L.calls a S b
  · have hh : Carries (L.copyPorts a S)
        (replace s a (L.copyPorts a S) actual actual' a) actual' := by
      rw [replace,Function.update_self]
      exact hc.changed _
    rw [marked_step hh b j hj,entry_step (expected := fun _ => expected' i) b j hd
      (ha i hi b u v he)]
  · have off := mt (port_iff (L := L) (a := a) (S := S) b j y).mp hj
    have hz : H (L.turn b j) - H j = 0 := by
      have hm : mark a S b.1 (L.entry b j) = 0 := ite_eq_right hj
      rw [hd] at hm
      rcases b with ⟨b,_|_⟩
      · change H (L.act b ((L.act b).symm j)) - H ((L.act b).symm j) = 0 at hm
        rw [Equiv.apply_symm_apply] at hm
        exact sub_eq_zero.mpr (sub_eq_zero.mp hm).symm
      · exact hm
    rw [replace_fixed hc actual' b _ off, h i hi b u v he, hz, zpow_zero, zpow_zero]

end
end K2180.Generic.Fibers
