import K2180.RecursionPatch

/-!
# A single access word reads site-dependent parameters

A site is an arbitrary index. Its input, output and target coordinates
can be increasing or reflected. Only the restrictions of the access
word to its prescribed input coordinates are used. The input and output
shifts and the transfer are independent of every terminal assignment.
-/
namespace K2180.Recursion.Access
open Set
noncomputable section
variable {ι : Type*} {I O Y : ι → Chart} {W U V C : Line} {q : ι → Line}

def Reads (W : Line) (I O : ι → Chart) (q : ι → Line) : Prop :=
  ∀ i x, W (I i x) = O i (q i x)

theorem Reads.hit (h : Reads W I O q) (x : ℝ) :
    Hit O (W x) ↔ Hit I x := by
  constructor
  · rintro ⟨i,y,hy⟩
    exact ⟨i,(q i).symm y,W.injective (by rw [h i,OrderIso.apply_symm_apply,hy])⟩
  · rintro ⟨i,y,rfl⟩
    exact ⟨i,_,(h i y).symm⟩

theorem Reads.conj (h : Reads W I O q) (hi : Separated I) (ho : Separated O)
    (S : ι → Line) :
    W * paste hi S * W⁻¹ = paste ho (fun i => q i * S i * (q i)⁻¹) := by
  ext x
  obtain ⟨y,rfl⟩ := W.surjective x
  change W (paste hi S (W.symm (W y))) = _
  rw [OrderIso.symm_apply_apply]
  by_cases hy : Hit I y
  · obtain ⟨i,t,rfl⟩ := hy
    rw [paste_on,h i,h i,paste_on]
    change O i (q i (S i t)) = O i (q i (S i ((q i).symm (q i t))))
    rw [OrderIso.symm_apply_apply]
  rw [paste_off hi S hy,paste_off ho _ (mt (h.hit y).mp hy)]

theorem paste_quot (hi : Separated I) (p r : ι → Line) :
    paste hi p * (paste hi r)⁻¹ = paste hi (fun i => p i * (r i)⁻¹) := by
  ext x
  obtain ⟨y,rfl⟩ := (paste hi r).surjective x
  change paste hi p ((paste hi r).symm (paste hi r y)) = _
  rw [OrderIso.symm_apply_apply]
  by_cases hy : Hit I y
  · obtain ⟨i,t,rfl⟩ := hy
    rw [paste_on,paste_on,paste_on]
    change I i (p i t) = I i (p i ((r i).symm (r i t)))
    rw [OrderIso.symm_apply_apply]
  rw [paste_off hi p hy,paste_off hi r hy,paste_off hi _ hy]

/-- The controller only has to send each target chart to its zeroth strip.
Every point outside these strips is handled by the global equation. -/
theorem transfer (ho : Separated O) (hy : Separated Y) (b : ι → Chart)
    (hc : ∀ i x, C (Y i x) = O i (b i x)) (p : ι → Line) :
    C⁻¹ * paste ho (fun i => (b i).put (p i)) * C = paste hy p := by
  ext x
  apply C.injective
  change C (C.symm (paste ho (fun i => (b i).put (p i)) (C x))) = _
  rw [OrderIso.apply_symm_apply]
  by_cases hx : Hit Y x
  · obtain ⟨i,y,rfl⟩ := hx
    rw [paste_on,hc,hc,paste_on,Chart.put_on]
  rw [paste_off hy p hx]
  by_cases h : Hit O (C x)
  · obtain ⟨i,t,ht⟩ := h
    have hb : t ∉ range (b i) := by
      rintro ⟨z,rfl⟩
      exact hx ⟨i,z,C.injective ((hc i z).trans ht)⟩
    rw [← ht,paste_on,Chart.put_off _ _ hb]
  exact paste_off ho _ h

def read {G : Type*} [Group G] (w u v c : G) : G :=
  c⁻¹ * (w * u * w⁻¹ * v⁻¹) * c

theorem map_read {G H : Type*} [Group G] [Group H] (φ : G →* H) (w u v c : G) :
    φ (read w u v c) = read (φ w) (φ u) (φ v) (φ c) := by
  simp only [read,map_mul,map_inv]

theorem read_quot (W W' U V C : Line) :
    read W' U V C * (read W U V C)⁻¹ =
      C⁻¹ * (W' * U * W'⁻¹ * (W * U * W⁻¹)⁻¹) * C := by
  unfold read
  group

variable {α β : ι → Type*} {A : ∀ i, Record (α i) (β i)}

/-- Plain terminal reads also work in the absence of full support control. -/
theorem terminal (h : ∀ i, (A i).Good)
    (hw : Reads W I O (fun i => (A i).q)) (j : ∀ i, β i) :
    Reads W (fun i => (I i).comp ((A i).f.t (j i)))
      (fun i => (O i).comp ((A i).f.t (j i))) (fun i => (A i).p (j i)) := by
  intro i x
  rw [Chart.comp_apply,hw i,(h i).stores.terminal,Chart.comp_apply]

theorem initial (hi : Separated I) (ho : Separated O) (hy : Separated Y)
    (f : ∀ i, Frame (α i) (β i)) (p : ∀ i, β i → Line)
    (hw : Reads W I O (fun i => (Record.start (f i) (p i)).q))
    (hc : ∀ i x, C (Y i x) = O i ((f i).b x)) :
    read W (paste hi (fun i => (f i).S)) (paste ho (fun i => (f i).S)) C =
      paste hy (fun i => (Record.start (f i) (p i)).M) := by
  unfold read
  rw [hw.conj hi ho,paste_quot]
  have e (i : ι) := ((Record.start_good (f i) (p i)).stores.extract).trans
    (Record.initial_read (f i) (p i))
  exact (congrArg (fun g : ι → Line => C⁻¹ * paste ho g * C) (funext e)).trans
    (transfer ho hy (fun i => (f i).b) hc _)

/-- The output shift cancels even if its lifted action away from its
prescribed charts is nontrivial. The current maps may also have
nontrivial accumulation fibers, both before and after the update. -/
theorem update (hi : Separated I) (ho : Separated O) (hy : Separated Y)
    (h : ∀ i, (A i).Good) (p' : ∀ i, β i → Line)
    (hw : Reads W I O (fun i => (A i).q)) {W' : Line}
    (hw' : Reads W' I O (fun i => ((A i).assign (p' i)).q))
    (hc : ∀ i x, C (Y i x) = O i ((A i).f.b x)) (V : Line) :
    let U := paste hi (fun i => (A i).f.S)
    read W' U V C * (read W U V C)⁻¹ =
      paste hy (fun i => ((A i).assign (p' i)).M * (A i).M⁻¹) := by
  dsimp only
  rw [read_quot,hw'.conj hi ho,hw.conj hi ho,paste_quot]
  have e (i : ι) :
      ((A i).assign (p' i)).q * (A i).f.S * ((A i).assign (p' i)).q⁻¹ *
      ((A i).q * (A i).f.S * (A i).q⁻¹)⁻¹ =
      (A i).f.b.put (((A i).assign (p' i)).M * (A i).M⁻¹) := by
    rw [← (h i).correspond (p' i),← (h i).stores.extract,
        ← ((h i).terminal_change (p' i)).stores.extract]
    unfold Record.assign
    dsimp only
    group
  exact (congrArg (fun g : ι → Line => C⁻¹ * paste ho g * C) (funext e)).trans
    (transfer ho hy (fun i => (A i).f.b) hc _)

/-- A fixed word works for all choices of the new terminals. -/
theorem words {G : Type*} [Group G] (φ : G →* Line) (w u v c : G)
    (hi : Separated I) (ho : Separated O) (hy : Separated Y)
    (f : ∀ i, Frame (α i) (β i)) (p : ∀ i, β i → Line)
    (hw : Reads (φ w) I O (fun i => (Record.start (f i) (p i)).q))
    (hu : φ u = paste hi (fun i => (f i).S))
    (hv : φ v = paste ho (fun i => (f i).S))
    (hc : ∀ i x, φ c (Y i x) = O i ((f i).b x)) :
    φ (read w u v c) = paste hy (fun i => (Record.start (f i) (p i)).M) := by
  rw [map_read,hu,hv]
  exact initial hi ho hy f p hw hc

#print axioms initial
#print axioms update
#print axioms terminal

end
end K2180.Recursion.Access
