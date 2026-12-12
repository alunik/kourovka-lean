import Caprace.Query

/-! A prescribed initial history, signed mark and two predictable endpoints. -/
noncomputable section
open scoped Classical

namespace Caprace.Spine
open Probe

variable {n R H t k l : ℕ} {σ : ℕ → Bool} {D E W W' : Forest n R}

structure Context (n R H : ℕ) (σ : ℕ → Bool) where
  initial : Forest n R
  limit : ℕ
  good : Finset (Forest n R)
  z : Signed (Alpha n H σ)
  top : z.1.val.height = H
  v : (i : ℕ) → Forest n R → Fin (width n σ i)
  target : (i : ℕ) → Forest n R → Fin (width n σ i)

namespace Context
variable (C : Context n R H σ)

abbrev real (W : Forest n R) := C.initial.splice H W

def port (f : (i : ℕ) → Forest n R → Fin (width n σ i)) (k : ℕ) (W : Forest n R) :
    Ray (width n σ) k :=
  fun i => f i.val ((C.real W).history (H+i.val))

abbrev model : Model (Forest n R) (Alpha n H σ) where
  width := width n σ
  law t W := act σ H (C.real W) t
  z := C.z
  pre := C.port C.v
  tgt := C.port C.target
  good t W := t ≤ C.limit ∧ ∃ D ∈ C.good, D.history (H+t) = (C.real W).history (H+t)

theorem port_history (f : (i : ℕ) → Forest n R → Fin (width n σ i))
    (h : W.history (H+k) = W'.history (H+k)) :
    C.port f k W = C.port f k W' := by
  funext i
  unfold port real
  rw [Forest.splice_history_eq _ _ (Forest.history_eq_of_le h (by omega : H+i.val ≤ H+k))]

theorem law_history (h : W.history (H+k) = W'.history (H+k)) :
    C.model.law k W = C.model.law k W' :=
  act_history (Forest.splice_history_eq _ _ h)

theorem out_history (h : W.history (H+k) = W'.history (H+k)) :
    C.model.out k W = C.model.out k W' := by
  have hp : C.model.pre k W = C.model.pre k W' := C.port_history _ h
  rw [Model.out,Model.out,C.law_history h,hp]

theorem trunc_out (W : Forest n R) (h : t ≤ k) :
    trunc h (C.model.out k W) = C.model.out t W :=
  trunc_post (C.real W) C.z h (C.model.pre k W)

theorem trunc_goal (b : Kind) (W : Forest n R) (h : t ≤ k) :
    trunc h (C.model.goal b k W) = C.model.goal b t W := by
  cases b
  · exact C.trunc_out W h
  · rfl
  · rfl

def markPos (t : ℕ) (W : Forest n R) :=
  pos (C.model.law t W) C.z (C.model.pre t W)

def mark (ht : H+t ≤ R) (W : Forest n R) : Address n R :=
  addr ht C.z.1 (C.markPos t W)

def probe (ht : H+t ≤ R) (W : Forest n R) (a : Word n H σ) (e : Signed (Alpha n H σ)) :=
  query (C.real W) ht (C.model.out t W) a e

def staleAt (U : Word n H σ) (l t i : ℕ) (W : Forest n R) : Prop :=
  ∃ (a : Word n H σ) (e : Signed (Alpha n H σ)) (b : Word n H σ) (s : ℕ) (ht : H+t ≤ R) (hs : H+s ≤ R), U = a ++ e::b ∧ a.length = i ∧
    l ≤ s ∧ s < t ∧ C.probe ht W a e = C.mark hs W

def stale (U : Word n H σ) (l t : ℕ) (W : Forest n R) : Prop :=
  ∃ i, C.staleAt U l t i W

def avoids (U : Word n H σ) (l k : ℕ) (W : Forest n R) : Prop :=
  ∀ t, l ≤ t → t < l+k → ¬ C.model.uses U t W

def silent (U : Word n H σ) (l k : ℕ) (W : Forest n R) : Prop :=
  ∀ t, l ≤ t → t < l+k → ¬ C.stale U l t W

def Earlier (j : ℕ) (P : Forest n R → Prop) : Prop :=
  ∀ W E, P W → W.history j = E.history j → P E

def RawReturn (N : ℕ) : Prop :=
  ∀ (U : Word n H σ), retRed C.z U → U.length ≤ N →
  ∀ (l k : ℕ), l+k ≤ C.limit → ∀ P, Earlier (H+l) P →
  uProb (fun W => P W ∧ C.model.event .ret U (l+k) W ∧ C.avoids U l k W ∧ C.silent U l k W)
    ≤ uProb P * (Rates.F (n+1) N * Rates.ρ (n+1)^k)

def RawStale (N : ℕ) : Prop :=
  ∀ (U : Word n H σ), U.length ≤ N →
  ∀ (l k : ℕ), l+k ≤ C.limit → ∀ P, Earlier (H+l) P →
  uProb (fun W => P W ∧ C.avoids U l k W ∧ C.stale U l (l+k) W)
    ≤ uProb P * ((N:ℝ) * (Rates.q (n+1))⁻¹^k)

def RawTarget : Prop :=
  ∀ (b : Kind), b ≠ .ret → ∀ (U : Word n H σ),
  ∀ (l k : ℕ), l+k ≤ C.limit → ∀ P, Earlier (H+l) P →
  uProb (fun W => P W ∧ C.model.event b U (l+k) W ∧ C.avoids U l k W)
    ≤ uProb P * ((Rates.q (n+1))⁻¹^k)

theorem markPos_history (h : W.history (H+t) = E.history (H+t)) :
    C.markPos t W = C.markPos t E := by
  have hp : C.model.pre t W = C.model.pre t E := C.port_history _ h
  rw [markPos,markPos,C.law_history h,hp]

theorem mark_history (ht : H+t ≤ R) (h : W.history (H+t) = E.history (H+t)) :
    C.mark ht W = C.mark ht E := by rw [mark,mark,C.markPos_history h]

theorem event_prev {b : Kind} {U : Word n H σ} (h : C.model.event b U k W) (ht : t ≤ k) :
    C.model.event b U t W := by
  obtain ⟨⟨hk,D,hD,he⟩,hp⟩ := h
  refine ⟨⟨ht.trans hk,D,hD,Forest.history_eq_of_le he (Nat.add_le_add_left ht H)⟩,?_⟩
  have hh := congrArg (trunc ht) hp
  rw [C.trunc_goal] at hh
  change trunc ht (readPerm (act σ H (C.real W) k) U (C.model.out k W)) = _ at hh
  rw [trunc_read,C.trunc_out] at hh
  exact hh

theorem goal_history (b : Kind) (h : W.history (H+t) = E.history (H+t)) :
    C.model.goal b t W = C.model.goal b t E := by
  cases b
  · exact C.out_history h
  · exact C.port_history _ h
  · exact C.port_history _ h

theorem event_past (b : Kind) (U : Word n H σ) (t : ℕ) :
    Earlier (H+t) (C.model.event b U t) := by
  rintro W E ⟨⟨ht,D,hD,he⟩,hp⟩ h
  refine ⟨⟨ht,D,hD,he.trans (Forest.splice_history_eq _ _ h)⟩,?_⟩
  rw [C.law_history h,C.out_history h,C.goal_history b h] at hp
  exact hp

theorem uses_past (U : Word n H σ) (t : ℕ) :
    Earlier (H+t) (C.model.uses U t) := by
  intro W E hu h
  have hp : C.model.pre t W = C.model.pre t E := C.port_history _ h
  rwa [Model.uses,← C.law_history h,← hp]

theorem stale_past (U : Word n H σ) (l t : ℕ) :
    Earlier (H+t) (C.stale U l t) := by
  rintro W E ⟨i,a,e,b,s,ht,hs,hu,hi,hls,hst,he⟩ h
  refine ⟨i,a,e,b,s,ht,hs,hu,hi,hls,hst,?_⟩
  have hs' := Forest.history_eq_of_le h (Nat.add_le_add_left hst.le H)
  have hq : C.probe ht W a e = C.probe ht E a e := by
    unfold probe query
    rw [C.out_history h,act_history (σ := σ) (Forest.splice_history_eq C.initial H h)]
  rw [← hq,← C.mark_history hs hs']
  exact he

theorem avoids_past (U : Word n H σ) (l k : ℕ) :
    Earlier (H+(l+k)) (C.avoids U l k) := by
  intro W E hu h t hlt ht huse
  exact hu t hlt ht (C.uses_past U t E W huse (Forest.history_eq_of_le h.symm (by omega)))

@[simp] theorem mark_height (ht : H+t ≤ R) (W : Forest n R) :
    (C.mark ht W).height = H+t := by rw [mark,addr_height,C.top]

@[simp] theorem probe_height (ht : H+t ≤ R) (W : Forest n R)
    (a : Word n H σ) (e : Signed (Alpha n H σ)) :
    (C.probe ht W a e).height = e.1.val.height+t := by rw [probe,query,addr_height]

def request (ht : H+t ≤ R) (W : Forest n R) : Request n R (width n σ t) where
  addr := C.mark ht W
  unused := if σ t = σ (t+1) then n else n+1
  coord := coord n (σ t) (σ (t+1))
  inv := C.z.2
  input := C.v t ((C.real W).history (H+t))

theorem request_history (ht : H+t ≤ R) (h : W.history (H+t) = E.history (H+t)) :
    C.request ht W = C.request ht E := by
  have hh : (C.real W).history (H+t) = (C.real E).history (H+t) :=
    Forest.splice_history_eq _ _ h
  rw [request,request,C.mark_history ht h,hh]

def plan (hR : H+(l+k) ≤ R) : Plan n R (H+l) (fun i => width n σ (l+i)) k where
  item i W := C.request (t := l+i.val) (by omega) W
  level i W := by simp [request,Nat.add_assoc]
  past i W E h := C.request_history _ (by simpa [Nat.add_assoc] using h)

theorem real_sparse (h : Forest.Sparse W E) : Forest.Sparse (C.real W) (C.real E) := by
  intro a b ha hb he
  apply h a b _ _ he
  · intro hw
    exact ha (by simp [real,Forest.splice,hw])
  · intro hw
    exact hb (by simp [real,Forest.splice,hw])

theorem out_digit (W : Forest n R) (i : Fin k) (hi : H+i.val ≤ R) :
    C.model.out k W i = (C.request hi W).answer (W (C.mark hi W)) := by
  have hm : (C.real W) (C.mark hi W) = W (C.mark hi W) :=
    Forest.splice_ge _ _ (by rw [C.mark_height]; omega)
  rw [←hm]
  exact post_digit (C.real W) C.z (C.model.pre k W) i hi

variable {hR : H+(l+k) ≤ R}
  {x x' : Ray (fun i => width n σ (l+i)) k}

theorem linked_digit (h : (C.plan hR).Linked W E x) (i : Fin k) :
    C.model.out (l+k) W (Fin.natAdd l i) = x i := by
  rw [C.out_digit _ _ (by simp; omega)]
  exact congrFun h.output_eq i

theorem linked_out (h : (C.plan hR).Linked W E x) :
    C.model.out (l+k) W = (Ray.split (width n σ) l k).symm (C.model.out l E,x) := by
  apply (Ray.split (width n σ) l k).eq_symm_apply.mpr
  apply Prod.ext
  · change trunc (Nat.le_add_right l k) (C.model.out (l+k) W) = C.model.out l E
    rw [C.trunc_out,C.out_history h.before]
  · exact funext (C.linked_digit h)

theorem current_use {U : Word n H σ} {a b : Word n H σ} {e : Signed (Alpha n H σ)}
    (hu : U = a ++ e::b) (ht : H+t ≤ R) (he : C.probe ht W a e = C.mark ht W) :
    C.model.uses U t W := by
  obtain ⟨h₁,h₂⟩ := addr_inj ht he
  exact ⟨a.length,a,b,e,hu,rfl,pos_eq _ _ _ _ _ h₁ h₂⟩

theorem linked_other (h : (C.plan hR).Linked W E x) (a : Address n R)
    (ha : ∀ i : Fin k, C.mark (t:=l+i.val) (by omega) W ≠ a) :
    C.real W a = C.real E a := by
  have hw := h.other a ha
  simp [real,Forest.splice,hw]

theorem clean_read {U : Word n H σ} (h : (C.plan hR).Linked W E x)
    (ha : C.avoids U l k W) (hs : C.silent U l k W) :
    readPerm (C.model.law (l+k) W) U (C.model.out (l+k) W) =
      readPerm (C.model.law (l+k) E) U (C.model.out (l+k) W) := by
  apply read_congr (D := C.real W) (E := C.real E) U (C.model.out (l+k) W) hR
  intro i hi a e b hu
  rw [C.trunc_out]
  apply C.linked_other h
  intro j he
  have hq : C.probe hi W a e = C.mark (t:=l+j.val) (by omega) W := he.symm
  have hh := congrArg Address.height hq
  rw [C.probe_height,C.mark_height] at hh
  have he' := e.1.property
  have hle : l+j.val ≤ i.val := by omega
  rcases hle.eq_or_lt with ht | ht
  · have hm : C.mark (t:=l+j.val) (by omega) W = C.mark hi W := by
      congr
    exact ha i.val (by omega) i.isLt (C.current_use hu hi (hq.trans hm))
  · exact hs i.val (by omega) i.isLt
      ⟨a.length,a,e,b,l+j.val,hi,by omega,hu,rfl,by omega,ht,hq⟩

end Context
end Caprace.Spine
