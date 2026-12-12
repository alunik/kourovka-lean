import K131.Row
import K131.Complete
import K131.Bounds
import K131.Scale
import K131.Greedy
import K131.Mode
import K131.Products
import K131.Seed

namespace K131
open Equiv

def Supply (j k : ℕ) : Prop :=
  ∀ q N : ℕ, ∃ (X : Type) (_ : Fintype X) (G : PG X) (a : X) (B : ℕ),
    N ≤ Fintype.card X ∧ 3 ≤ Fintype.card X ∧ Prim G ∧ Long (stab G a) (j+1) ∧
    rk (stab G a) ^ q ≤ Fintype.card X ∧ Rich G B ∧ Fintype.card X ≤ B ^ k

theorem W_moved {X : Type} [Fintype X] {H : PG X} (h : ∃ u, 1 < wt H u)
    {l : ℕ} (hl : 0 < l) : ∃ z, 1 < wt (W H (Fin l)) z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨g,hg,he⟩ := moved_iff.mp hu
  refine ⟨fun _ => u, moved_iff.mpr ⟨_, act_mem 1 (fun _ => hg), ?_⟩⟩
  exact fun hh => he (congrFun hh ⟨0,hl⟩)

theorem advance {j k : ℕ} (hk : 1 ≤ k) (prev : Supply j k) : Supply (j+1) (2*k) := by
  classical
  intro q N
  obtain ⟨s,hl⟩ : ∃ s : ℕ, s+1 = 8*k := ⟨8*k-1, by omega⟩
  obtain ⟨X,finX,G,a,B,hN,hn,hG,hrun,hr,hB,hcap⟩ :=
    prev (2*(s+1)) (N + (s+1)^(s+1) + (3*q+(s+1))^2)
  let H := stab G a
  have fixH (g : Perm X) (hg : g ∈ H) : g a = a := (mem_stab.mp hg).2
  obtain ⟨u,hu⟩ := large_exists H a
  have hmov : ∃ u, 1 < wt H u := long_move hrun
  have hau : 1 < wt H u := by
    obtain ⟨v,hv⟩ := hmov
    exact hv.trans_le (hu v)
  have hne : u ≠ a := by
    rintro rfl
    obtain ⟨g,hg,he⟩ := moved_iff.mp hau
    exact he (fixH g hg)
  let K := W G (Fin (s+1))
  let z := row a u s
  let A := W H (Fin (s+1))
  have hK : Prim K := prim_W hG a hmov (s+1) (Nat.succ_pos s)
  have he : stab K (fun _ => a) = A := stab_W G a _
  have hmove : ∃ v, 1 < wt A v := W_moved hmov (Nat.succ_pos s)
  obtain ⟨m,y,i,hy,hi,hyi,hmlo,hmhi⟩ := mode A z
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hn' : Fintype.card (Fin (s+1) → X) = Fintype.card X ^ (s+1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hn'] at hmlo hmhi
  obtain ⟨hm2,hrank⟩ := scale hn (by omega : (3*q+(s+1))^2 ≤ Fintype.card X)
    hr (max_weight H hu) hau (rk_W_inner H (s+1)) (row_lower H a u s)
    (row_upper H a u s fixH) hmlo hmhi
  let L := W K (Fin m)
  let b : Fin m → Fin (s+1) → X := fun _ _ => a
  have he' : stab L b = W A (Fin m) := by
    dsimp [L,b]
    rw [stab_W, he]
  have hn'' : Fintype.card (Fin m → Fin (s+1) → X) = (Fintype.card X ^ (s+1)) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, hn']
  have hsize : Fintype.card X ≤ Fintype.card (Fin m → Fin (s+1) → X) := by
    rw [hn'', ← pow_mul]
    exact Nat.le_self_pow (by positivity) _
  refine ⟨_,inferInstance,L,b,(B.choose (s+1)).choose m,?_,hn.trans hsize,?_,?_,?_,?_,?_⟩
  · exact le_trans (by omega : N ≤ Fintype.card X) hsize
  · apply prim_W hK (fun _ => a) _ m hm
    rw [he]
    exact hmove
  · rw [he',Long]
    obtain ⟨v,hv⟩ := W_moved hmove hm
    refine ⟨y, hv.trans_le (hy v), hy, ?_⟩
    exact lift_long H a fixH hrun z 0 (by simp [z,row]) (row_unique hne s) y i hi hyi
  · rw [he',hn'']
    exact (Nat.pow_le_pow_left (rk_W_outer A m) q).trans hrank
  · exact rich_W (rich_W hB (s+1) (Nat.succ_pos s)) m hm
  · rw [hn'', ← pow_mul]
    exact bases_bound _ _ _ _ _ hn hk hl (by omega) hm2 hcap

theorem supply_all (j : ℕ) : ∃ k, 1 ≤ k ∧ Supply j k := by
  induction j with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro q N
    obtain ⟨X,finX,G,a,hN,hn,hG,hL,hr,hB⟩ := seed q N
    exact ⟨X,finX,G,a,Fintype.card X,hN,hn,hG,hL,hr,hB,by simp⟩
  | succ j ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨2*k, by omega, advance hk h⟩

end K131
