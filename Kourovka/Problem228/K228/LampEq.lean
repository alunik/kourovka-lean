import K228.LampRays
import K228.EvalCore
import K228.WordBase

noncomputable section
namespace K228.Lamp

variable {X : Type*} [AddCommGroup X] [LinearOrder X]
variable {G : Type*} [Group G] [LinearOrder G] {C : Sys G}

open Word Eval

/-- Pure translation and a family of lamps carried by group tails. -/
def push (b : X) : Eval X (Word C) := ⟨b, fun _ => 1⟩
def place (h : X → G) : Eval X (Word C) := ⟨0, fun z => tail (h z)⟩

/-- The evaluated product of two conjugates with translation parameter v. -/
def pair (l : X ≃+o X) (v : X) (x : G) : Eval X (Word C) :=
  delta (tail x) * push (l v) * delta (tail x) * push ((l*l) (-v))

theorem pair_b (l : X ≃+o X) (v : X) (x : G) :
    (pair (C := C) l v x).b = l v - (l*l) v := by
  simp [pair, push, sub_eq_add_neg]

theorem pair_f (l : X ≃+o X) (v : X) (x : G) (z : X) :
    (pair (C := C) l v x).f z =
    tail ((if z = 0 then x else 1) * (if z = l v then x else 1)) := by
  simp only [pair, mul_f, mul_b, delta_b, delta_f, push, zero_add,
    sub_eq_zero, tail_mul, apply_ite Word.tail, tail_one, mul_one]

/-- The affine displacement supplies increasing rays in opposite time directions. -/
theorem transport [IsOrderedAddMonoid X] (l : X ≃+o X) (v : X)
    (hv : v < l v) (x y : G) :
    ∃ h : X → G, Set.IsWF {z | h z ≠ 1} ∧
      place h * pair (C := C) l v x =
        pair l v y * reindex (l*l) (place h) := by
  let b := l v - (l*l) v
  let T := (l*l).toOrderIso.trans (OrderIso.addRight b)
  have hT (z : X) : T z = (l*l) z + b := rfl
  have hI (z : X) : T.symm z = (l*l).symm (z - b) := by
    change (l*l).symm (z + -b) = _
    rw [sub_eq_add_neg]
  have h0 : T 0 < 0 := by
    rw [hT, map_zero, zero_add]
    exact sub_neg.mpr (l.strictMono hv)
  have hp : l v < T (l v) := by
    rw [hT]
    have hm := add_lt_add_left ((l*l).strictMono hv) b
    have he : (l*l) v + b = l v := by
      dsimp [b]
      rw [add_comm, sub_add_cancel]
    exact he ▸ hm
  obtain ⟨h, hw, eh⟩ := lampRays T (l v) h0 hp x y
  refine ⟨h, hw, ?_⟩
  apply Eval.ext
  · simp [place, pair_b]
  · funext z
    rw [mul_f, mul_f, pair_f, pair_f, pair_b, reindex_f]
    change tail (h z) * _ = _ * tail (h ((l*l).symm (z - b)))
    rw [show (place (C := C) h).b = 0 from rfl, sub_zero, ← hI, ← tail_mul,
      ← tail_mul, eh]

end K228.Lamp
