import K49.Axis
import K49.Kernel
import K49.Action
noncomputable section
namespace K49
variable {G : Type} [Group G] {k : ℕ} {d : Data G k}

def Transport.next (t : Transport d) : Data (MulAut G) (2*k) where
  pos := Nat.mul_pos (by decide) d.pos
  lin := t.lin
  neg := t.neg
  lin_mul := t.lin_mul
  neg_mul := t.neg_mul
  onto := t.onto
  N := t.N
  n_iff _ := Iff.rfl
  v := t.v
  v_mul := t.v_mul
  v_onto := t.v_onto
  v_conj := fun g _ h => t.v_conj g h
  C := FixedN d
  c_iff := t.c_iff
  z := t.z
  z_mul := t.z_mul
  z_inj := t.z_inj
  z_conj := fun g _ h => t.z_conj g h
  span := t.span
  bound := t.bound
  axis := t.axis
  comm := by
    intro a b ha hb
    have hx := (t.spec ha).1
    have hy := (t.spec hb).1
    rw [t.comm_eq ha hb,t.z_inner (d.c_comm hx hy),d.comm hx hy,two_smul,← add_smul]
    unfold Transport.v
    congr 1
    push_cast
    ring

theorem step (d : Data G k) : Nonempty (Data (MulAut G) (2*k)) := by
  choose l hl using fun a : MulAut G => d.induced d a
  choose b hb using fun a : MulAut G => d.action a (l a) (hl a)
  let t : Transport d := ⟨l,b,fun a _ h => d.mapN d a h,fun a _ h => d.mapC d a h,hl,hb⟩
  exact ⟨t.next⟩
end K49
