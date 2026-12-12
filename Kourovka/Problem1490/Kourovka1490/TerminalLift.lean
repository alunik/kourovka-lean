import Kourovka1490.TerminalAction
import Kourovka1490.TailPowerGroup

/-! # Transport of the class-two power identity into the graded Lie algebra -/

namespace Kourovka1490.Terminal

open Kourovka1489 Kourovka1489.Graded Diamond
open scoped commutatorElement

variable {G : Type*} [Group G] {p i a r : ℕ} {x y z : G}

lemma red_nat (hx : x ∈ gamma G i) (p n : ℕ) :
    reduce G p (symb ((gamma G i).pow_mem hx n)) = n • reduce G p (symb hx) := by
  induction n with
  | zero =>
    have h : x^0 ∈ gamma G (i+1) := by rw [pow_zero]; exact (gamma G _).one_mem
    rw [(symb_eq_zero ((gamma G i).pow_mem hx 0)).mpr h,map_zero,zero_smul]
  | succ n ih =>
    have e := symb_congr ((gamma G i).pow_mem hx (n+1))
      ((gamma G i).mul_mem ((gamma G i).pow_mem hx n) hx) rfl (pow_succ x n)
    rw [e,symb_mul ((gamma G i).pow_mem hx n) hx,map_add,ih,succ_nsmul]

lemma red_scalar [Fact p.Prime] (hx : x ∈ gamma G i) (c : ZMod p) :
    reduce G p (symb ((gamma G i).pow_mem hx c.val)) = c • reduce G p (symb hx) := by
  rw [red_nat,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]

lemma red_three [Fact p.Prime] (he : Elementary G p i)
    (hx : x ∈ gamma G i) (hy : y ∈ gamma G i) (hz : z ∈ gamma G i) (b c d : ZMod p) :
    b • reduce G p (symb hx) + c • reduce G p (symb hy) + d • reduce G p (symb hz) = 0 ↔
    x^b.val*y^c.val*z^d.val ∈ gamma G (i+1) := by
  have hx' := (gamma G i).pow_mem hx b.val
  have hy' := (gamma G i).pow_mem hy c.val
  have hz' := (gamma G i).pow_mem hz d.val
  rw [← symb_zero ((gamma G i).mul_mem ((gamma G i).mul_mem hx' hy') hz') he,
    symb_mul ((gamma G i).mul_mem hx' hy') hz',symb_mul hx' hy',map_add,map_add,
    red_scalar hx b,red_scalar hy c,red_scalar hz d]

lemma red_chain (hx : x ∈ gamma G 0) (hy : y ∈ gamma G a) (p n : ℕ) :
    E (reduce G p (symb hx)) (reduce G p (symb hy)) n =
      reduce G p (symb (TailPower.chain_mem hy x n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [E_step,ih,reduce_lie]
    exact congrArg (reduce G p) (lie_symb (TailPower.chain_mem hy x n) hx)

variable [Finite G] [Fact p.Prime]

lemma sum_transport {L : Type*} [AddCommGroup L] [Module (ZMod p) L]
    {u v w u' v' w' : L} (b c d : ZMod p)
    (h : u = u') (h' : v = v') (h'' : w = w') :
    b • u + c • v + d • w = b • u' + c • v' + d • w' := by
  rw [h, h', h'']

lemma one_output {g : G} (h : g ∈ gamma G a) (x : G) (n : ℕ) :
    E (first p x).val (reduce G p (symb h)) n =
      reduce G p (symb (TailPower.chain_mem h x n)) :=
  red_chain (show x ∈ gamma G 0 from Subgroup.mem_top x) h p n


set_option maxHeartbeats 300000
lemma transport_iff {g : G} (h : g ∈ gamma G a) (b c d : ZMod p)
    {w X Y Z : ModLie G p} (hw : reduce G p (symb h) = w)
    (ex : (first p x).val = X) (ey : (first p y).val = Y) (ez : (first p z).val = Z)
    (n : ℕ) (he : Elementary G p (a+n)) :
    b • E X w n + c • E Y w n + d • E Z w n = 0 ↔
    TailPower.chain x g n ^ b.val * TailPower.chain y g n ^ c.val *
      TailPower.chain z g n ^ d.val ∈ gamma G (a+n+1) := by
  subst w X Y Z
  have ht := sum_transport b c d (one_output (p:=p) h x n) (one_output (p:=p) h y n)
    (one_output (p:=p) h z n)
  exact (congrArg (fun v => v = 0) ht).to_iff.trans
    (red_three he (TailPower.chain_mem h x n) (TailPower.chain_mem h y n)
      (TailPower.chain_mem h z n) b c d)

theorem from_group (hg : IsPGroup p G) (ho : 2 < p)
    (hr : a+p+1 = r) (ht : r ≤ a+a+1+a+1) (h1 : Elementary G p 1)
    (hgen : Subgroup.closure {g : «prefix» G r | g^p ∈ Subgroup.center («prefix» G r)} = ⊤)
    {X Y : ModLie G p} {t u v : ZMod p}
    (hx : (QuotientGroup.mk' (gamma G r) x)^p ∈ Subgroup.center («prefix» G r))
    (hy : (QuotientGroup.mk' (gamma G r) y)^p ∈ Subgroup.center («prefix» G r))
    (hz : (QuotientGroup.mk' (gamma G r) z)^p ∈ Subgroup.center («prefix» G r))
    (ex : (first p x).val = X+t • Y) (ey : (first p y).val = X+u • Y)
    (ez : (first p z).val = X+v • Y) : Preserves (W G p) X Y p (a+1) t u v := by
  intro w hw b c d h
  obtain ⟨g,hg',eqw⟩ := (mem_W_iff w).mp hw
  have hgr := (transport_iff hg' b c d eqw ex ey ez 1 (h1.mono (by omega))).mp h
  have hout := TailPower.three_prefix (Fact.out : p.Prime) hg ho hr ht hgen
    hx hy hz hg' hg' hg' b.val c.val d.val hgr
  exact (transport_iff hg' b c d eqw ex ey ez p (h1.mono (by omega))).mpr (by rw [hr]; exact hout)

end Kourovka1490.Terminal
