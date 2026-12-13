import K1829.SplitBasics

set_option autoImplicit false
namespace K1829.Split
open Subgroup

variable {F : GClass} {G H : Type} [Group G] [Group H]
variable {I : ℕ → Prop}

def Side (I : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → I p

def Cut (I : ℕ → Prop) (G : Type) [Group G] : Prop :=
  ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A ⊔ B = ⊤ ∧
    Side I (Nat.card A) ∧ Side (fun p => ¬ I p) (Nat.card B)

def Stable (F : GClass) (I : ℕ → Prop) : Prop :=
  ∀ p q, Spec F p → Spec F q → Related F p q → (I p ↔ I q)

theorem Stable.flip (hs : Stable F I) : Stable F (fun p => ¬ I p) :=
  fun p q hp hq h => not_congr (hs p q hp hq h)

theorem Cut.unflip (hs : Cut (fun p => ¬ I p) G) : Cut I G := by
  obtain ⟨A, B, ha, hb, he, sa, sb⟩ := hs
  exact ⟨B, A, hb, ha, (sup_comm _ _).trans he, fun p hp d => not_not.mp (sb p hp d), sa⟩

theorem Side.dvd {n m : ℕ} (hs : Side I n) (hd : m ∣ n) : Side I m :=
  fun p hp h => hs p hp (h.trans hd)

theorem Side.mul {m n : ℕ} (ha : Side I m) (hb : Side I n) : Side I (m * n) :=
  fun p hp h => (hp.dvd_mul.mp h).elim (ha p hp) (hb p hp)

theorem side_prime {p : ℕ} (h : p.Prime) (hi : I p) : Side I p := by
  intro q hq hqp
  exact (h.dvd_iff_eq hq.ne_one |>.mp hqp) ▸ hi

theorem side_one : Side I 1 :=
  fun _ hp d => False.elim (hp.not_dvd_one d)

theorem Side.coprime {m n : ℕ} (ha : Side I m) (hb : Side (fun p => ¬ I p) n) :
    m.Coprime n := Nat.coprime_of_dvd fun p hp h k => hb p hp k (ha p hp h)

theorem Side.map {M : Subgroup G} (hs : Side I (Nat.card M)) (f : G →* H) :
    Side I (Nat.card (M.map f)) :=
  hs.dvd (M.card_map_dvd f)

theorem side_of_pgroup {p : ℕ} (hp : p.Prime) (hi : I p) [Finite G] (hg : IsPGroup p G) :
    Side I (Nat.card G) := by
  obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp hg
  exact fun q hq d => side_prime hp hi q hq (hq.dvd_of_dvd_pow (d.trans hn))

theorem side_disjoint {A B : Subgroup G}
    (ha : Side I (Nat.card A)) (hb : Side (fun p => ¬ I p) (Nat.card B)) :
    Disjoint A B := by
  apply disjoint_iff.mpr
  apply Subgroup.card_eq_one.mp
  exact Nat.Coprime.eq_one_of_dvd
    ((ha.dvd (card_dvd_of_le inf_le_left)).coprime hb)
    (card_dvd_of_le inf_le_right)

theorem left_index {A B : Subgroup G} [A.Normal] (hab : A ⊔ B = ⊤) :
    A.index ∣ Nat.card B := by
  rw [← A.relIndex_top_right, ← hab, relIndex_sup_left]
  exact A.relIndex_dvd_card B

theorem side_le {D A B : Subgroup G} [A.Normal] (hab : A ⊔ B = ⊤)
    (hd : Side I (Nat.card D)) (hb : Side (fun p => ¬ I p) (Nat.card B)) : D ≤ A := by
  apply Subgroup.relIndex_eq_one.mp
  have h1 : A.relIndex D ∣ A.index := by
    rw [← relIndex_sup_left D A]
    exact relIndex_dvd_index_of_le le_sup_left
  exact ((hd.dvd (A.relIndex_dvd_card D)).coprime hb).eq_one_of_dvd
    (h1.trans (left_index hab))

theorem side_le_right {D A B : Subgroup G} [B.Normal] (hab : A ⊔ B = ⊤)
    (hd : Side (fun p => ¬ I p) (Nat.card D)) (ha : Side I (Nat.card A)) : D ≤ B :=
  side_le ((sup_comm _ _).trans hab) hd (fun p hp d h => h (ha p hp d))

theorem Cut.comm {A B : Subgroup G} (hs : Cut I G)
    (ha : Side I (Nat.card A)) (hb : Side (fun p => ¬ I p) (Nat.card B))
    {a b : G} (h : a ∈ A) (k : b ∈ B) : Commute a b := by
  obtain ⟨L, R, hl, hr, he, sl, sr⟩ := hs
  exact commute_of_normal_of_disjoint L R hl hr (side_disjoint sl sr) _ _
    (side_le he ha sr h) (side_le_right he hb sl k)

theorem side_normal {M : Subgroup G} [M.Normal] {A B : Subgroup M}
    [A.Normal] (hs : A ⊔ B = ⊤)
    (ha : Side I (Nat.card A)) (hb : Side (fun p => ¬ I p) (Nat.card B)) :
    (A.map M.subtype).Normal := by
  constructor
  intro x hx g
  obtain ⟨a, h, rfl⟩ := Subgroup.mem_map.mp hx
  have ha' : A.map (MulAut.conjNormal g).toMonoidHom ≤ A :=
    side_le hs (ha.map _) hb
  exact Subgroup.mem_map.mpr ⟨MulAut.conjNormal g a, ha' (Subgroup.mem_map.mpr ⟨a, h, rfl⟩), rfl⟩

theorem image_surj (hi : Image F G) (f : G →* H) (hf : Function.Surjective f) :
    Image F H := by
  obtain ⟨L, gl, hl, a, ha⟩ := hi
  exact ⟨L, gl, hl, f.comp a, hf.comp ha⟩

theorem image_normal (h : Rules F) (hi : Image F G) (M : Subgroup G) [M.Normal] :
    Image F M := by
  obtain ⟨L, gl, hl, f, hf⟩ := hi
  exact ⟨_, _, h.normal hl (M.comap f) (inferInstance), f.subgroupComap M,
    f.subgroupComap_surjective M hf⟩

theorem image_spec (hi : Image F G) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    Spec F p := by
  obtain ⟨L, gl, hl, f, hf⟩ := hi
  exact ⟨hp, L, gl, hl, hd.trans (Subgroup.card_dvd_of_surjective hf)⟩

theorem image_solv (h : Rules F) (hi : Image F G) : Group.IsSolvable G := by
  obtain ⟨L, gl, hl, f, hf⟩ := hi
  have := h.solv hl
  exact Group.isSolvable_of_surjective hf

theorem smaller [Finite G] {M : Subgroup G} (hne : M ≠ ⊤) :
    Nat.card M < Nat.card G :=
  lt_of_le_of_ne M.card_le_card_group (fun he => hne (M.card_eq_iff_eq_top.mp he))

theorem smaller_quot [Finite G] {M : Subgroup G} [M.Normal] (hne : M ≠ ⊥) :
    Nat.card (G ⧸ M) < Nat.card G := by
  have h := Nat.mul_lt_mul_of_pos_right (M.one_lt_card_iff_ne_bot.mpr hne)
    (Nat.card_pos (α := G ⧸ M))
  rw [one_mul, ← M.index_eq_card, M.card_mul_index] at h
  exact h

end K1829.Split
