import Mathlib

/-! A coding of a group by words, with semidecidable equality of the represented elements. -/

noncomputable section
namespace K516

structure Effective (H : Type) [Group H] where
  decode : ℕ → H
  onto : Function.Surjective decode
  mul : ℕ → ℕ → ℕ
  mul_c : Computable₂ mul
  decode_mul : ∀ a b, decode (mul a b) = decode a * decode b
  inv : ℕ → ℕ
  inv_c : Computable inv
  decode_inv : ∀ a, decode (inv a) = (decode a)⁻¹
  eq_re : REPred (fun x : ℕ × ℕ => decode x.1 = decode x.2)
  mul_p : Primrec₂ mul
  inv_p : Primrec inv

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem re_comp {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred fun a => p (f a) :=
  Partrec.comp hp hf

theorem re_and {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∧ q a := by
  refine (Partrec.bind hp (Partrec.comp hq (Computable.fst (β := Unit))).to₂).dom_re.of_eq ?_
  intro a
  simp [Part.dom_iff_mem, Part.mem_assert_iff]

open Encodable Nat.Partrec.Code

/-- A single certificate for a semidecision is the time allowed for a fixed machine. -/
theorem re_checker {p : α → Prop} (hp : REPred p) :
    ∃ f : α × ℕ → Bool, Primrec f ∧ ∀ a, p a ↔ ∃ k, f (a,k) = true := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp hp)
  refine ⟨fun x => decide (evaln x.2 c (encode x.1) = some (encode ())), ?_, ?_⟩
  · exact (Primrec.eq.comp (primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))
      (Primrec.const (some (encode ())))).decide
  intro a
  simp only [decide_eq_true_eq, ← Option.mem_def, ← evaln_complete, hc]
  simp [Part.mem_map_iff, Part.mem_assert_iff]
  exact fun _ => ⟨(),rfl⟩

/-- Search all codes for witnesses of a primitive recursive relation. -/
theorem re_prim_exists {p : α → β → Prop} (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    REPred fun a => ∃ b, p a b := by
  classical
  let check (a : α) (b : β) : Option Unit := if p a b then some () else none
  have h : Primrec₂ check :=
    Primrec.ite hp (Primrec.const (some ())) (Primrec.const none)
  refine (Partrec.rfindOpt (Primrec.bind_decode_iff.mpr h).to_comp).dom_re.of_eq ?_
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, u, hu⟩
    cases hd : decode (α := β) n with
    | none => simp [hd] at hu
    | some b =>
      exact ⟨b, by by_contra hb; simp [hd, check, hb] at hu⟩
  · rintro ⟨b, hb⟩
    exact ⟨encode b, (), by simp [encodek, check, hb]⟩

theorem re_exists {p : α → β → Prop} (hp : REPred fun x : α × β => p x.1 x.2) :
    REPred fun a => ∃ b, p a b := by
  obtain ⟨f, hf, h⟩ := re_checker hp
  have t : PrimrecPred fun x : α × β × ℕ => f ((x.1,x.2.1),x.2.2) = true :=
    Primrec.eq.comp (hf.comp ((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd))) (Primrec.const true)
  refine (re_prim_exists (p := fun a (b : β × ℕ) => f ((a,b.1),b.2) = true) t).of_eq ?_
  intro a
  simp only [Prod.exists]
  exact exists_congr fun b => (h (a,b)).symm

end K516
