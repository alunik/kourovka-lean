import K1484.FreeCore
import K1484.Words

namespace K1484
variable {G : Type} [Group G] {n : ℕ}
variable {a b w u v : (Fin n → G) → G}

private lemma word_sel (ha : a ∈ F G n) (hb : b ∈ F G n) (hw : w ∈ F G n) :
    (fun x => sel (a x) (b x) (w x)) ∈ F G n :=
  word_comm (word_pow (word_comm ha hb) 3) hw

private lemma word_T (ha : a ∈ F G n) (hu : u ∈ F G n) :
    (fun x => mT (a x) (u x)) ∈ F G n :=
  word_comm hu ha

private lemma word_L (ha : a ∈ F G n) (hb : b ∈ F G n)
    (hu : u ∈ F G n) (hv : v ∈ F G n) :
    (fun x => mL (a x) (b x) (u x) (v x)) ∈ F G n :=
  word_inv (word_mul (word_mul hu (word_mul (word_mul hb hu) (word_inv hb)))
    (word_mul hv (word_mul (word_mul ha hv) (word_inv ha))))

private lemma word_move (hw : w ∈ F G n) (hu : u ∈ F G n) (hv : v ∈ F G n) :
    (fun x => moveBy (w x) (u x) (v x)) ∈ F G n :=
  word_mul (word_mul hv (word_inv hu)) hw

lemma word_hw (ha : a ∈ F G n) (hb : b ∈ F G n) (hw' : w ∈ F G n) :
    (fun x => hw (a x) (b x) (w x)) ∈ F G n :=
  word_move hw' (word_sel ha hb hw')
    (word_mul (word_sel ha hb ha) (word_T ha (word_sel ha hb hw')))

def exampleWord (G : Type) [Group G] : F G 3 :=
  ⟨fun x => hw (x 0) (x 1) (x 2), word_hw (word_gen G 0) (word_gen G 1) (word_gen G 2)⟩

lemma words_alpha : IsWordMap (alpha (G := G)) := by
  have a' := word_gen G (0 : Fin 3)
  have b' := word_gen G (1 : Fin 3)
  have w' := word_gen G (2 : Fin 3)
  have p := word_sel a' b' a'
  have q := word_sel a' b' b'
  have t := word_sel a' b' w'
  have l := word_L a' b' t p
  intro i
  fin_cases i
  · exact word_move a' p (word_mul t (word_inv (word_T a' l)))
  · exact word_move b' q (word_mul p (word_inv (word_T b' l)))
  · exact word_move w' t l

lemma words_beta : IsWordMap (beta (G := G)) := by
  have a' := word_gen G (0 : Fin 4)
  have b' := word_gen G (1 : Fin 4)
  have w' := word_gen G (2 : Fin 4)
  have z' := word_gen G (3 : Fin 4)
  have p := word_sel a' b' a'
  have q := word_sel a' b' b'
  have t := word_sel a' b' w'
  have j := word_sel a' b' z'
  have e := word_mul q (word_T b' t)
  have l := word_L a' b' j e
  intro i
  fin_cases i
  · exact word_move a' p (word_mul j (word_inv (word_T a' l)))
  · exact word_move b' q (word_mul e (word_inv (word_T b' l)))
  · exact word_hw a' b' w'
  · exact word_move z' j l

lemma words_gamma : IsWordMap (gamma (G := G)) := by
  have a' := word_gen G (0 : Fin 4)
  have b' := word_gen G (1 : Fin 4)
  have w' := word_gen G (2 : Fin 4)
  have z' := word_gen G (3 : Fin 4)
  have p := word_sel a' b' a'
  have q := word_sel a' b' b'
  have t := word_sel a' b' w'
  have j := word_sel a' b' z'
  have e := word_mul q (word_T b' j)
  have l := word_L a' b' t e
  intro i
  fin_cases i
  · exact word_move a' p (word_mul t (word_inv (word_T a' l)))
  · exact word_move b' q (word_mul e (word_inv (word_T b' l)))
  · exact word_move w' t l
  · exact word_move z' j (word_mul p (word_T a' j))

end K1484
