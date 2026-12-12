import ProdMin.StrongProfile
import ProdMin.StrongThin

/-!
# A diagonal coloring on the first uncountable ordinal

The auxiliary coloring is the first-difference construction in Theorem 2.4 of
A. Rinot, *Complicated colorings*, Math. Res. Lett. 21 (2014), 1367–1388.
The proof here reflects finite prefix data at a closure point. It controls
all pairs of distinct tags with a common short prefix, including when the
finite sets of tags overlap.
-/
noncomputable section
namespace ProdMin.Strong
open Cardinal Order Set
set_option linter.unusedSectionVars false
variable {K : Type} [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]
  [Nonempty K] [NoMaxOrder K] [Infinite K]

def Eligible (h : #K = succ #ℕ) (b : K ↪ (ℕ → Bool)) (a y d : K) : Prop :=
  a ≤ d ∧ ∃ hd : d < y, enumBelow h y ⟨d,hd⟩ ≤ delta b a y

def First (h : #K = succ #ℕ) (b : K ↪ (ℕ → Bool)) (a y d : K) : Prop :=
  Eligible h b a y d ∧ ∀ x, Eligible h b a y x → d ≤ x

open Classical in
def auxColour (h : #K = succ #ℕ) (b : K ↪ (ℕ → Bool)) (ψ : K → Key) (a y : K) : Key :=
  if hx : ∃ d, First h b a y d then ψ hx.choose else ψ a

lemma auxColour_first (h : #K = succ #ℕ) (b : K ↪ (ℕ → Bool)) (ψ : K → Key)
    {a y d : K} (hd : First h b a y d) : auxColour h b ψ a y = ψ d := by
  have hx : ∃ e, First h b a y e := ⟨d,hd⟩
  unfold auxColour
  rw [dite_eq_left hx, le_antisymm (hx.choose_spec.2 d hd.1) (hd.2 _ hx.choose_spec.1)]

lemma hashCard (h : #K = succ #ℕ) : #Key ≤ #K := by
  have hw : ℵ₀ < #K := by rw [h, mk_nat]; exact lt_succ _
  exact (small hw).le

theorem diagonal (h : #K = succ #ℕ) :
    ∃ (b : K ↪ (ℕ → Bool)) (d : K → K → Key), Diag b d := by
  classical
  obtain ⟨b⟩ := codeEmbedding h
  have : Nonempty Key := ⟨⟨0, fun _ => false, 0⟩⟩
  obtain ⟨ψ,hψ⟩ := partition h (hashCard h)
  refine ⟨b,auxColour h b ψ,?_⟩
  intro T k _
  obtain ⟨S,τ,q,hs,hS⟩ := thin h b T k
  obtain ⟨d,hd,hh,hT,below,above⟩ := profileReflect (hψ q) h τ b T S
  change ψ d = q at hd
  obtain ⟨j,hj,hdj⟩ := hs d
  obtain ⟨_,hLoJ,hSepJ,hBitsJ,_⟩ := hS j hj
  -- Choose the first precision large enough to make d eligible simultaneously.
  let Y := {z : T j // d < z.val}
  obtain ⟨r,hr⟩ := finiteNat (fun y : Y => enumBelow h y.val.val ⟨d,y.property⟩)
  let ε := max q.1 r
  have hn : q.1 ≤ ε := le_max_left _ _
  obtain ⟨w,hw⟩ := finiteBound (fun y : T j => y.val)
  obtain ⟨x,hx,hx',hxj⟩ := above ε j hdj hj (max w d)
  obtain ⟨_,hLoX,_⟩ := hS x hx
  have hxw : w < x := (le_max_left _ _).trans_lt hx'
  have hxd : d < x := (le_max_right _ _).trans_lt hx'
  -- The extra set at x gives an upper bound for the first differences.
  obtain ⟨r',hr'⟩ := finiteNat (fun p : T x × T j => delta b p.1 p.2)
  let ν := max ε r'
  have heν : ε ≤ ν := le_max_left _ _
  obtain ⟨t,ht,guard⟩ := highGuard h hh (T j) ν
  obtain ⟨i,hi,hti,hid,hix⟩ := below ν x hxd hx t ht
  obtain ⟨_,hLoI,hSepI,hBitsI,hkI⟩ := hS i hi
  refine ⟨i,j,q.1,hid.trans hdj,hBitsI.trans hBitsJ.symm,hSepI,hSepJ,?_⟩
  intro a ha y hy hne he
  obtain ⟨z,hz,haz,laz⟩ := profile_mem hix ha
  obtain ⟨u,hu,hzu,lzu⟩ := profile_mem hxj hz
  have hey : bits b ε a = bits b ε u := (bits_mono b heν haz).trans hzu
  have huy : u = y := hSepJ u hu y hy ((bits_mono b hn hey).symm.trans he)
  subst u
  have hlow := (low_eq (laz.trans lzu)).resolve_left hne
  have hia := (hLoI a ha).resolve_left (not_lt.mpr hlow.1)
  have hjy := (hLoJ y hy).resolve_left (not_lt.mpr hlow.2)
  have hdy := hdj.trans_le hjy
  have had := hT i hid a ha
  have hzbig : τ ≤ z := by
    rcases low_eq lzu with e | e
    · exact e.symm ▸ hlow.2
    · exact e.1
  have hxz := (hLoX z hz).resolve_left (not_lt.mpr hzbig)
  have hyz : y < z := ((hw ⟨y,hy⟩).trans hxw).trans_le hxz
  have hupper : delta b a y < ν := by
    by_contra! hn'
    have hbzy := haz.symm.trans ((le_delta b hne).mp hn')
    have hv := (le_delta b hyz.ne').mpr hbzy
    exact ((hr' (⟨z,hz⟩,⟨y,hy⟩)).trans_le (le_max_right ε r')).not_ge hv
  have hlower : enumBelow h y ⟨d,hdy⟩ ≤ delta b a y :=
    ((hr ⟨⟨y,hy⟩,hdy⟩).le.trans (le_max_right _ _)).trans ((le_delta b hne).mpr hey)
  have hfirst : First h b a y d := by
    refine ⟨⟨had.le,hdy,hlower⟩, ?_⟩
    rintro e ⟨hae,hey',hindex⟩
    by_contra! hed
    have hg := guard y hy e (hti.trans_le (hia.trans hae)) hed hey'
    exact (hg.trans hindex).not_gt hupper
  refine ⟨had.trans hdy,?_⟩
  rw [auxColour_first h b ψ hfirst,hd,hBitsI,hkI]

end ProdMin.Strong
