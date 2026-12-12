import K2014.Data
namespace K2014
inductive Tag where
  | r (e : Edge)
  | v (e : Edge) (i : ℕ)
  | a (e f : Edge)
variable {F : Type} [Group F]
def term (s : ℕ → F) (u : Edge → F) : Tag → F
  | .r e => rel s u e
  | .v e i => cm (rel s u e) (s i)
  | .a e f => cm (rel s u e) (u f)
variable {s : ℕ → F} {u : Edge → F}
end K2014
