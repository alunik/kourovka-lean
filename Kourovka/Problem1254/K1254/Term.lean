import K1254.W
namespace K1254
inductive T (I : Type)
  | var (i : I)
  | zero
  | add (s t : T I)
  | neg (s : T I)
  | sup (s t : T I)
  | inf (s t : T I)

noncomputable section
variable {I : Type}
def T.eval (t : T I) (w : I → W) : W :=
  match t with
  | .var i => w i
  | .zero => 0
  | .add a b => a.eval w + b.eval w
  | .neg a => -a.eval w
  | .sup a b => a.eval w ⊔ b.eval w
  | .inf a b => a.eval w ⊓ b.eval w
end
end K1254
