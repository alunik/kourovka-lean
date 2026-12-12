import K1810.ModelMaps
import K1810.Geometry

set_option autoImplicit false
namespace K1810.Example

def C : Graph Point (Point × Point) Q := allEdges Point Q
def Cx : Graph Point Point X := translateEdges Point X x comm_x
def Cy : Graph Point Point Y := translateEdges Point Y y comm_y

abbrev G (T : Type) [Group T] := W T C
variable (T : Type) [Group T]

def U : Subgroup (G T) := above T Point X
def V : Subgroup (G T) := above T Point Y

theorem U_sn : (U T).IsSubnormal := above_sn T Point X_sn
theorem V_sn : (V T).IsSubnormal := above_sn T Point Y_sn
theorem UV_top : U T ⊔ V T = ⊤ := above_sup T Point XY_top

def cutX : U T →* W T Cx := trim T Point X x comm_x
def cutY : V T →* W T Cy := trim T Point Y y comm_y

theorem cutX_surj : Function.Surjective (cutX T) := trim_surj T Point X x comm_x
theorem cutY_surj : Function.Surjective (cutY T) := trim_surj T Point Y y comm_y

def kill : Subgroup (G T) := avoids T C ((i,j),(1:T))

theorem cutX_ker : (cutX T).ker.map (U T).subtype ≤ kill T := by
  have h := trim_ker T X x comm_x i (1:T)
  rw [xi] at h
  exact h

theorem cutY_ker : (cutY T).ker.map (V T).subtype ≤ kill T := by
  have h := trim_ker T Y y comm_y i (1:T)
  rw [yi] at h
  exact h

theorem B_not_le_kill [Nontrivial T] :
    ¬ (factor T ((i,j),(1:T))).map SemidirectProduct.inl ≤ kill T :=
  factor_not_le_avoids T C ((i,j),(1:T))

theorem Cx_ok : ∀ e, Cx.src e ≠ Cx.dst e ∧
    Three {k | ∃ p : X, p • Cx.src e = k} ∧ ∃ p : X, p • Cx.src e = Cx.dst e :=
  fun e => ⟨x_ne e, three_X e, ⟨x,x_mem⟩, rfl⟩

theorem Cy_ok : ∀ e, Cy.src e ≠ Cy.dst e ∧
    Three {k | ∃ p : Y, p • Cy.src e = k} ∧ ∃ p : Y, p • Cy.src e = Cy.dst e :=
  fun e => ⟨y_ne e, three_Y e, ⟨y,y_mem⟩, rfl⟩

theorem C_ne : C.src (i,j) ≠ C.dst (i,j) := by
  change i ≠ j
  rw [← xi]
  exact x_ne i

theorem C_bad : ¬ Three {k | ∃ p : Q, p • C.src (i,j) = k} := not_three_Q

theorem C_move : ∃ p : Q, p • C.src (i,j) ≠ C.src (i,j) :=
  ⟨x, (x_ne i).symm⟩

end K1810.Example
