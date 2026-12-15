import Goal63
noncomputable section
namespace Ternary

def rep (j : Fin 6) : I → I :=
  ![![0,1,2,3,4], ![0,1,2,4,3], ![0,1,3,2,4],
    ![0,1,3,4,2], ![0,1,4,2,3], ![0,1,4,3,2]] j

def col (g : Table) (j : Fin 6) : Table := fun x => g (x ∘ rep j)

/-- Either one representative or the complementary functional.
The representative and sign are independent of the interaction and the kernel. -/
def Six : Prop := ∀ σ : Perm, ∃ j : Fin 6, ∃ s : Bool,
  ∀ r g : Table, interaction r → cyclic g →
    score r (reorder g σ) =
      if s then score r (col g j) else
        score r g + score r (reorder g star) - score r (col g j)

end Ternary

namespace Ternary
def Alternating : Prop := ∀ r g : Table, interaction r →
  score r (col g 0) + score r (col g 3) + score r (col g 4) =
    score r (col g 1) + score r (col g 2) + score r (col g 5)
end Ternary
