import OneBound
set_option autoImplicit false
open Classical
noncomputable section
namespace EP.Alternate
variable {V : Type} [G : Game V]

theorem obstruction (s : S4 V)
    (tight : ∃ i j : V, i ≠ j ∧ num (R i j) = 11) :
    ∃ i j : V, Tight i j ∧ (J i j ≤ 9 ∨ J i j + g i j ≤ 17) := by
  apply byContradiction
  intro no
  have hh : H V := by
    intro i j ij
    have d : ¬(J i j ≤ 9 ∨ J i j+g i j ≤ 17) := fun c => no ⟨i,j,ij,c⟩
    omega
  exact global52 s hh (EP.Alternate.minimum_from_H s hh) tight

end EP.Alternate
#check EP.Alternate.obstruction
#print axioms EP.Alternate.obstruction
