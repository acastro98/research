import Cells
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}

def smallSupport (A : Type) [Game A] :=
  (∀ i j : A, 0 ≤ x i j) ∧ smallLaw A
def largeSupport (A : Type) [Game A] :=
  (∀ i j : A, 0 ≤ x i j) ∧ largeLaw A
def localViolation (A : Type) [Game A] :=
  ∃ i j : A, Tight i j ∧ (J i j ≤ 9 ∨ J i j + g i j ≤ 17)

-- These three finite alternatives are the explicit boundary to external checks.
theorem cases52 (s : S4 V) :
    localViolation V ∨ smallSupport V ∨ largeSupport V := by
  by_cases n : Separated V
  · obtain ⟨pair, a|a⟩ := support_split s n
    · exact .inr (.inl ⟨pair,a⟩)
    · exact .inr (.inr ⟨pair,a⟩)
  · left
    apply Alternate.obstruction s
    apply byContradiction
    intro no
    apply n
    exact fun i j t => no ⟨i,j,t⟩

theorem finite_bridge
    (incidence : S4 V → ¬localViolation V)
    (lowCap : S4 V → ¬smallSupport V)
    (special : S4 V → ¬largeSupport V) : ¬S4 V := by
  intro s
  rcases cases52 s with a|a|a
  · exact incidence s a
  · exact lowCap s a
  · exact special s a

end EP
#check EP.cases52
#print axioms EP.cases52
#check EP.finite_bridge
#print axioms EP.finite_bridge
