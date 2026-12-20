import Disk

/-! The second derivative enters in the joint combination D₂ + i D
before a modulus is taken. -/
open Complex (I)
namespace ER01
noncomputable section

def slope (D : ℂ → ℂ) (w b z : ℂ) := 1 - D (w + travel z) / b / den z
def bend (D D₂ : ℂ → ℂ) (w b z : ℂ) :=
  -((D₂ (w + travel z) + I * D (w + travel z))/b) / den z ^ 2

lemma slope_deriv {G D : ℂ → ℂ} {w b z : ℂ} (hz : ‖z‖ < 1)
    (diff : ∀ a, HasDerivAt G (D a) a) :
    HasDerivAt (fun v => v - G (w + travel v)/b) (slope D w b z) z := by
  have H := (diff (w+travel z)).comp z ((dtravel hz).const_add w)
  convert (hasDerivAt_id' z).sub (H.div_const b) using 1
  dsimp only [slope]
  simp only [div_eq_mul_inv]
  ring

lemma bend_deriv {D D₂ : ℂ → ℂ} {w b z : ℂ} (hz : ‖z‖ < 1)
    (diff : ∀ a, HasDerivAt D (D₂ a) a) :
    HasDerivAt (slope D w b) (bend D D₂ w b z) z := by
  have H := (diff (w+travel z)).comp z ((dtravel hz).const_add w)
  have nz := Complex.slitPlane_ne_zero (right_side hz)
  convert ((H.div_const b).div (dden z) nz).const_sub 1 using 1
  dsimp only [bend, Function.comp_apply]
  have e : D₂ (w + travel z) * (1/den z) / b * den z = D₂ (w + travel z) / b := by
    rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ nz, mul_one]
  rw [e]
  simp only [div_eq_mul_inv]
  ring

lemma bend_bound {D D₂ : ℂ → ℂ} {w b z : ℂ} {ρ r M : ℝ} (q : ρ < 1)
    (hz : ‖z‖ ≤ ρ) (hr : 1 < (1-ρ)*Real.exp r)
    (curve : ∀ v, ‖v‖ ≤ r → ‖(D₂ (w+v) + I * D (w+v))/b‖ ≤ M) :
    ‖bend D D₂ w b z‖ ≤ M / ‖den z‖^2 := by
  rw [bend,norm_div,norm_neg,norm_pow]
  exact div_le_div_of_nonneg_right (curve _ (travel_bound q hz hr).le) (sq_nonneg _)

end
end ER01
#print axioms ER01.bend_deriv
#print axioms ER01.bend_bound
