import Binomial
import Square

/-! The same shifted nominal mode is used in each multiplier. -/
open Complex (I)
namespace ER01
noncomputable section

def second (h : ℂ) : ℂ := -chooseTwo (I*h)
def nominal (f h : ℂ) (z : ℝ) : ℂ := f - f*second h*z
def cost (f h : ℂ) (η rate : ℝ) : ℝ := η * ‖f*h‖ + rate * ‖f*second h‖

lemma second_real (y : ℝ) : second (-I*y) = y*(1-(y:ℂ))/2 := by
  rw [second,chooseTwo,← mul_assoc I (-I),mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  ring

lemma lift_error {u h : ℂ} {ρ : ℝ} (hh : ‖h‖ ≤ 179/200) (hu : ‖u‖ ≤ ρ) (q : ρ < 1) :
    ‖Complex.exp (h*travel u) - (1+h*u+second h*u^2)‖ ≤ cubic ρ * ‖second h‖ := by
  have y : ‖I*h‖ ≤ 179/200 := by simpa [norm_mul,Complex.norm_I] using hh
  have w : ‖-I*u‖ ≤ ρ := by simpa [norm_mul,Complex.norm_I] using hu
  have e : (I*h)*(-I*u) = h*u := by
    rw [mul_mul_mul_comm,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  have x : (-I*u)^2 = -1*u^2 := by rw [mul_pow,neg_sq,Complex.I_sq]
  have eq : h*travel u = I*h*Complex.log (1+ -I*u) := by
    rw [travel,den,neg_mul,← sub_eq_add_neg,← mul_assoc,mul_comm h I]
  rw [eq,second,norm_neg]
  have H := binomial_error y w q
  rw [e,x,← mul_assoc,mul_neg_one] at H
  exact H

theorem modeError {f h u m : ℂ} {ρ p η z R rate : ℝ}
    (hu : ‖u‖ ≤ ρ) (hh : ‖h‖ ≤ 179/200) (q : ρ < 1)
    (hm : ‖u-m‖ ≤ η) (hr : |m.re| ≤ p)
    (rule : SquareRule ρ (p+η) z R) (budget : R+cubic ρ ≤ rate) :
    ‖f*Complex.exp (h*travel u) - (nominal f h z + f*h*m)‖ ≤ cost f h η rate := by
  have a := square_bound hu (strip_bound hr hm) rule
  have b := lift_error hh hu q
  let Q := Complex.exp (h*travel u) - (1+h*u+second h*u^2)
  have e : f*Complex.exp (h*travel u) - (nominal f h z + f*h*m) =
      f*h*(u-m) + (f*second h*(u^2+z)+f*Q) := by
    dsimp only [nominal,Q]
    ring
  rw [e,cost]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul (f*h),mul_comm η]
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul (f*second h),norm_mul f Q]
    refine (add_le_add (mul_le_mul_of_nonneg_left a (norm_nonneg _))
      (mul_le_mul_of_nonneg_left b (norm_nonneg f))).trans ?_
    rw [norm_mul f (second h)]
    exact le_trans (le_of_eq (by ring :
      ‖f‖*‖second h‖*R + ‖f‖*(cubic ρ*‖second h‖) = (R+cubic ρ)*(‖f‖*‖second h‖)))
      (mul_le_mul_of_nonneg_right budget (by positivity))

end
end ER01
#print axioms ER01.second_real
#print axioms ER01.modeError
