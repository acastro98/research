import Foundation

/-! A disk together with a real strip gives a shifted disk for its square. -/
namespace ER01
noncomputable section

def SquareRule (ρ P h R : ℝ) : Prop :=
  (h=0 ∧ ρ^2 ≤ R) ∨ (h=(ρ^2+P^2)/2 ∧ P^2 ≤ ρ^2 ∧ h+P^2 ≤ R)

lemma norm_squared (u : ℂ) : ‖u‖^2 = u.re^2+u.im^2 := by
  rw [Complex.norm_eq_abs,Complex.sq_abs,Complex.normSq_apply]; ring

lemma square_identity (u : ℂ) (h : ℝ) :
    ‖u^2 + h‖^2 = (‖u‖^2 - h)^2 + 4*h*u.re^2 := by
  rw [norm_squared,norm_squared, pow_two u]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem square_bound {u : ℂ} {ρ P h R : ℝ}
    (hu : ‖u‖ ≤ ρ) (hr : |u.re| ≤ P) (rule : SquareRule ρ P h R) :
    ‖u^2 + h‖ ≤ R := by
  have H := pow_le_pow_left (norm_nonneg u) hu 2
  rcases rule with ⟨rfl,a⟩|⟨mid,_,a⟩
  · rw [Complex.ofReal_zero,add_zero,norm_pow]
    exact H.trans a
  have p : 0 ≤ h := by nlinarith [sq_nonneg ρ,sq_nonneg P]
  refine le_trans ?_ a
  by_cases small : ‖u‖^2 ≤ P^2
  · refine (norm_add_le _ _).trans ?_
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact (add_le_add_right small h).trans_eq (add_comm _ _)
  have strip := pow_le_pow_left (abs_nonneg _) hr 2
  rw [sq_abs] at strip
  have d : (‖u‖^2 - h)^2 ≤ (h-P^2)^2 := by
    have d1 : 0 ≤ h-P^2 - (‖u‖^2-h) := by linarith
    have d2 : 0 ≤ h-P^2 + (‖u‖^2-h) := by linarith
    nlinarith only [mul_nonneg d1 d2]
  have e : ‖u^2+h‖^2 ≤ (h+P^2)^2 := by
    rw [square_identity]
    nlinarith only [d,mul_le_mul_of_nonneg_left strip p]
  have s : 0 ≤ h + P^2 := by positivity
  nlinarith only [s,e,norm_nonneg (u^2+h)]

lemma strip_bound {u m : ℂ} {p η : ℝ} (hm : |m.re| ≤ p) (h : ‖u-m‖ ≤ η) :
    |u.re| ≤ p+η := by
  have H := Complex.abs_re_le_abs (u-m)
  rw [← Complex.norm_eq_abs,Complex.sub_re] at H
  rw [abs_le] at hm H ⊢
  constructor <;> linarith

end
end ER01
#print axioms ER01.square_bound
#print axioms ER01.strip_bound
