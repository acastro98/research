import ControlHull
import Binomial

/-! Complex Taylor estimates on a real cell. The bound uses the maximum at
the endpoints and the exact factorial, without a real-frequency restriction. -/
namespace ER01.Cell
noncomputable section
open Finset Set

def series (w : ℂ) (n : ℕ) (z : ℂ) := ∑ k ∈ range n, (w*z)^k/(k.factorial:ℂ)
def error (a w : ℂ) (n : ℕ) (z : ℂ) :=
  Complex.exp (a+w*z) - Complex.exp a * series w n z
def bound (M : ℝ) (w : ℂ) (n : ℕ) (t : ℝ) :=
  M * ‖w‖ ^ n * t^n / (n.factorial:ℝ)

lemma series_step (w : ℂ) (n : ℕ) :
    series w (n+1) = fun z => series w n z + (w*z)^n/(n.factorial:ℂ) := by
  ext1 z
  exact sum_range_succ _ _

lemma series_deriv (w z : ℂ) (n : ℕ) :
    HasDerivAt (series w (n+1)) (w * series w n z) z := by
  induction n with
  | zero =>
    rw [show series w (0+1) = fun _ => 1 by ext1; simp [series]]
    simpa [series] using hasDerivAt_const z (1:ℂ)
  | succ n ih =>
    rw [series_step w (n+1)]
    have q := ((((hasDerivAt_id' z).const_mul w).pow (n+1)).div_const
        (((n+1).factorial):ℂ))
    convert ih.add q using 1
    rw [series_step w n]
    dsimp
    rw [Nat.factorial_succ]
    push_cast
    have H : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have G : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    field_simp
    ring

lemma error_deriv (a w : ℂ) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ => error a w (n+1) x) (w * error a w n t) t := by
  have H := ((((hasDerivAt_id' (t:ℂ)).const_mul w).const_add a).cexp).sub
    ((series_deriv w t n).const_mul (Complex.exp a))
  have J : HasDerivAt (error a w (n+1)) (w * error a w n t) (t:ℂ) := by
    convert H using 1
    simp only [error]
    ring
  exact J.comp_ofReal

lemma bound_deriv (M : ℝ) (w : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (bound M w (n+1)) (‖w‖ * bound M w n t) t := by
  have H := (((hasDerivAt_id' t).pow (n+1)).const_mul (M*‖w‖^(n+1))).div_const
    ((n+1).factorial:ℝ)
  convert H using 1
  unfold bound
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have g : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp
  ring

lemma endpoint (a w : ℂ) {M : ℝ} (l : ‖Complex.exp a‖ ≤ M) (r : ‖Complex.exp (a+w)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖Complex.exp (a+w*t)‖ ≤ M := by
  simp only [Complex.norm_eq_abs,Complex.abs_exp,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at l r ⊢
  rcases le_total 0 w.re with p|p
  · exact (Real.exp_le_exp.mpr (add_le_add_left (mul_le_of_le_one_right p ht.2) _)).trans r
  · exact (Real.exp_le_exp.mpr
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg p ht.1))).trans l

theorem remainder (a w : ℂ) {M : ℝ} (l : ‖Complex.exp a‖ ≤ M)
    (r : ‖Complex.exp (a+w)‖ ≤ M) (n : ℕ) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖error a w n t‖ ≤ bound M w n t := by
  induction n with
  | zero =>
    intro t ht
    simpa [error,series,bound] using endpoint a w l r ht
  | succ n ih =>
    let f (t : ℝ) := error a w (n+1) t
    have start : ‖f 0‖ ≤ bound M w (n+1) 0 := by
      have zero : series w (n+1) 0 = 1 := by
        rw [series,sum_range_succ']
        simp
      simp [f,error,zero,bound]
    intro t ht
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a:=0) (b:=1) (f:=f)
      (fun x _ => (error_deriv a w x n).continuousAt.continuousWithinAt)
      (fun x _ => (error_deriv a w x n).hasDerivWithinAt)
      start (bound_deriv M w n) (fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (ih x (Ico_subset_Icc_self hx)) (norm_nonneg w)) ht

theorem integer_exp {w : ℂ} (hw : ‖w‖ ≤ 1/2) (n : ℕ) :
    ‖Complex.exp w - series w n 1‖ ≤ 2/(n.factorial:ℝ) := by
  have h0 : ‖Complex.exp 0‖ ≤ 2 := by simp
  have h1 : ‖Complex.exp (0+w)‖ ≤ 2 := by
    rw [zero_add,Complex.norm_eq_abs,Complex.abs_exp]
    have hr : w.re ≤ 1/2 := (Complex.re_le_abs w).trans (by rwa [← Complex.norm_eq_abs])
    exact (Real.exp_le_exp.mpr hr).trans <| (Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
  have U := remainder 0 w h0 h1 n 1 (right_mem_Icc.mpr zero_le_one)
  simp only [error,bound,Complex.ofReal_one,mul_one,one_pow,Complex.exp_zero,one_mul,zero_add] at U
  exact U.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num)
      (pow_le_one n (norm_nonneg _) (by linarith : ‖w‖ ≤ 1))) (by positivity))

end
end ER01.Cell
#print axioms ER01.Cell.remainder
#print axioms ER01.Cell.integer_exp
