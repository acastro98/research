import Fourier

/-!
ER01. Removing the uniform smoothing factor. At nonreal disk zeros the
factor cannot vanish. At the real test it costs only the reciprocal-sinc
allowance. This file uses the explicit constants of the second certificate.
-/
open MeasureTheory
namespace ER01
noncomputable section

def target : ℝ := 1949/800
def angle : ℝ := 2239/500
def allowance : ℝ := 1-angle^2/6000000

def kernel (n : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.sin (z/(2*n)) / (z/(2*n))

theorem sin_ne_off_real {z : ℂ} (h : z.im ≠ 0) : Complex.sin z ≠ 0 := by
  intro hz
  have he : Complex.exp (z*Complex.I) = Complex.exp (-z*Complex.I) := by
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,hz]
    simp
  have h' := congrArg Complex.abs he
  rw [Complex.abs_exp,Complex.abs_exp,Complex.mul_I_re,Complex.mul_I_re,
      Complex.neg_im] at h'
  exact h (by linarith [Real.exp_injective h'])

theorem kernel_nonzero {n : ℝ} (hn : 0 < n) {w z : ℂ} {r : ℝ}
    (hw : r < w.im) (hz : ‖z‖ ≤ r) : kernel n (w+z) ≠ 0 := by
  have a := (abs_le.mp ((Complex.abs_im_le_abs z).trans
    ((Complex.norm_eq_abs z).symm.le.trans hz))).1
  have hb : 0 < (w+z).im := by rw [Complex.add_im]; linarith
  have hwz : w+z ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have h : ((w+z)/(2*(n:ℂ))).im ≠ 0 := by
    rw [show (2*(n:ℂ)) = ((2*n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    exact (div_pos hb (by positivity)).ne'
  rw [kernel,if_neg hwz]
  exact div_ne_zero (sin_ne_off_real h) (div_ne_zero hwz (by exact_mod_cast
    (show (2:ℝ)*n ≠ 0 by positivity)))

theorem sinc_min {n : ℝ} (hn : 501 ≤ n) :
    allowance ≤ ‖kernel n angle‖ := by
  let x := angle/(2*n)
  have ha : 0 < angle := by norm_num [angle]
  have hx : 0 < x := div_pos ha (by positivity)
  have hx0 : x ≤ angle/1002 := by
    exact div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith)
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_pos hx]
    exact hx0.trans (by norm_num [angle])
  have hb := (abs_le.mp (Real.sin_bound hx1)).1
  rw [abs_of_pos hx] at hb
  have hpow : x^2/6 + x^3*(5/96) ≤ angle^2/6000000 := by
    have a := pow_le_pow_left hx.le hx0 2
    have b := pow_le_pow_left hx.le hx0 3
    calc
      _ ≤ (angle/1002)^2/6+(angle/1002)^3*(5/96) := by linarith
      _ ≤ _ := by norm_num [angle]
  have hsin : allowance ≤ Real.sin x/x := by
    rw [le_div_iff hx]
    unfold allowance
    linarith [mul_le_mul_of_nonneg_right hpow hx.le]
  have e : kernel n angle = ((Real.sin x/x : ℝ) : ℂ) := by
    rw [kernel,if_neg (show (angle : ℂ) ≠ 0 by exact_mod_cast ha.ne')]
    dsimp only [x]
    push_cast
    rfl
  rw [e,Complex.norm_real,Real.norm_eq_abs]
  exact hsin.trans (le_abs_self _)

theorem lift_theta {n b : ℝ} (hn : 501 ≤ n) {a : ℂ}
    (bound : ‖kernel n angle * a‖ ≤ b) : ‖a‖ ≤ b / allowance := by
  rw [le_div_iff (show 0 < allowance by norm_num [allowance,angle]),mul_comm]
  rw [norm_mul] at bound
  exact (mul_le_mul_of_nonneg_right (sinc_min hn) (norm_nonneg _)).trans bound

variable {X J : Type*} [MeasurableSpace X] [Fintype J]

/-- The probability law before smoothing may be an empirical law. -/
theorem smoothedObstruction {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ} {n b : ℝ} {W : J → Window}
    (support : ∀ a, x a ∈ Set.Icc (0:ℝ) 1) (hn : 501 ≤ n)
    (hi : ∀ z, Integrable (fun a => phase z (x a)) μ)
    (theta : ‖kernel n angle * phi μ x angle‖ ≤ b)
    (windows : ∀ j, (W j).Valid (fun z =>
      (target * kernel n z ^ 2) * phi μ x z * phi μ x (-z)))
    (high : ∀ j, (W j).r < (W j).w.im)
    (separate : Separator W 1 (179/200) angle (b/allowance)) : False := by
  refine fourierObstruction (fac:=fun z => target * kernel n z^2)
    support (by norm_num) ?_ hi (lift_theta hn theta) windows separate
  intro j v hv
  exact mul_ne_zero (by norm_num [target]) (pow_ne_zero _ (kernel_nonzero
    (by linarith : 0 < n) (high j) hv))

end
end ER01
#print axioms ER01.sin_ne_off_real
#print axioms ER01.kernel_nonzero
#print axioms ER01.sinc_min
#print axioms ER01.lift_theta
#print axioms ER01.smoothedObstruction
