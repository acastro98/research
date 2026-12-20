import Grid
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-!
ER01. Direct interval computation of the complex Fourier transform
of each unit tent. This includes nonreal frequencies and zero.
-/
open Set MeasureTheory intervalIntegral
open Complex (I exp)

namespace ER01
noncomputable section

def atomTent (q : ℂ) (u : ℝ) : ℂ := (tent u : ℂ) * exp (q*u)

lemma atom_cont (q : ℂ) : Continuous (atomTent q) := by
  unfold atomTent tent
  exact (Complex.continuous_ofReal.comp
    ((continuous_const.sub continuous_id.abs).max continuous_const)).mul
    (continuous_const.mul Complex.continuous_ofReal).cexp

lemma affint (a b : ℝ) (s q : ℂ) (hq : q ≠ 0) :
    (∫ x in a..b, (1+s*x) * exp (q*x)) =
      ((q*(1+s*b)-s)*exp (q*b))/q^2 - ((q*(1+s*a)-s)*exp (q*a))/q^2 := by
  let F (z : ℂ) := ((q*(1+s*z)-s)*exp (q*z))/q^2
  have H (x : ℝ) : HasDerivAt (fun t : ℝ => F t) ((1+s*x) * exp (q*x)) x := by
    have d := hasDerivAt_id' (x:ℂ)
    have h := (((((d.const_mul s).const_add 1).const_mul q).sub_const s).mul
      ((d.const_mul q).cexp)).div_const (q^2)
    convert h.comp_ofReal using 1
    field_simp
    ring
  exact integral_eq_sub_of_hasDerivAt (fun x _ => H x)
    (((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul
     (continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable _ _)

lemma affzero (a b : ℝ) (s : ℂ) :
    (∫ x in a..b, ((1:ℂ)+s*x)) =
      (b+s*b*b/2) - (a+s*a*a/2) := by
  let F (z : ℂ) := z+s*z*z/2
  have H (x : ℝ) : HasDerivAt (fun t : ℝ => F t) (1+s*x) x := by
    have d := hasDerivAt_id' (x:ℂ)
    have h := d.add (((d.const_mul s).mul d).div_const 2)
    convert h.comp_ofReal using 1
    ring
  exact integral_eq_sub_of_hasDerivAt (fun x _ => H x)
    ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)

lemma tent_halves (q : ℂ) :
    (∫ x in (-1:ℝ)..1, atomTent q x) =
    (∫ x in (-1:ℝ)..0, (1+(1:ℂ)*x) * exp (q*x)) +
    (∫ x in (0:ℝ)..1, (1+(-1:ℂ)*x) * exp (q*x)) := by
  rw [← integral_add_adjacent_intervals ((atom_cont q).intervalIntegrable (-1) 0)
     ((atom_cont q).intervalIntegrable 0 1)]
  congr 1
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    dsimp only [atomTent,tent]
    rw [abs_of_nonpos hx.2, max_eq_left (by linarith [hx.1])]
    push_cast
    ring
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    dsimp only [atomTent,tent]
    rw [abs_of_nonneg hx.1, max_eq_left (by linarith [hx.2])]
    push_cast
    ring

lemma tent_raw {q : ℂ} (hq : q ≠ 0) :
    (∫ x in (-1:ℝ)..1, atomTent q x) = (exp q+exp (-q)-2)/q^2 := by
  rw [tent_halves,affint _ _ _ _ hq,affint _ _ _ _ hq]
  push_cast
  simp only [mul_zero,mul_one,mul_neg,Complex.exp_zero]
  ring

lemma tent_unit : (∫ x in (-1:ℝ)..1, atomTent 0 x) = 1 := by
  rw [tent_halves]
  simp only [zero_mul,Complex.exp_zero,mul_one]
  rw [affzero,affzero]
  push_cast
  ring

lemma trig_tent {z : ℂ} (hz : z ≠ 0) :
    (exp (2*z*I)+exp (-(2*z*I))-2)/(2*z*I)^2 = (Complex.sin z/z)^2 := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg,Complex.cos_two_mul, div_pow, Complex.sin_sq,mul_pow, Complex.I_sq]
  field_simp
  ring

theorem kernel_tent {n : ℝ} (hn : 0 < n) (z : ℂ) :
    (∫ x in (-1:ℝ)..1, atomTent (I*z/n) x) = kernel n z ^ 2 := by
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hz : z = 0
  · subst z
    simp only [mul_zero,zero_div,tent_unit,kernel, if_true,one_pow]
  rw [kernel,if_neg hz,tent_raw (div_ne_zero (mul_ne_zero Complex.I_ne_zero hz) he)]
  have he' : z/(2*(n:ℂ)) ≠ 0 := div_ne_zero hz (mul_ne_zero (by norm_num) he)
  rw [← trig_tent he',show I*z/(n:ℂ) = 2*(z/(2*n))*I by field_simp; ring]

end
end ER01
#print axioms ER01.kernel_tent
