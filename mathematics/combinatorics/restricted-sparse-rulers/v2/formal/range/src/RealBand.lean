import Conclusion

/-! A direct real-variable proof of the unconditional part of External.
Work with the exact Row definitions used by the frozen modules. -/
namespace ER01.Cert.Band
open Real Set intervalIntegral
noncomputable section

lemma phase_re (w t : ℝ) : (phase w t).re = Real.cos (w*t) := by
  simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im,mul_comm]

lemma sym_re (w t : ℝ) : (sym 0 w t).re = Real.cos (w*t) := by
  simp only [sym,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,
    waveC,ContinuousMap.coe_mk,wave,pow_zero,one_mul]
  have E : (phase (-(w:ℂ)) t).re = Real.cos (w*t) := by
    rw [← Complex.ofReal_neg,phase_re,neg_mul,Real.cos_neg]
  simp [Complex.mul_re,phase_re,E]
  ring

lemma debit_re (w t : ℝ) : (debit 0 w t).re = 1 - Real.cos (w*t) := by
  simp [debit,sym_re]

lemma debit_square (w t : ℝ) :
    (debit 0 w t).re = 2 * Real.sin (w*|t|/2)^2 := by
  have E : Real.cos (w*t) = Real.cos (2*(w*|t|/2)) := by
    rw [show 2*(w*|t|/2)=w*|t| by ring]
    rcases le_total 0 t with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p,mul_neg,Real.cos_neg]
  rw [debit_re,E,Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (w*|t|/2)]

lemma delta_exact : delta = target - 2 + 2 * Real.sin angle / angle := by
  have ha : angle ≠ 0 := by norm_num [angle]
  have D (x : ℝ) : HasDerivAt (fun t => Real.sin (angle*t) / angle)
      (Real.cos (angle*x)) x := by
    convert (((hasDerivAt_id' x).const_mul angle).sin.div_const angle) using 1
    field_simp
  have E : (∫ t in (-1:ℝ)..1, Real.cos (angle*t)) =
      Real.sin (angle*1) / angle - Real.sin (angle*(-1)) / angle :=
    integral_eq_sub_of_hasDerivAt (fun x _ => D x)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [delta,base,if_pos rfl,Complex.add_re,Complex.sub_re,
    Complex.ofReal_re,show (2:ℂ).re = 2 by norm_num,length_re]
  simp only [sym_re,E,mul_one,mul_neg,Real.sin_neg]
  ring

theorem delta_pos : 0 < delta := by
  have h := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 23/100) angle_bounds.2 2
  have g : -(975/1000:ℝ) < Real.sin angle := by
    by_contra! p
    have e := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 975/1000)
      (by linarith : 975/1000 ≤ -Real.sin angle) 2
    nlinarith [Real.sin_sq_add_cos_sq angle]
  rw [delta_exact]
  unfold angle at g ⊢
  unfold target
  linarith

lemma sin_stretch {y a : ℝ} (p : 0 ≤ a) (q : a ≤ 1/2)
    (hy : 0 ≤ y) (bound : a*y ≤ 5*π/6) :
    a * |Real.sin y| ≤ Real.sin (a*y) := by
  have unit : a ≤ 1 := by linarith
  by_cases first : y ≤ π/2
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_pos]))]
    simpa using strictConcaveOn_sin_Icc.concaveOn.2
      ⟨le_rfl, pi_pos.le⟩ ⟨hy,by linarith [pi_pos]⟩ (sub_nonneg.mpr unit) p (by ring)
  refine (mul_le_of_le_one_right p (Real.abs_sin_le_one _)).trans ?_
  rcases le_total (a*y) (π/2) with small|large
  · refine (Real.le_sin_mul p unit).trans ?_
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans (mul_nonneg pi_div_two_pos.le p)) small
      (by rw [mul_comm (π/2)]; exact mul_le_mul_of_nonneg_left (le_of_not_ge first) p)
  · refine q.trans ?_
    rw [← Real.sin_pi_div_six,← Real.sin_pi_sub (a*y)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

theorem loss_bound {w t : ℝ} (hw : 2*angle ≤ w) (ht : |t| ≤ span) :
    (angle/w)^2 * (debit 0 w t).re ≤ (debit 0 angle t).re := by
  have ha : 0 < angle := by norm_num [angle]
  have pw : 0 < w := by linarith
  have E : angle/w * (w*|t|/2) = angle*|t|/2 := by field_simp; ring
  have b : angle/w * (w*|t|/2) ≤ 5*π/6 := by
    rw [E]
    unfold span at ht
    unfold angle
    linarith [pi_gt_three]
  have H := sin_stretch (div_nonneg ha.le pw.le)
    ((div_le_iff pw).mpr (by linarith)) (by positivity) b
  rw [E] at H
  have K := pow_le_pow_left (by positivity) H 2
  rw [mul_pow,sq_abs] at K
  rw [debit_square,debit_square]
  linarith

end
end ER01.Cert.Band
#print axioms ER01.Cert.Band.delta_exact
#print axioms ER01.Cert.Band.delta_pos
#print axioms ER01.Cert.Band.loss_bound
