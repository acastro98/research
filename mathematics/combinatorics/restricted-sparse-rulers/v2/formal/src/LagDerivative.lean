import LagTest
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
ER01. Compute the derivatives of the actual lag integral under its
compact support assumption. No density or smoothness of the lag law.
-/
open MeasureTheory
open Complex (I exp)

namespace ER01
noncomputable section
variable {T : Type} [MeasurableSpace T] {m : Measure T} {t ρ : T → ℝ}

def wave (j : ℕ) (z : ℂ) (v : ℝ) : ℂ := (I*(v:ℂ))^j * phase z v

def moment (m : Measure T) (t ρ : T → ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ u, (ρ u:ℂ)*wave j z (t u) ∂m

def waveBound (j : ℕ) (z : ℂ) : ℝ :=
  span^j * Real.exp (span * (‖z‖+1))

lemma wave_cont (j : ℕ) (z : ℂ) : Continuous (wave j z) := by
  unfold wave phase
  have v := continuous_const (y:=I) |>.mul Complex.continuous_ofReal
  exact (v.pow _).mul ((v.mul continuous_const).cexp)

lemma wave_bound (j : ℕ) {z z₀ : ℂ} {v : ℝ} (hv : |v| ≤ span)
    (hz : z ∈ Metric.ball z₀ 1) : ‖wave j z v‖ ≤ waveBound j z₀ := by
  have h0 : 0 ≤ span := by norm_num [span]
  have hz0 : ‖z‖ ≤ ‖z₀‖+1 := by
    have hh := norm_sub_norm_le z z₀
    rw [Metric.mem_ball,dist_eq_norm] at hz
    linarith
  have hb : (I*(v:ℂ)*z).re ≤ span*(‖z₀‖+1) := by
    apply le_trans (Complex.re_le_abs _)
    rw [← Complex.norm_eq_abs,norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hv hz0 (norm_nonneg _) h0
  rw [wave,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,phase,Complex.norm_eq_abs,Complex.abs_exp]
  exact mul_le_mul (pow_le_pow_left (abs_nonneg _) hv _) (Real.exp_le_exp.mpr hb)
    (Real.exp_pos _).le (pow_nonneg h0 _)

lemma moment_meas (h : Admissible m t ρ) (j : ℕ) (z : ℂ) :
    AEStronglyMeasurable (fun u => (ρ u:ℂ)*wave j z (t u)) m := by
  have l := Complex.continuous_ofReal.comp_aestronglyMeasurable h.2.1.aestronglyMeasurable
  exact l.mul ((wave_cont j z).measurable.comp h.1).aestronglyMeasurable

lemma moment_int (h : Admissible m t ρ) (j : ℕ) (z : ℂ) :
    Integrable (fun u => (ρ u:ℂ)*wave j z (t u)) m := by
  apply (h.2.1.norm.mul_const (waveBound j z)).mono' (moment_meas h j z)
  filter_upwards [h.2.2.1] with u hu
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (wave_bound j hu.1 (Metric.mem_ball_self zero_lt_one))
    (norm_nonneg _)

theorem moment_deriv (h : Admissible m t ρ) (j : ℕ) (z : ℂ) :
    HasDerivAt (moment m t ρ j) (moment m t ρ (j+1) z) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (F:=fun a u => (ρ u:ℂ)*wave j a (t u))
     (F':=fun a u => (ρ u:ℂ)*wave (j+1) a (t u))
     zero_lt_one (Filter.eventually_of_forall (moment_meas h j))
     (moment_int h j z) (moment_meas h (j+1) z) ?_
     (h.2.1.norm.mul_const (waveBound (j+1) z)) ?_).2
  · filter_upwards [h.2.2.1] with u hu
    intro a ha
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (wave_bound (j+1) hu.1 ha) (norm_nonneg _)
  · apply Filter.eventually_of_forall
    intro u a _
    have H := ((((hasDerivAt_id' a).const_mul (I*(t u:ℂ))).cexp).const_mul
      ((I*(t u:ℂ))^j)).const_mul (ρ u:ℂ)
    unfold wave phase
    convert H using 1
    dsimp only
    rw [pow_succ]
    ring

lemma zero_moment (m : Measure T) (t ρ : T → ℝ) :
    moment m t ρ 0 = fromLag m t ρ := by
  funext z
  simp [moment,fromLag,wave]

end
end ER01
#print axioms ER01.moment_deriv
