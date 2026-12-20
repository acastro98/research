import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
ER01. Core analytic lemmas for the conditional displacement argument.
No reference to a floating-point solution.
-/
open MeasureTheory
open scoped BigOperators NNReal

namespace ER01
noncomputable section

/-- The factor 1/2 is important in the finite tests. -/
theorem expTail (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 / 2 * Real.exp ‖z‖ := by
  have E : HasSum (fun n : ℕ => z ^ n / n.factorial) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable ℂ z).hasSum
  have R : HasSum (fun n : ℕ => ‖z‖ ^ n / n.factorial) (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable ℝ ‖z‖).hasSum
  have H := (hasSum_nat_add_iff' 2).mpr E
  have H' : (∑' n : ℕ, z ^ (n + 2) / ↑(n + 2).factorial) =
      Complex.exp z - 1 - z := by
    convert H.tsum_eq using 1
    simp [Finset.sum_range_succ, sub_add_eq_sub_sub]
  rw [← H']
  apply tsum_of_norm_bounded (R.mul_left (‖z‖ ^ 2 / 2))
  intro i
  simp only [norm_div, norm_pow, RCLike.norm_natCast, pow_add, norm_mul]
  have hi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hx : (2 : ℝ) * i.factorial ≤ (i+2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    calc
      _ = 2 * (1 * (i.factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (mul_le_mul_of_nonneg_right (by simp) hi.le) (by positivity) (by positivity)
  rw [div_mul_div_comm, mul_comm (‖z‖ ^ i)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hx

/-- A displacement with both a disk bound and a common linear predictor. -/
theorem displacement {G : ℂ → ℂ} {w b m : ℂ} {r a η : ℝ} {K : ℝ≥0}
    (hb : b ≠ 0) (hr : 0 ≤ r) (ha : ‖m‖ ≤ a) (hsize : a + η < r)
    (hK : K < 1)
    (train : ∀ z : ℂ, ‖z‖ ≤ r → ‖z - G (w + z) / b - m‖ ≤ η)
    (lip : ∀ z u : ℂ, ‖z‖ ≤ r → ‖u‖ ≤ r →
      dist (z - G (w + z) / b) (u - G (w + u) / b) ≤ (K : ℝ) * dist z u) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ ‖z - m‖ ≤ η ∧ G (w + z) = 0 := by
  let T (z : ℂ) := z - G (w + z) / b
  let S := Metric.closedBall (0 : ℂ) r
  have mem : ∀ z, z ∈ S ↔ ‖z‖ ≤ r := by
    intro z
    simp [S, Metric.mem_closedBall]
  have stable : Set.MapsTo T S S := by
    intro z hz
    rw [mem]
    calc
      ‖T z‖ ≤ ‖T z - m‖ + ‖m‖ := by simpa using norm_add_le (T z - m) m
      _ ≤ η + a := add_le_add (train z ((mem z).mp hz)) ha
      _ ≤ r := by linarith
  have contr : ContractingWith K (Set.MapsTo.restrict T S S stable) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact lip x.val y.val ((mem _).mp x.property) ((mem _).mp y.property)
  have hc : IsComplete S := Metric.isClosed_ball.isComplete
  obtain ⟨z,hz,hfix,_⟩ := contr.exists_fixedPoint' hc stable
    (Metric.mem_closedBall_self hr) (edist_ne_top _ _)
  have normz := (mem z).mp hz
  have close : ‖T z - m‖ ≤ η := train z normz
  change T z = z at hfix
  rw [hfix] at close
  have hdiv : G (w + z) / b = 0 := sub_eq_self.mp hfix
  exact ⟨z, normz, close, (div_eq_zero_iff.mp hdiv).resolve_right hb⟩

end
end ER01
#print axioms ER01.expTail
#print axioms ER01.displacement
