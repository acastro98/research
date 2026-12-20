import Ruler
import Smoothing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

/-!
ER01. A direct, finite Fourier estimate covers the entire short range.
There is no certificate hypothesis for this part.
-/
open Finset Real
namespace ER01
noncomputable section

lemma angle_bounds : 972/1000 ≤ -sin angle ∧ 23/100 ≤ -cos angle := by
  let u := 3 * π / 2 - angle
  have hu : 234/1000 ≤ u := by dsimp only [u, angle]; have h := Real.pi_gt_31415; norm_num at h; linarith
  have hv : u ≤ 235/1000 := by dsimp only [u, angle]; have h := Real.pi_lt_31416; norm_num at h; linarith
  have h0 : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 234/1000).trans hu
  have hx : |u| ≤ 1 := by rw [abs_of_nonneg h0]; exact hv.trans (by norm_num)
  have hs := (abs_le.mp (sin_bound hx)).1
  rw [abs_of_nonneg h0] at hs
  rw [show angle = π/2-u+π by dsimp only [u]; ring,
    sin_add_pi,cos_add_pi,sin_pi_div_two_sub,cos_pi_div_two_sub,neg_neg,neg_neg]
  constructor
  · linarith [one_sub_sq_div_two_le_cos (x:=u), pow_le_pow_left h0 hv 2]
  · linarith [pow_le_pow_left h0 hv 3, pow_le_pow_left h0 hv 4]

lemma telescope (x : ℝ) (n : ℕ) :
    2 * sin x * ∑ k ∈ range n, cos (2*x*((k:ℝ)+1)) =
      sin (2*x*n) * cos x + (cos (2*x*n) - 1)*sin x := by
  let f (k : ℕ) := sin (2*x*k+x)
  calc
    _ = ∑ k ∈ range n, (f (k+1) - f k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp [f]
      rw [sin_sub_sin]
      push_cast
      rw [show (2*x*((k:ℝ)+1)+x-(2*x*k+x))/2 = x by ring,
          show (2*x*((k:ℝ)+1)+x+(2*x*k+x))/2 = 2*x*(k+1) by ring]
    _ = _ := by
      rw [sum_range_sub]
      dsimp [f]
      rw [sin_add (2*x*n)]
      push_cast
      ring_nf

lemma short_trig {n : ℝ} (hn : 2 ≤ n) (hu : n ≤ 500) {x : ℝ}
    (eq : 2*x*n = angle) :
    (target*n - 2*n - 1 + cos angle)*sin x < -sin angle * cos x := by
  have hx : x = angle / (2*n) := (eq_div_iff (by positivity)).mpr (by linarith)
  have hp : 0 < angle := by norm_num [angle]
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ angle/4 := hx.le.trans
    (div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith))
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by
    unfold angle at hx1; linarith [Real.pi_gt_three])
  let D := 2*n/angle - x/2
  have hD : 0 ≤ D := by
    dsimp only [D, angle]
    unfold angle at hx1
    linarith
  have hc : D * sin x ≤ cos x := by
    calc
      _ ≤ D * x := mul_le_mul_of_nonneg_left (sin_le hx0.le) hD
      _ = 1 - x^2/2 := by
        dsimp only [D]
        field_simp
        nlinarith
      _ ≤ _ := one_sub_sq_div_two_le_cos
  have hnum : target*n - 2*n - 1 + cos angle < (972/1000)*D := by
    have H := angle_bounds.2
    by_cases small : n ≤ 100
    · dsimp only [D, angle, target]
      unfold angle at hx1 H
      linarith
    · have h2 : x ≤ angle/200 := hx.le.trans
        (div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith))
      dsimp only [D, angle, target]
      unfold angle at h2 H
      linarith
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hnum hs)
  rw [mul_assoc]
  exact mul_le_mul angle_bounds.1 hc (mul_nonneg hD hs.le)
    ((by norm_num : (0:ℝ) ≤ 972/1000).trans angle_bounds.1)

theorem short_ruler {n : ℕ} {A : Finset ℕ}
    (hn : 1 ≤ n) (hu : n ≤ 500) (h : Covers n A) :
    target*n < (A.card:ℝ)^2 := by
  by_cases small : n = 1
  · subst n
    have hh := leech h angle
    simp at hh
    unfold target
    push_cast
    linarith [angle_bounds.2]
  have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  let x := angle/(2*n)
  have p : 0 < angle := by norm_num [angle]
  have hx : 0 < x := div_pos p (by positivity)
  have ux : x ≤ angle/4 := div_le_div_of_nonneg_left p.le (by norm_num) (by linarith)
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by
    unfold angle at ux; linarith [Real.pi_gt_three])
  have eq : 2*x*n = angle := by dsimp [x]; field_simp; ring
  have H := leech h (2*x)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at H
  have T := telescope x n
  rw [eq] at T
  have J := short_trig h2 (by exact_mod_cast hu) eq
  apply lt_of_lt_of_le _ H
  apply lt_of_mul_lt_mul_right _ hs.le
  linarith

theorem short_F {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 500) :
    target*n < (F n:ℝ)^2 := by
  obtain ⟨A,hA,h⟩ := minimizer n
  rw [← h]
  exact short_ruler hn hu (mem_restricted.mp hA).2

end
end ER01
#print axioms ER01.angle_bounds
#print axioms ER01.telescope
#print axioms ER01.short_trig
#print axioms ER01.short_ruler
#print axioms ER01.short_F
