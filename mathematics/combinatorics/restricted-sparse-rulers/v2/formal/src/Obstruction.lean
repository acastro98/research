import Mode

/-! ER01. The adjustable coefficients and their caps are fixed before integration. -/
open MeasureTheory
open scoped BigOperators
namespace ER01
noncomputable section

/-- Positivity of every point is incompatible with a sufficiently
    small integral. An atomic law is allowed. -/
theorem impossibility {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℂ} {b : ℝ}
    (hint : Integrable g μ) (hc : ‖∫ x, g x ∂μ‖ ≤ b)
    (ht : ∀ x, b < (g x).re) : False := by
  let V := fun x => (g x).re - b
  have hp : ∀ x, 0 < V x := fun x => sub_pos.mpr (ht x)
  have he : Function.support V = Set.univ := by
    ext x
    simp [Function.mem_support, (hp x).ne']
  have hi : Integrable (fun x => (g x).re) μ := hint.re
  have pos := (integral_pos_iff_support_of_nonneg
    (show 0 ≤ V from fun x => (hp x).le)
    (hi.sub (integrable_const b))).mpr (by rw [he,measure_univ]; simp)
  have irr : (∫ x, (g x).re ∂μ) = (∫ x, g x ∂μ).re := integral_re hint
  dsimp only [V] at pos
  rw [integral_sub hi (integrable_const b), irr, integral_const,measure_univ] at pos
  simp at pos
  rw [Complex.norm_eq_abs] at hc
  exact (not_lt.mpr ((Complex.re_le_abs _).trans hc)) pos

def fee (f h c : ℂ) (η rate a d : ℝ) :=
  ‖c‖*cost f h η rate + d*(cost f h η rate + a*‖f*h‖)

def score (f h m c U : ℂ) (z η rate a d : ℝ) : ℝ :=
  (c*(nominal f h z + f*h*m) + U*nominal f h z).re - fee f h c η rate a d

theorem score_le {f h m U X : ℂ} {z η rate a d : ℝ} (c : ℂ)
    (hu : ‖U‖ ≤ d) (hm : ‖m‖ ≤ a)
    (he : ‖X - (nominal f h z + f*h*m)‖ ≤ cost f h η rate) :
    score f h m c U z η rate a d ≤ ((c+U)*X).re := by
  let F := nominal f h z
  let Y := F + f*h*m
  have E : ‖Y-X‖ ≤ cost f h η rate := by rw [norm_sub_rev]; exact he
  have near : ‖F-X‖ ≤ cost f h η rate + a*‖f*h‖ := by
    rw [show F-X = (Y-X)-f*h*m by dsimp [Y]; ring]
    refine (norm_sub_le _ _).trans (add_le_add E ?_)
    rw [norm_mul (f*h),mul_comm a]
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)
  have pay : ‖c*Y + U*F - (c+U)*X‖ ≤ fee f h c η rate a d := by
    rw [show c*Y+U*F-(c+U)*X = c*(Y-X) + U*(F-X) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul c,norm_mul U]
    exact add_le_add (mul_le_mul_of_nonneg_left E (norm_nonneg _))
      (mul_le_mul hu near (norm_nonneg _) ((norm_nonneg _).trans hu))
  have re := Complex.re_le_abs (c*Y + U*F - (c+U)*X)
  rw [← Complex.norm_eq_abs,Complex.sub_re] at re
  exact sub_le_comm.mp (re.trans pay)

theorem obstruction {X J : Type*} [MeasurableSpace X] [Fintype J]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {W : J → X → ℂ} {k : J → ℂ} {P : J → X → ℝ}
    {g : X → ℂ} {C : ℂ} {b : ℝ}
    (hg : Integrable g μ) (theta : ‖∫ x, g x ∂μ‖ ≤ b)
    (hi : ∀ j, Integrable (W j) μ)
    (zero : ∀ j, (∫ x, W j x ∂μ) = 0)
    (bounded : ∀ j x, P j x ≤ (k j * W j x).re)
    (dual : ∀ x, ‖C‖ * b < (C * g x).re + ∑ j, P j x) :
    False := by
  let A (j : J) (x : X) := k j * W j x
  let V (x : X) := C * g x + ∑ j, A j x
  have ia : ∀ j ∈ (Finset.univ : Finset J), Integrable (A j) μ :=
    fun j _ => (hi j).const_mul _
  have iv : Integrable V μ := (hg.const_mul C).add (integrable_finset_sum _ ia)
  have bv : ‖∫ x, V x ∂μ‖ ≤ ‖C‖*b := by
    dsimp only [V]
    rw [integral_add (hg.const_mul C) (integrable_finset_sum _ ia),
      integral_finset_sum _ ia, integral_mul_left]
    have za : ∀ j, (∫ x, A j x ∂μ) = 0 := by
      intro j
      dsimp only [A]
      rw [integral_mul_left, zero, mul_zero]
    simp only [za,Finset.sum_const_zero,add_zero,norm_mul]
    exact mul_le_mul_of_nonneg_left theta (norm_nonneg _)
  apply impossibility iv bv
  intro x
  refine lt_of_lt_of_le (dual x) ?_
  change _ ≤ (C * g x + ∑ j, A j x).re
  have hsum : (∑ j, A j x).re = ∑ j, (A j x).re :=
    map_sum Complex.reAddGroupHom _ _
  rw [Complex.add_re, hsum]
  exact add_le_add_left (Finset.sum_le_sum (fun j _ => bounded j x)) _

end
end ER01
#print axioms ER01.impossibility
#print axioms ER01.score_le
#print axioms ER01.obstruction
