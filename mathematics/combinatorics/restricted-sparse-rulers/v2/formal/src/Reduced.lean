import Reflection
import LagDerivative
import Application

/-! No differentiability or root hypotheses enter the external tests. -/
open MeasureTheory
open Complex (I)
namespace ER01
noncomputable section

def Window.Settings (W : Window) : Prop :=
  W.b ≠ 0 ∧ 0 ≤ W.r ∧ W.r < W.w.im ∧ 0 ≤ W.a ∧ 0 ≤ W.g ∧ 0 ≤ W.J ∧
  0 ≤ W.ρ ∧ W.ρ < 1 ∧ 1 < (1-W.ρ)*Real.exp W.r ∧
  W.g*W.ρ + W.J/(1-W.ρ)*W.ρ^2/2 ≤ W.η ∧
  W.a + W.η < W.ρ ∧ W.g + W.J/(1-W.ρ)*W.ρ < 1 ∧
  SquareRule W.ρ (W.p+W.η) W.z W.R ∧ W.R+cubic W.ρ ≤ W.rate

def Window.Bounds (W : Window) (G D D₂ : ℂ → ℂ) : Prop :=
  W.Settings ∧ W.m = -G W.w / W.b ∧ ‖W.m‖ ≤ W.a ∧ |W.m.re| ≤ W.p ∧
  ‖1 - D W.w / W.b‖ ≤ W.g ∧
  (∀ v, ‖v‖ ≤ W.r → ‖(D₂ (W.w+v) + I * D (W.w+v))/W.b‖ ≤ W.J)

theorem Window.valid_of_bounds {W : Window} {G D D₂ : ℂ → ℂ}
    (bounds : W.Bounds G D D₂)
    (diff : ∀ z, HasDerivAt G (D z) z)
    (diff' : ∀ z, HasDerivAt D (D₂ z) z) : W.Valid G := by
  obtain ⟨settings,hm,ha,strip,hg,curve⟩ := bounds
  obtain ⟨hb,_,_,_,_,hJ,p,q,logr,err,size,shrink,rule,budget⟩ := settings
  refine ⟨⟨p,q,logr,ha,strip,rule,budget⟩,?_⟩
  apply diskRoot (D:=slope D W.w W.b) (D₂:=bend D D₂ W.w W.b)
    hb p q ha hJ _ _ _ _ _ err size shrink
  · simpa only [slope,travel_zero,add_zero,den_zero,div_one] using hg
  · rw [travel_zero,add_zero,zero_sub,hm,neg_div]
  · intro z hz
    exact slope_deriv (hz.trans_lt q) diff
  · intro z hz
    exact bend_deriv (hz.trans_lt q) diff'
  · intro z hz
    exact bend_bound q hz logr curve

/-- The outstanding numerical/analytic input. Only the lag law, scalar
bounds, phase tests and affine separators occur. No mark law appears. -/
def IntegralTest : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (m : Measure T) [IsFiniteMeasure m]
    (t ρ : T → ℝ), Admissible m t ρ →
    fromLag m t ρ 0 = target →
    (∀ z, fromLag m t ρ (-z) = fromLag m t ρ z) →
    0 ≤ (fromLag m t ρ angle).re →
    ∃ (d : ℕ) (W : Fin d → Window),
      (∀ j, (W j).Bounds (fromLag m t ρ) (moment m t ρ 1) (moment m t ρ 2)) ∧
      FirstBit W (179/200) angle (Real.sqrt ((fromLag m t ρ angle).re/target)/allowance)

theorem lag_of_integral (test : IntegralTest) : LagTest := by
  intro T _ m _ t ρ law mass even theta
  obtain ⟨d,W,windows,sep⟩ := test T m t ρ law mass even theta
  refine ⟨d,W,?_,fun j => (windows j).1.2.2.1,reflect_separator sep⟩
  intro j
  apply Window.valid_of_bounds (windows j)
  · intro z
    simpa only [zero_moment] using moment_deriv law 0 z
  · exact moment_deriv law 1

/-- All positive integer spans, conditional only on the integral test. -/
theorem discrete_from_integral (test : IntegralTest) {n : ℕ} (hn : 1 ≤ n) :
    1949/800*(n:ℝ) < (F n:ℝ)^2 :=
  finite_ruler (lag_of_integral test) hn

/-- The measure statement in probability normalization for an arbitrary
measurable location, conditional only on the same integral test. -/
theorem continuous_from_integral (test : IntegralTest)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ} (hx : Measurable x) (supp : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (R : ℝ)
    (dominates : ∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
       (∫ v in (-1:ℝ)..1, f v) ≤ R * differences μ x f) :
    1949/800 < R :=
  supported_bound (lag_of_integral test) hx supp R dominates

end
end ER01
#print axioms ER01.Window.valid_of_bounds
#print axioms ER01.lag_of_integral
#print axioms ER01.discrete_from_integral
#print axioms ER01.continuous_from_integral
