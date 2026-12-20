import Pointwise

/-! Conditional reduction to pointwise scalar statements on known functions. -/
namespace ER01.Cert
open MeasureTheory
noncomputable section

theorem integral_of_pointwise (test : PointTest) : IntegralTest := by
  intro T _ m _ t ρ h mass even theta
  let L := excess h
  have E (z : ℂ) : eval L (signal 0 z) = fromLag m t ρ z := by
    simpa only [zero_moment] using signal_eval h mass even 0 z
  let x := (eval L (coord 25)).re
  let y := (eval L (coord 57)).re
  let σ := (eval L slack).re
  have ok : Matches L x y σ :=
    ⟨fun _ hf => excess_positive h hf,test.1,by rw [E]; exact theta,rfl,rfl,rfl⟩
  obtain ⟨d,W,disks,words⟩ := test.2.2.2 x y σ
    (coord_range ok test.2.1) (coord_range ok test.2.2.1) ok.slack_range
  refine ⟨d,fun j => center L (W j),?_,?_⟩
  · intro j
    exact disk_sound ok E (signal_eval h mass even 1) (signal_eval h mass even 2) (disks j)
  · have eq : price σ = Real.sqrt ((fromLag m t ρ angle).re/target)/allowance := by
      rw [price,ok.room,E]
    rw [← eq]
    exact words_sound ok words

theorem discrete (test : PointTest) {n : ℕ} (hn : 1 ≤ n) :
    1949/800*(n:ℝ) < (F n:ℝ)^2 :=
  discrete_from_integral (integral_of_pointwise test) hn

theorem supported (test : PointTest)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ} (hx : Measurable x) (supp : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (R : ℝ)
    (dominates : ∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
       (∫ v in (-1:ℝ)..1, f v) ≤ R * differences μ x f) :
    1949/800 < R :=
  continuous_from_integral (integral_of_pointwise test) hx supp R dominates

end
end ER01.Cert
#print axioms ER01.Cert.integral_of_pointwise
#print axioms ER01.Cert.discrete
#print axioms ER01.Cert.supported
