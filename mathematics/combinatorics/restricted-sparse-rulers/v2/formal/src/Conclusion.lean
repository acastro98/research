import Layout

/-! The precise external certificate statement and the proved implications.
The file Layout encodes cuts and prefix shapes only. -/
namespace ER01.Cert
open Filter Topology MeasureTheory
noncomputable section

def Certificate := External layout

theorem certificate_finite (h : Certificate) {n : ℕ} {A : Finset ℕ}
    (hn : 1 ≤ n) (ha : IsRuler n A) :
    1949*n < 800*A.card^2 :=
  finite_global (projected_of_cover h) hn ha

theorem certificate_continuous (h : Certificate)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ} (hx : Measurable x) (supp : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (R : ℝ)
    (dominates : ∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
       (∫ v in (-1:ℝ)..1, f v) ≤ R * differences μ x f) :
    1949/800 < R :=
  supported_global (projected_of_cover h) hx supp R dominates

theorem certificate_uniform (h : Certificate) :
    ∃ B : ℝ, 1949/800 < B ∧ ∀ n : ℕ, 1 ≤ n → B ≤ (F n:ℝ)^2/n :=
  uniform_global (projected_of_cover h)

theorem certificate_limit (h : Certificate) {c : ℝ}
    (lim : Tendsto (fun n : ℕ => (F n:ℝ)/Real.sqrt n) atTop (𝓝 c)) :
    1949/800 < c^2 :=
  strict_global_limit (projected_of_cover h) lim

end
end ER01.Cert
#print ER01.Cert.Certificate
#check ER01.Cert.certificate_finite
#check ER01.Cert.certificate_continuous
#check ER01.Cert.certificate_uniform
#check ER01.Cert.certificate_limit
#print axioms ER01.Cert.certificate_finite
#print axioms ER01.Cert.certificate_continuous
#print axioms ER01.Cert.certificate_uniform
#print axioms ER01.Cert.certificate_limit
