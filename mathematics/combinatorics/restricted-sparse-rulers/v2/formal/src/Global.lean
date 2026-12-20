import Project
import Bernstein

/-! ER01. The scalar and control inequalities in Cert.ProjectedTest are
external. No Boolean answer, numerical file, limit-existence theorem or
unproved proposition is introduced as a Lean axiom. -/
namespace ER01
open Finset MeasureTheory Filter Topology
noncomputable section

/-- All marks are natural numbers in the closed interval. A distance is
realized by two marks satisfying an addition identity, even at zero. -/
def IsRuler (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ n) ∧ (∀ k ≤ n, ∃ i ∈ A, ∃ j ∈ A, i+k=j)

theorem exact_restriction {n : ℕ} {A : Finset ℕ} :
    IsRuler n A ↔ A ∈ restricted n := by
  rw [mem_restricted]
  constructor
  · rintro ⟨upto,distances⟩
    constructor
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ.mpr (upto a ha))
    · intro k hk
      obtain ⟨i,hi,j,hj,d⟩ := distances k hk
      exact ⟨i,hi,j,hj,by omega⟩
  · rintro ⟨subset,distances⟩
    refine ⟨fun a ha => Nat.le_of_lt_succ (mem_range.mp (subset ha)),?_⟩
    intro k hk
    obtain ⟨i,hi,j,hj,d⟩ := distances k hk
    by_cases h : k=0
    · exact ⟨i,hi,i,hi,by simp [h]⟩
    · exact ⟨i,hi,j,hj,by omega⟩

theorem exact_minimum (n : ℕ) :
    (∃ A, IsRuler n A ∧ A.card = F n) ∧
    ∀ A, IsRuler n A → F n ≤ A.card := by
  obtain ⟨A,hA,h⟩ := minimizer n
  refine ⟨⟨A,exact_restriction.mpr hA,h⟩,?_⟩
  intro B hB
  exact min'_le _ _ (mem_image.mpr ⟨B,exact_restriction.mp hB,rfl⟩)

theorem finite_global (e : Cert.ProjectedTest) {n : ℕ} {A : Finset ℕ}
    (hn : 1 ≤ n) (ha : IsRuler n A) :
    1949*n < 800*A.card^2 := by
  have P := Cert.discrete (Cert.point_of_projected e) hn
  have L : (F n:ℝ) ≤ A.card := by exact_mod_cast (exact_minimum n).2 A ha
  have H := pow_le_pow_left (Nat.cast_nonneg _) L 2
  exact_mod_cast (show (1949:ℝ)*n < 800*(A.card:ℝ)^2 by linarith)

theorem finite_minimum (e : Cert.ProjectedTest) {n : ℕ} (hn : 1 ≤ n) :
    (1949:ℝ)/800*n < (F n:ℝ)^2 :=
  Cert.discrete (Cert.point_of_projected e) hn

theorem supported_global (e : Cert.ProjectedTest)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ} (hx : Measurable x) (supp : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (R : ℝ)
    (dominates : ∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
       (∫ v in (-1:ℝ)..1, f v) ≤ R * differences μ x f) :
    1949/800 < R :=
  Cert.supported (Cert.point_of_projected e) hx supp R dominates

theorem uniform_global (e : Cert.ProjectedTest) :
    ∃ B : ℝ, 1949/800 < B ∧ ∀ n : ℕ, 1 ≤ n → B ≤ (F n:ℝ)^2/n :=
  Asym.uniform_square (Cert.point_of_projected e)

theorem strict_global_limit (e : Cert.ProjectedTest) {c : ℝ}
    (lim : Tendsto (fun n : ℕ => (F n:ℝ)/Real.sqrt n) atTop (𝓝 c)) :
    1949/800 < c^2 := by
  have p := Asym.strict_limit (Cert.point_of_projected e) lim
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1949/800)
  nlinarith [Real.sqrt_nonneg ((1949:ℝ)/800)]

end
end ER01
#print ER01.IsRuler
#print ER01.F
#print ER01.Cert.ProjectedTest
#print ER01.Cert.ProjectedDisk
#print ER01.Cert.GridWords
#print ER01.Window.Settings
#check ER01.exact_minimum
#check ER01.finite_global
#check ER01.supported_global
#check ER01.uniform_global
#check ER01.strict_global_limit
#print axioms ER01.exact_restriction
#print axioms ER01.exact_minimum
#print axioms ER01.short_ruler
#print axioms ER01.finite_global
#print axioms ER01.finite_minimum
#print axioms ER01.supported_global
#print axioms ER01.uniform_global
#print axioms ER01.strict_global_limit
