import RealBand

/-! No external positivity or coverage assumptions remain in these implications.
The row inequalities on every single rectangle still have to be supplied. -/
namespace ER01.Cert.Band
open Filter Topology MeasureTheory
noncomputable section

theorem coordinate {w : ℝ} (hw : 2*angle ≤ w) : Covered w := by
  have P (t : ℝ) : 0 ≤ (angle/w)^2 * (debit 0 w t).re := by
    rw [debit_square]
    positivity
  have D := delta_pos
  constructor
  · constructor
    · norm_num [plain,coord]
    · intro t _
      simp only [plain,coord,Prod.snd_sub,Prod.fst_sub,ContinuousMap.sub_apply,
        ContinuousMap.smul_apply,ContinuousMap.zero_apply,smul_eq_mul,Complex.sub_re,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,zero_mul,sub_zero]
      rw [← mul_nonneg_iff_of_pos_left D]
      convert add_nonneg (P t) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/500)
        (debit_nonneg t)) using 1
      generalize (angle/w)^2 = k
      field_simp [D.ne']
      ring
  · constructor
    · norm_num [plain,coord]
    · intro t ht
      simp only [plain,coord,Prod.snd_sub,Prod.fst_sub,ContinuousMap.sub_apply,
        ContinuousMap.smul_apply,ContinuousMap.zero_apply,smul_eq_mul,Complex.sub_re,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,zero_mul,sub_zero]
      rw [← mul_nonneg_iff_of_pos_left D]
      have h := loss_bound hw ht
      have n := debit_nonneg t
      have E : 0 ≤ -(angle/w)^2*(debit 0 w t).re + 501/500*(debit 0 angle t).re := by
        linarith
      convert E using 1
      generalize (angle/w)^2 = k
      field_simp [D.ne']
      ring

def LocalChecks : Prop :=
  Obligations layout (units (-2000000)) (units 1002000000)
    (units (-2000000)) (units 1002000000)

theorem certificate (h : LocalChecks) : Certificate :=
  ⟨delta_pos,coordinate (by norm_num [angle]),coordinate (by norm_num [angle]),h⟩

theorem only_boxes : Certificate ↔ LocalChecks :=
  ⟨fun h => h.2.2.2, certificate⟩

theorem finite (h : LocalChecks) {n : ℕ} {A : Finset ℕ}
    (hn : 1 ≤ n) (ha : IsRuler n A) :
    1949*n < 800*A.card^2 := certificate_finite (certificate h) hn ha

theorem continuous (h : LocalChecks)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ} (hx : Measurable x) (supp : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (R : ℝ)
    (dom : ∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
       (∫ v in (-1:ℝ)..1, f v) ≤ R * differences μ x f) :
    1949/800 < R := certificate_continuous (certificate h) hx supp R dom

theorem uniform (h : LocalChecks) :
    ∃ B : ℝ, 1949/800 < B ∧ ∀ n : ℕ, 1 ≤ n → B ≤ (F n:ℝ)^2/n :=
  certificate_uniform (certificate h)

theorem limit (h : LocalChecks) {c : ℝ}
    (lim : Tendsto (fun n : ℕ => (F n:ℝ)/Real.sqrt n) atTop (𝓝 c)) :
    1949/800 < c^2 :=
  certificate_limit (certificate h) lim

end
end ER01.Cert.Band
#print ER01.Cert.Band.LocalChecks
#check ER01.Cert.Band.finite
#check ER01.Cert.Band.continuous
#check ER01.Cert.Band.uniform
#check ER01.Cert.Band.limit
#print axioms ER01.Cert.Band.coordinate
#print axioms ER01.Cert.Band.only_boxes
#print axioms ER01.Cert.Band.finite
#print axioms ER01.Cert.Band.continuous
#print axioms ER01.Cert.Band.uniform
#print axioms ER01.Cert.Band.limit
