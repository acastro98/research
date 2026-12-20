import Reduced

/-!
ER01. A positive functional for the excess. This avoids any assumption
of absolute continuity of a difference measure or any of its factors.
-/
open MeasureTheory Set
namespace ER01.Cert
noncomputable section

abbrev Curve := C(ℝ,ℂ)
variable {T : Type} [MeasurableSpace T] {m : Measure T} {t ρ : T → ℝ}

lemma int_curve (h : Admissible m t ρ) (f : Curve) :
    Integrable (fun u => (ρ u:ℂ)*f (t u)) m := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=-span) (b:=span)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  have meas := Complex.continuous_ofReal.comp_aestronglyMeasurable h.2.1.aestronglyMeasurable
  apply (h.2.1.norm.mul_const K).mono'
    (meas.mul ((f.continuous.measurable.comp h.1).aestronglyMeasurable))
  filter_upwards [h.2.2.1] with u hu
  change ‖(ρ u:ℂ)*f (t u)‖ ≤ ‖ρ u‖*K
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hK (t u) (abs_le.mp hu.1)) (norm_nonneg _)

def law (h : Admissible m t ρ) : Curve →ₗ[ℂ] ℂ where
  toFun f := ∫ u, (ρ u:ℂ)*f (t u) ∂m
  map_add' f g := by
    simp only [ContinuousMap.add_apply,mul_add]
    exact integral_add (int_curve h f) (int_curve h g)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [←smul_eq_mul,← integral_smul]
    apply integral_congr_ae
    filter_upwards with u
    rw [smul_eq_mul]
    ring

def lengthLaw : Curve →ₗ[ℂ] ℂ where
  toFun f := ∫ v in (-1:ℝ)..1, f v
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    exact intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
      (g.continuous.intervalIntegrable _ _)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    exact intervalIntegral.integral_const_mul c f

def excess (h : Admissible m t ρ) : Curve →ₗ[ℂ] ℂ := law h - lengthLaw

lemma law_re (h : Admissible m t ρ) (f : Curve) :
    (law h f).re = ∫ u, ρ u * (f (t u)).re ∂m := by
  have z : (∫ u, ((ρ u:ℂ)*f (t u)).re ∂m) =
      (∫ u, (ρ u:ℂ)*f (t u) ∂m).re := integral_re (int_curve h f)
  change (∫ u, (ρ u:ℂ)*f (t u) ∂m).re = _
  rw [← z]
  simp [Complex.mul_re]

lemma length_re (f : Curve) :
    (lengthLaw f).re = ∫ v in (-1:ℝ)..1, (f v).re := by
  have p : (-1:ℝ) ≤ 1 := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp
    (f.continuous.intervalIntegrable (μ:=volume) (-1) 1)
  change (∫ v in (-1:ℝ)..1, f v).re = _
  rw [intervalIntegral.integral_of_le p,intervalIntegral.integral_of_le p]
  exact (integral_re hi).symm

theorem excess_positive (h : Admissible m t ρ) {f : Curve}
    (hf : ∀ v, |v| ≤ span → 0 ≤ (f v).re) : 0 ≤ (excess h f).re := by
  let g := fun v : ℝ => max (f v).re 0
  have dom := h.2.2.2 g ((Complex.continuous_re.comp f.continuous).max continuous_const)
    (fun v => le_max_right _ _)
  have he : (∫ u, ρ u*g (t u) ∂m) = ∫ u, ρ u*(f (t u)).re ∂m := by
    apply integral_congr_ae
    filter_upwards [h.2.2.1] with u hu
    simp only [g,max_eq_left (hf _ hu.1)]
  have he' : (∫ v in (-1:ℝ)..1, g v) = ∫ v in (-1:ℝ)..1, (f v).re := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hv
    exact max_eq_left (hf v ((abs_le.mpr hv).trans (by norm_num [span])))
  rw [he,he'] at dom
  rw [excess,LinearMap.sub_apply,Complex.sub_re,law_re,length_re]
  exact sub_nonneg.mpr dom

theorem excess_one (h : Admissible m t ρ) (mass : fromLag m t ρ 0 = target) :
    excess h 1 = (target:ℂ) - 2 := by
  rw [excess,LinearMap.sub_apply]
  have hl : lengthLaw 1 = 2 := by
    change (∫ v in (-1:ℝ)..1, (1:Curve) v) = 2
    simp only [ContinuousMap.one_apply,intervalIntegral.integral_const,Complex.real_smul]
    norm_num
  rw [hl]
  change (∫ u, (ρ u:ℂ)*(1:Curve) (t u) ∂m) - 2 = _
  congr 1
  simpa [fromLag,phase] using mass

end
end ER01.Cert
#print axioms ER01.Cert.excess_positive
#print axioms ER01.Cert.excess_one
