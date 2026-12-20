import LagTest
import Mathlib.MeasureTheory.Constructions.Prod.Integral

/-! Conditional numerical theorem for the ordinary restricted ruler and for
a probability law rescaled to mass √target. The external condition is LagTest.
-/
open Set MeasureTheory

namespace ER01
noncomputable section

def lagVolume : Measure ℝ := volume.restrict (Ioc (-span) span)

instance : IsFiniteMeasure lagVolume := by
  unfold lagVolume
  infer_instance

lemma density_cont (n : ℕ) (A : Finset ℕ) : Continuous (density n A) := by
  unfold density grid
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro p _
  exact (continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs).max
         continuous_const

lemma density_nonneg (n : ℕ) (A : Finset ℕ) (v : ℝ) : 0 ≤ density n A v := by
  unfold density target grid
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_right _ _)

lemma lag_admissible {n : ℕ} {A : Finset ℕ} (hn : 501 ≤ n) (h : Covers n A)
    (low : (A.card:ℝ)^2 ≤ target*n) : Admissible lagVolume id (density n A) := by
  have inside : -span ≤ span := by norm_num [span]
  have cont := density_cont n A
  refine ⟨measurable_id,?_,?_,?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le inside).mp
      (cont.intervalIntegrable _ _)
  · unfold lagVolume
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact ⟨abs_le.mpr ⟨hv.1.le,hv.2⟩, density_nonneg n A _⟩
  · intro f hf hf0
    have d := cont.mul hf
    have one : (-1:ℝ) ≤ 1 := by norm_num
    have left : -span ≤ -1 := by norm_num [span]
    have right : 1 ≤ span := by norm_num [span]
    change (∫ v in (-1:ℝ)..1, f v) ≤ ∫ u in Ioc (-span) span, density n A u*f u
    rw [← intervalIntegral.integral_of_le inside]
    refine le_trans (intervalIntegral.integral_mono_on one (hf.intervalIntegrable _ _)
        (d.intervalIntegrable _ _) ?_)
      (intervalIntegral.integral_mono_interval left one right ?_ (d.intervalIntegrable _ _))
    · intro v hv
      have hh := density_cover (by omega) h low (abs_le.mpr hv)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (hf0 v)
    · exact Filter.eventually_of_forall fun v => mul_nonneg (density_nonneg n A v) (hf0 v)

theorem large_ruler (certificate : LagTest) {n : ℕ} {A : Finset ℕ}
    (hn : 501 ≤ n) (h : A ∈ restricted n) : target*n < (A.card:ℝ)^2 := by
  obtain ⟨subset,cover⟩ := mem_restricted.mp h
  obtain ⟨i,hi,_⟩ := cover 0 (Nat.zero_le _)
  have hc : A.Nonempty := ⟨i,hi⟩
  haveI : IsProbabilityMeasure (marks A) := marks_prob hc
  by_contra! hlow
  have hnn : (501:ℝ) ≤ n := by exact_mod_cast hn
  apply exclude_factor (μ:=marks A) certificate (lag_admissible hn cover hlow)
     (marks_pos subset (by omega)) (fun _ => Integrable.of_finite _ _)
     (kernel n) (by simp [kernel]) (kernel_neg _) (kernel_real _ _) (sinc_min hnn)
  · intro z hz
    simpa using kernel_nonzero (n:=(n:ℝ)) (by linarith) hz ((norm_zero : ‖(0:ℂ)‖ = 0).le)
  · intro z
    rw [marks_transform hc]
    unfold fromLag lagVolume
    rw [← intervalIntegral.integral_of_le (by norm_num [span] : -span ≤ span)]
    exact finite_transform hn subset hc z

theorem finite_ruler (certificate : LagTest) {n : ℕ} (hn : 1 ≤ n) :
    1949/800*(n:ℝ) < (F n:ℝ)^2 := by
  by_cases small : n ≤ 500
  · exact short_F hn small
  obtain ⟨A,hA,h⟩ := minimizer n
  rw [← h]
  exact large_ruler certificate (by omega) hA

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ}

/-- The expectation of a test function of a difference of two independent
points with law μ. No assumption of density or absence of atoms. -/
def differences (μ : Measure X) (x : X → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ u, f (x u.1 - x u.2) ∂(μ.prod μ)

lemma product_transform (μ : Measure X) [IsProbabilityMeasure μ] (x : X → ℝ)
    (z : ℂ) : fromLag (μ.prod μ) (fun u => x u.1 - x u.2) (fun _ => target) z =
      ((target:ℂ)*(1:ℂ)^2)*phi μ x z*phi μ x (-z) := by
  have eq (a : X × X) : phase z (x a.1 - x a.2) =
       phase z (x a.1)*phase (-z) (x a.2) := by
    unfold phase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold fromLag phi
  simp_rw [eq]
  rw [integral_mul_left,integral_prod_mul (fun u => phase z (x u)) (fun u => phase (-z) (x u))]
  ring

theorem supported_bound (certificate : LagTest)
    (hx : Measurable x) (supp : ∀ a, x a ∈ Icc (0:ℝ) 1)
    (R : ℝ)
    (dominates : ∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
       (∫ v in (-1:ℝ)..1, f v) ≤ R * differences μ x f)
    :
    1949/800 < R := by
  by_contra! low
  have hi (z : ℂ) : Integrable (fun a => phase z (x a)) μ := by
    have hc : Continuous (phase z) := by
      unfold phase
      exact ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
    obtain ⟨v,_,hm⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hc.norm.continuousOn
    exact (integrable_const ‖phase z v‖).mono'
      (hc.measurable.comp hx).aestronglyMeasurable
      (Filter.eventually_of_forall (fun a => hm (supp a)))
  have nonneg (f : ℝ → ℝ) (hf : ∀ v, 0 ≤ f v) : 0 ≤ differences μ x f :=
    MeasureTheory.integral_nonneg (fun _ => hf _)
  have admiss : Admissible (μ.prod μ) (fun u => x u.1 - x u.2) (fun _ => target) := by
    refine ⟨(hx.comp measurable_fst).sub (hx.comp measurable_snd),integrable_const _,?_,?_⟩
    · apply Filter.eventually_of_forall
      intro u
      refine ⟨abs_le.mpr ?_,by norm_num [target]⟩
      unfold span
      obtain ⟨a,b⟩ := supp u.1
      obtain ⟨c,d⟩ := supp u.2
      constructor <;> linarith
    · intro f hf hp
      rw [integral_mul_left]
      exact (dominates f hf hp).trans (mul_le_mul_of_nonneg_right low (nonneg f hp))
  exact exclude_factor certificate admiss supp hi (fun _ => 1) rfl (fun _ => rfl)
    (by simp) (by norm_num [allowance,angle]) (by intros; norm_num) (product_transform μ x)

end
end ER01
#print axioms ER01.finite_ruler
#print axioms ER01.supported_bound
