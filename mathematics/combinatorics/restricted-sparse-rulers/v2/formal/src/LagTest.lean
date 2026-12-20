import Empirical

/-!
ER01. Interface to the external lag certificate.
Its variables are a nonnegative distribution of differences, a
single real frequency and a family of complex disks. There is no
factor, mark law or finite ruler in the external premise.
-/
open MeasureTheory
open scoped ComplexConjugate

namespace ER01
noncomputable section

def fromLag {T : Type} [MeasurableSpace T] (m : Measure T)
    (t ρ : T → ℝ) (z : ℂ) : ℂ :=
  ∫ u, (ρ u:ℂ)*phase z (t u) ∂m

/-- Domination against every continuous nonnegative test function.
The compact lag interval, unlike the mark interval, includes smoothing. -/
def Admissible {T : Type} [MeasurableSpace T] (m : Measure T)
    (t ρ : T → ℝ) : Prop :=
  Measurable t ∧ Integrable ρ m ∧
  (∀ᵐ u ∂m, |t u| ≤ span ∧ 0 ≤ ρ u) ∧
  (∀ f : ℝ → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
    (∫ v in (-1:ℝ)..1, f v) ≤ ∫ u, ρ u*f (t u) ∂m)

def Tested (G : ℂ → ℂ) : Prop :=
  ∃ (d : ℕ) (W : Fin d → Window), (∀ j, (W j).Valid G) ∧
    (∀ j, (W j).r < (W j).w.im) ∧
    Separator W 1 (179/200) angle (Real.sqrt ((G angle).re/target)/allowance)

/-- A sufficient lag-only statement for the two numerical claims.
The conventional proof certifies it by two conditional means. -/
def LagTest : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (m : Measure T) [IsFiniteMeasure m]
    (t ρ : T → ℝ), Admissible m t ρ →
    fromLag m t ρ 0 = target →
    (∀ z, fromLag m t ρ (-z) = fromLag m t ρ z) →
    0 ≤ (fromLag m t ρ angle).re → Tested (fromLag m t ρ)

theorem phi_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (x : X → ℝ) : phi μ x 0 = 1 := by
  simp [phi,phase]

theorem phi_neg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ) (θ : ℝ) : phi μ x (-θ) = conj (phi μ x θ) := by
  rw [phi,phi,← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with a
  rw [phase,phase,← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I,Complex.conj_ofReal]
  congr 1
  ring

theorem kernel_neg (n : ℝ) (z : ℂ) : kernel n (-z) = kernel n z := by
  by_cases h : z = 0
  · simp [h]
  rw [kernel,kernel, if_neg (neg_ne_zero.mpr h),if_neg h,neg_div,Complex.sin_neg,neg_div_neg_eq]

theorem kernel_real (n θ : ℝ) : conj (kernel n θ) = kernel n θ := by
  by_cases h : θ = 0
  · simp [h,kernel]
  have h' : (θ:ℂ) ≠ 0 := by exact_mod_cast h
  rw [kernel,if_neg h']
  have eq : Complex.sin ((θ:ℂ)/(2*n))/((θ:ℂ)/(2*n)) =
      ((Real.sin (θ/(2*n))/(θ/(2*n)):ℝ):ℂ) := by push_cast; rfl
  rw [eq,Complex.conj_ofReal]

theorem ray {z k : ℂ} (real : conj k = k) :
    (target:ℂ)*k^2*z*conj z = ((target*‖k*z‖^2:ℝ):ℂ) := by
  have H := Complex.mul_conj (k*z)
  rw [map_mul,real,Complex.normSq_eq_abs] at H
  rw [Complex.norm_eq_abs,Complex.ofReal_mul,← H]
  ring

theorem gain {z k : ℂ} (real : conj k = k) :
    Real.sqrt ((((target:ℂ)*k^2*z*conj z).re)/target) = ‖k*z‖ := by
  rw [ray real,Complex.ofReal_re,mul_div_cancel_left₀ _
    (show target ≠ 0 by norm_num [target]),Real.sqrt_sq (norm_nonneg _)]

end
end ER01
#print axioms ER01.phi_neg
#print axioms ER01.gain

namespace ER01
noncomputable section

/-- Only LagTest refers to the numerical certificate. This lemma handles
the common argument regardless of the choice of smoothing factor. -/
theorem exclude_factor (certificate : LagTest)
    {T X : Type} [MeasurableSpace T] [MeasurableSpace X]
    {m : Measure T} [IsFiniteMeasure m] {t ρ : T → ℝ}
    (lagOK : Admissible m t ρ)
    {μ : Measure X} [IsProbabilityMeasure μ] {x : X → ℝ}
    (support : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (hi : ∀ z, Integrable (fun a => phase z (x a)) μ)
    (K : ℂ → ℂ) (k0 : K 0 = 1) (ke : ∀ z, K (-z) = K z)
    (kt : conj (K angle) = K angle) (kl : allowance ≤ ‖K angle‖)
    (kh : ∀ z, 0 < z.im → K z ≠ 0)
    (product : ∀ z, fromLag m t ρ z =
      ((target:ℂ)*K z^2)*phi μ x z*phi μ x (-z)) : False := by
  have mass : fromLag m t ρ 0 = target := by
    simp [product,k0,phi_zero]
  have symm : ∀ z, fromLag m t ρ (-z) = fromLag m t ρ z := by
    intro z
    rw [product,product,ke,neg_neg]
    ring
  have posθ : 0 ≤ (fromLag m t ρ angle).re := by
    rw [product,phi_neg,ray kt,Complex.ofReal_re]
    exact mul_nonneg (by norm_num [target]) (sq_nonneg _)
  obtain ⟨d,W,windows,high,sep⟩ := certificate T m t ρ lagOK mass symm posθ
  have cap : ‖phi μ x angle‖ ≤ Real.sqrt ((fromLag m t ρ angle).re/target)/allowance := by
    rw [product,phi_neg,gain kt,norm_mul,le_div_iff (by norm_num [allowance,angle]),mul_comm]
    exact mul_le_mul_of_nonneg_right kl (norm_nonneg _)
  apply fourierObstruction (fac:=fun z => (target:ℂ)*K z^2)
      support (by norm_num) _ hi cap _ sep
  · intro j v hv
    have him := (abs_le.mp ((Complex.abs_im_le_abs v).trans
       ((Complex.norm_eq_abs v).symm.le.trans hv))).1
    have good : 0 < ((W j).w+v).im := by rw [Complex.add_im]; linarith [high j]
    exact mul_ne_zero (by norm_num [target]) (pow_ne_zero _ (kh _ good))
  · have eq := funext product
    rw [← eq]
    exact windows

end
end ER01
#print axioms ER01.exclude_factor
