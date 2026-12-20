import LagFT
/-! The original finite law in the complex analytic reduction. -/
open MeasureTheory
open scoped ENNReal

namespace ER01
noncomputable section

def marks (A : Finset ℕ) : Measure A :=
  (A.card:ℝ≥0∞)⁻¹ • Measure.count

def pos (n : ℕ) {A : Finset ℕ} (a : A) : ℝ :=
  (a.val:ℝ) / n

lemma marks_prob {A : Finset ℕ} (h : A.Nonempty) : IsProbabilityMeasure (marks A) := by
  constructor
  have hc : (A.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  rw [marks, Measure.smul_apply, smul_eq_mul]
  have e : (Measure.count (Set.univ : Set A)) = A.card := by
    simpa only [Finset.coe_univ,Finset.card_univ,Fintype.card_coe] using
      Measure.count_apply_finset (Finset.univ : Finset A)
  rw [e]
  exact ENNReal.inv_mul_cancel hc (by simp)

lemma marks_pos {n : ℕ} {A : Finset ℕ} (h : A ⊆ Finset.range (n+1)) (hn : 0 < n)
    (a : A) : pos n a ∈ Set.Icc (0:ℝ) 1 := by
  unfold pos
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp (h a.property)))⟩

theorem marks_transform {n : ℕ} {A : Finset ℕ} (h : A.Nonempty) :
    phi (marks A) (pos n) = spectrum n A := by
  haveI : IsProbabilityMeasure (marks A) := marks_prob h
  funext z
  unfold phi spectrum
  rw [integral_fintype _ (Integrable.of_finite _ _),Finset.sum_div,
      ← Finset.sum_coe_sort A (fun i : ℕ => phase z ((i:ℝ)/n) / (A.card:ℂ))]
  apply Finset.sum_congr rfl
  intro a _
  rw [marks, Measure.smul_apply, smul_eq_mul,Measure.count_singleton,mul_one,
    ENNReal.toReal_inv,ENNReal.toReal_nat,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,div_eq_mul_inv, mul_comm]
  rfl

end
end ER01
#print axioms ER01.marks_transform
