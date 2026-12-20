import Application
import Mathlib.Data.Finset.Sort

/-! Probability space for quantile maps. The j-th point, starting at
j=0, is used on the half-open cell (j/m,(j+1)/m]. -/
namespace ER01.Asym
open Set MeasureTheory
noncomputable section

def U : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure U := by
  constructor
  simp [U,Real.volume_Ioc]
instance : NoAtoms U := by
  unfold U
  infer_instance

def slot (k : ℕ) (u : ℝ) : ℕ := min (⌈u*k⌉₊-1) (k-1)

lemma slot_lt {k : ℕ} (hk : 0 < k) (u : ℝ) : slot k u < k :=
  lt_of_le_of_lt (min_le_right _ _) (by omega)

lemma slot_mono (k : ℕ) : Monotone (slot k) := by
  intro u v huv
  exact min_le_min (Nat.sub_le_sub_right
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg k))) 1) le_rfl

lemma slot_eq {j k : ℕ} (h : j < k) {u : ℝ}
    (hu : u ∈ Ioc ((j:ℝ)/k) (((j+1:ℕ):ℝ)/k)) : slot k u = j := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he : ⌈u*k⌉₊ = j+1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _),show j.succ - 1 = j by omega]
    exact ⟨(div_lt_iff pos).mp hu.1,(le_div_iff pos).mp hu.2⟩
  rw [slot,he]
  omega

theorem tile_average {k : ℕ} (pos : 0 < k) (p : ℕ → ℝ) :
    (∫ u, p (slot k u) ∂U) = (∑ j ∈ Finset.range k, p j) / k := by
  let a := fun j : ℕ => (j:ℝ)/k
  let F := fun u => p (slot k u)
  have kp : 0 < (k:ℝ) := by exact_mod_cast pos
  have mono : ∀ j, a j ≤ a (j+1) := by
    intro j
    apply div_le_div_of_nonneg_right _ kp.le
    exact_mod_cast (by omega : j ≤ j+1)
  have step (j : ℕ) (hj : j < k) : EqOn (fun _ => p j) F (Ioc (a j) (a (j+1))) := by
    intro u hu
    exact (congrArg p (slot_eq hj hu)).symm
  have ints (j : ℕ) (hj : j < k) : IntervalIntegrable F volume (a j) (a (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mono j)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (mono j)).mp
      (intervalIntegrable_const (c:=p j))).congr_fun (step j hj) measurableSet_Ioc
  have whole := intervalIntegral.sum_integral_adjacent_intervals (n:=k) (a:=a) ints
  have A : a 0 = 0 := by simp [a]
  have B : a k = 1 := div_self kp.ne'
  rw [A,B,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at whole
  refine whole.symm.trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have eq : (∫ u in a j..a (j+1), F u) = ∫ _ in a j..a (j+1), p j := by
    rw [intervalIntegral.integral_of_le (mono j),intervalIntegral.integral_of_le (mono j)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (step j (Finset.mem_range.mp hj) hu).symm
  rw [eq,intervalIntegral.integral_const,smul_eq_mul]
  dsimp only [a]
  push_cast
  ring

end
end ER01.Asym
#print axioms ER01.Asym.slot_eq
#print axioms ER01.Asym.tile_average
