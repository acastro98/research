import Convergence

/-! Riemann sums for the two signed lags, without the diagonal. -/
namespace ER01.Asym
open Set MeasureTheory Filter Topology
noncomputable section

def gridSum (n : ℕ) (f : ℝ → ℝ) :=
  (∑ k ∈ Finset.range n, (f (((k:ℝ)+1)/n) + f (-(((k:ℝ)+1)/n)))) / n

lemma both {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u, f u + f (-u) ∂U) = ∫ u in (-1:ℝ)..1, f u := by
  unfold U
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have negc : Continuous (fun t => f (-t)) := hf.comp continuous_id.neg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (negc.intervalIntegrable _ _),intervalIntegral.integral_comp_neg,
      neg_zero,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

lemma mono_right (n : ℕ) : Monotone (right n) := by
  intro u v huv
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact add_le_add (show (slot n u:ℝ) ≤ slot n v by exact_mod_cast slot_mono n huv) le_rfl

theorem grid_limit {n : ℕ → ℕ} (hp : ∀ i, 0 < n i) (hn : Tendsto n atTop atTop)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => gridSum (n i) f) atTop (𝓝 (∫ u in (-1:ℝ)..1, f u)) := by
  let g := fun u : ℝ => f u + f (-u)
  have hg : Continuous g := hf.add (hf.comp continuous_id.neg)
  have G (i : ℕ) : gridSum (n i) f = ∫ u, g (right (n i) u) ∂U :=
    (tile_average (hp i) (fun j => g (((j:ℝ)+1)/(n i)))).symm
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hg.continuousOn
  rw [←both hf,show (fun i => gridSum (n i) f) =
    (fun i => ∫ u, g (right (n i) u) ∂U) from funext G]
  apply tendsto_integral_of_dominated_convergence (fun _ => K) _ (integrable_const K)
  · intro i
    exact eventually_of_forall (fun u => hK _ (right_unit (hp i) u))
  · have u0 : ∀ᵐ u ∂U, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [u0] with u hu
    exact (hg.tendsto u).comp (right_limit hp hn hu)
  · intro i
    exact (hg.measurable.comp (mono_right _).measurable).aestronglyMeasurable

end
end ER01.Asym
#print axioms ER01.Asym.grid_limit
