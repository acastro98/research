import Quantile
import Selection

/-! Compactness for autocorrelations tested by continuous functions. -/
namespace ER01.Asym
open Set MeasureTheory Filter Topology
noncomputable section

theorem differences_tendsto {Q : ℕ → ℝ → ℝ} {x : ℝ → ℝ}
    (mono : ∀ i, Monotone (Q i)) (bounds : ∀ i u, Q i u ∈ Icc (0:ℝ) 1)
    (conv : ∀ᵐ u ∂U, Tendsto (fun i => Q i u) atTop (𝓝 (x u)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => differences U (Q i) f) atTop (𝓝 (differences U x f)) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hf.continuousOn
  have P : ∀ᵐ z ∂(U.prod U), Tendsto (fun i => Q i z.1) atTop (𝓝 (x z.1)) :=
    Measure.quasiMeasurePreserving_fst.ae conv
  have N : ∀ᵐ z ∂(U.prod U), Tendsto (fun i => Q i z.2) atTop (𝓝 (x z.2)) :=
    Measure.quasiMeasurePreserving_snd.ae conv
  apply tendsto_integral_of_dominated_convergence (fun _ => K) _ (integrable_const K)
  · intro i
    exact eventually_of_forall (fun z => hK _ (diff_in (bounds i) z.1 z.2))
  · filter_upwards [P,N] with z hp hn
    exact (hf.tendsto _).comp (hp.sub hn)
  · intro i
    have H := (mono i).measurable
    exact (hf.measurable.comp ((H.comp measurable_fst).sub
      (H.comp measurable_snd))).aestronglyMeasurable

def right (n : ℕ) (u : ℝ) : ℝ := ((slot n u:ℝ)+1)/n

lemma right_squeeze {n : ℕ} (h : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    u ≤ right n u ∧ right n u ≤ u+1/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  have hu' : 0 < u*n := mul_pos hu.1 hn
  have ub : ⌈u*n⌉₊ ≤ n := Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hu.2 hn.le).trans (by simp))
  have lb : 0 < ⌈u*n⌉₊ := Nat.lt_ceil.mpr (by simpa using hu')
  have E : slot n u + 1 = ⌈u*n⌉₊ := by unfold slot; omega
  have C : (slot n u:ℝ)+1 = (⌈u*n⌉₊:ℝ) := by exact_mod_cast E
  rw [right,C,le_div_iff hn,div_le_iff hn]
  refine ⟨Nat.le_ceil _,?_⟩
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  exact (Nat.ceil_lt_add_one hu'.le).le

lemma right_unit {n : ℕ} (h : 0 < n) (u : ℝ) : right n u ∈ Icc (0:ℝ) 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  unfold right
  refine ⟨by positivity, (div_le_iff hn).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (show slot n u + 1 ≤ n from slot_lt h u)

lemma right_limit {n : ℕ → ℕ} (hp : ∀ i, 0 < n i) (hn : Tendsto n atTop atTop)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : Tendsto (fun i => right (n i) u) atTop (𝓝 u) := by
  have t : Tendsto (fun i => 1/(n i:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hn
  have r : Tendsto (fun i => u+1/(n i:ℝ)) atTop (𝓝 u) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=u)).add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
    (fun i => (right_squeeze (hp i) hu).1) (fun i => (right_squeeze (hp i) hu).2)

end
end ER01.Asym
#print axioms ER01.Asym.differences_tendsto
#print axioms ER01.Asym.right_limit
