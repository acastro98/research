import Limits

/-! A common strict lower margin without assuming convergence of the
ruler ratios. A strict finite inequality alone would not suffice. -/
namespace ER01.Asym
open Filter Topology
noncomputable section

lemma discrete_step (test : Cert.PointTest) {n : ℕ} (hn : 0 < n) :
    1949/800 + 1/800 * (1/(n:ℝ)) ≤ squareRatio n := by
  have p := Cert.discrete test hn
  have h : 1949*n < 800*(F n)^2 := by
    exact_mod_cast (show (1949:ℝ)*n < 800*(F n:ℝ)^2 by linarith)
  have hi : (1949:ℝ)*n + 1 ≤ 800*(F n:ℝ)^2 := by exact_mod_cast Nat.succ_le_of_lt h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [squareRatio, le_div_iff hn',add_mul,mul_assoc,div_mul_cancel₀ _ hn'.ne']
  linarith

theorem uniform_square (test : Cert.PointTest) :
    ∃ B : ℝ, 1949/800 < B ∧ ∀ n : ℕ, 0 < n → B ≤ squareRatio n := by
  by_contra! h
  have ex (i : ℕ) := h (1949/800 + 1/800 * (1/(i.succ:ℝ))) (by
    apply lt_add_of_pos_right
    positivity)
  choose n hn near using ex
  have lo (i : ℕ) := discrete_step test (hn i)
  have far : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_id (α:=ℕ))
    intro i
    have H : 1/(n i:ℝ) < 1/(i.succ:ℝ) := by linarith [lo i,near i]
    have p : 0 < (n i:ℝ) := by exact_mod_cast hn i
    have q : 0 < (i.succ:ℝ) := by positivity
    have D := (one_div_lt_one_div p q).mp H
    exact Nat.le_of_succ_le (show i.succ ≤ n i by exact_mod_cast D.le)
  have zero : Tendsto (fun i : ℕ => 1/(i.succ:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have up : Tendsto (fun i : ℕ => 1949/800 + 1/800 * (1/(i.succ:ℝ)))
      atTop (𝓝 (1949/800)) := by
    simpa using (tendsto_const_nhds (x:=(1949:ℝ)/800)).add
      ((tendsto_const_nhds (x:=(1:ℝ)/800)).mul zero)
  have lim : Tendsto (fun i => squareRatio (n i)) atTop (𝓝 (1949/800)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up ?_ (fun i => (near i).le)
    intro i
    exact (le_add_of_nonneg_right (by positivity)).trans (lo i)
  exact lt_irrefl _ (square_subsequence test hn far lim)

theorem uniform_ratio (test : Cert.PointTest) :
    ∃ b : ℝ, Real.sqrt (1949/800) < b ∧
      ∀ n : ℕ, 1 ≤ n → b ≤ (F n:ℝ)/Real.sqrt n := by
  obtain ⟨B,h,all⟩ := uniform_square test
  refine ⟨Real.sqrt B,Real.sqrt_lt_sqrt (by norm_num) h,?_⟩
  intro n hn
  have H := Real.sqrt_le_sqrt (all n hn)
  rw [← ratio_sq,Real.sqrt_sq (show 0 ≤ ratio n by unfold ratio; positivity)] at H
  exact H

end
end ER01.Asym
#print axioms ER01.Asym.discrete_step
#print axioms ER01.Asym.uniform_square
#print axioms ER01.Asym.uniform_ratio
