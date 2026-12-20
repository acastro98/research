import RulerTest
import Implications

/-!
ER01. A strict limit bound, with no transfer result in the hypotheses.
The only external mathematical input in the strict bound for a convergent
subsequence is the pointwise certificate on the prescribed intervals.
-/
namespace ER01.Asym
open Set MeasureTheory Filter Topology
noncomputable section

def squareRatio (n : ℕ) := (F n:ℝ)^2/n
def ratio (n : ℕ) := (F n:ℝ)/Real.sqrt n

theorem limit_feasible {n : ℕ → ℕ} (hp : ∀ i, 0 < n i) (hn : Tendsto n atTop atTop)
    {R : ℝ} (lim : Tendsto (fun i => squareRatio (n i)) atTop (𝓝 R)) :
    ∃ x : ℝ → ℝ, Monotone x ∧ (∀ u, x u ∈ Icc (0:ℝ) 1) ∧
    ∀ f : ℝ → ℝ, Continuous f → (∀ u, 0 ≤ f u) →
      (∫ v in (-1:ℝ)..1, f v) ≤ R * differences U x f := by
  choose A a using fun i => minimizer (n i)
  let Q := fun i => quantile (A i) (n i)
  have mono : ∀ i, Monotone (Q i) :=
    fun i => mono_quantile (positive_card (a i).1) _
  have bd : ∀ i u, Q i u ∈ Icc (0:ℝ) 1 :=
    fun i => quantile_support (mem_restricted.mp (a i).1).1
  obtain ⟨x,r,hr,hx,bx,conv⟩ := select_mono Q mono bd
  refine ⟨x,hx,bx,?_⟩
  intro f hf nonneg
  have P := (grid_limit hp hn hf).comp hr.tendsto_atTop
  have D := differences_tendsto (Q:=fun j => Q (r j))
    (fun j => mono _) (fun j => bd _) conv hf
  refine le_of_tendsto_of_tendsto P ((lim.comp hr.tendsto_atTop).mul D) ?_
  apply eventually_of_forall
  intro j
  have H := grid_dominated (a (r j)).1 hf nonneg
  rw [(a (r j)).2] at H
  exact H

theorem square_subsequence (test : Cert.PointTest) {n : ℕ → ℕ}
    (hp : ∀ i, 0 < n i) (hn : Tendsto n atTop atTop) {R : ℝ}
    (lim : Tendsto (fun i => squareRatio (n i)) atTop (𝓝 R)) :
    1949/800 < R := by
  obtain ⟨x,hx,bx,dom⟩ := limit_feasible hp hn lim
  exact Cert.supported (μ:=U) test hx.measurable bx R dom

lemma ratio_sq (n : ℕ) : (ratio n)^2 = squareRatio n := by
  rw [ratio,squareRatio,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem subsequence (test : Cert.PointTest) {n : ℕ → ℕ}
    (hp : ∀ i, 0 < n i) (hn : Tendsto n atTop atTop) {c : ℝ}
    (lim : Tendsto (fun i => ratio (n i)) atTop (𝓝 c)) :
    Real.sqrt (1949/800) < c := by
  have H := lim.pow 2
  simp only [ratio_sq] at H
  have bs := square_subsequence test hp hn H
  have p : 0 ≤ c := ge_of_tendsto' lim fun i => by unfold ratio; positivity
  have eq : Real.sqrt ((1949:ℝ)/800)^2 = (1949:ℝ)/800 :=
    Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg ((1949:ℝ)/800)]

theorem strict_limit (test : Cert.PointTest) {c : ℝ}
    (lim : Tendsto (fun n : ℕ => (F n:ℝ)/Real.sqrt n) atTop (𝓝 c)) :
    Real.sqrt (1949/800) < c := by
  have suc : Tendsto Nat.succ atTop atTop := tendsto_add_atTop_nat 1
  exact subsequence test (fun i => Nat.succ_pos i) suc (lim.comp suc)

end
end ER01.Asym
#print axioms ER01.Asym.limit_feasible
#print axioms ER01.Asym.square_subsequence
#print axioms ER01.Asym.strict_limit
