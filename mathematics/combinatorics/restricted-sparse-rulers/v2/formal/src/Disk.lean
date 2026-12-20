import Inverse

/-! A curvature estimate after the exponential change of variable.
A path-dependent bound gives a smaller displacement than a constant
second derivative estimate on the transformed disk. -/
open Set Metric
open Complex (I)
open scoped NNReal
namespace ER01
noncomputable section

lemma slope_motion {D D₂ : ℂ → ℂ} {M ρ : ℝ} (q : ρ < 1) (hm : 0 ≤ M)
    (d2 : ∀ z, ‖z‖ ≤ ρ → HasDerivAt D (D₂ z) z)
    (bound : ∀ z, ‖z‖ ≤ ρ → ‖D₂ z‖ ≤ M / ‖den z‖^2)
    {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖D z - D 0‖ ≤ M/(1-ρ)*‖z‖ := by
  let B (x : ℝ) := M*‖z‖ * x / (1-x*ρ)
  let E (x : ℝ) := M * ‖z‖ / (1-x*ρ)^2
  have p := (norm_nonneg _).trans hz
  have d : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt B (E x) x := by
    intro x hx
    have H := ((hasDerivAt_id' x).const_mul (M*‖z‖)).div
      (((hasDerivAt_id' x).mul_const ρ).const_sub 1) (gap_pos p q hx).ne'
    convert H using 1
    dsimp only [E]
    ring
  have P : ‖D z - D 0‖ ≤ B 1 := by
    apply radial hz d2 (by simp [B]) d
    intro x hx
    refine (mul_le_mul_of_nonneg_right (bound _ (radial_in hz x hx)) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hm (norm_nonneg z)) (pow_pos (gap_pos p q hx) _)
      (pow_le_pow_left (gap_pos p q hx).le (den_bound hz x hx) _)
  convert P using 1
  dsimp only [B]
  ring

theorem motion {T D D₂ : ℂ → ℂ} {g M ρ : ℝ} (q : ρ < 1)
    (hg : ‖D 0‖ ≤ g) (hm : 0 ≤ M)
    (d1 : ∀ z, ‖z‖ ≤ ρ → HasDerivAt T (D z) z)
    (d2 : ∀ z, ‖z‖ ≤ ρ → HasDerivAt D (D₂ z) z)
    (bound : ∀ z, ‖z‖ ≤ ρ → ‖D₂ z‖ ≤ M / ‖den z‖^2) :
    (∀ z, ‖z‖ ≤ ρ → ‖T z - T 0‖ ≤ g*ρ + (M/(1-ρ))*ρ^2/2) ∧
    (∀ z u, ‖z‖ ≤ ρ → ‖u‖ ≤ ρ →
      dist (T z) (T u) ≤ (g+(M/(1-ρ))*ρ)*dist z u) := by
  let J := M/(1-ρ)
  have hJ : 0 ≤ J := div_nonneg hm (sub_nonneg.mpr q.le)
  have slope : ∀ z, ‖z‖ ≤ ρ → ‖D z‖ ≤ g+J*‖z‖ := by
    intro z hz
    have a := slope_motion q hm d2 bound hz
    have b := norm_add_le (D z - D 0) (D 0)
    rw [sub_add_cancel] at b
    exact b.trans ((add_le_add a hg).trans_eq (add_comm _ _))
  constructor
  · intro z hz
    let B (x : ℝ) := g*ρ*x + (J*ρ^2/2)*(x*x)
    let E (x : ℝ) := g*ρ + J*ρ^2*x
    have poly : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt B (E x) x := by
      intro x _
      have h := (hasDerivAt_id' x).const_mul (g*ρ)
      have k := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (J*ρ^2/2)
      convert h.add k using 1
      dsimp only [E]
      ring
    have a : ‖T z - T 0‖ ≤ B 1 := by
      apply radial hz d1 (by simp [B]) poly
      intro x hx
      have b := (slope _ (radial_in hz x hx)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (radial_small hz x hx) hJ) g)
      exact (mul_le_mul b hz (norm_nonneg _) ((norm_nonneg _).trans b)).trans_eq
        (by dsimp only [E]; ring)
    simpa [B,J] using a
  · intro z u hz hu
    let S := closedBall (0:ℂ) ρ
    have mem : ∀ z, z ∈ S ↔ ‖z‖ ≤ ρ := by intro z; simp [S,mem_closedBall]
    have cv : Convex ℝ S := convex_closedBall 0 ρ
    rw [dist_eq_norm,dist_eq_norm]
    exact cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (d1 x ((mem _).mp hx)).hasDerivWithinAt)
      (fun x hx => (slope x ((mem _).mp hx)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left ((mem _).mp hx) hJ) g))
      ((mem _).mpr hu) ((mem _).mpr hz)

theorem diskRoot {G D D₂ : ℂ → ℂ} {w b m : ℂ} {ρ a g M η : ℝ}
    (hb : b ≠ 0) (p : 0 ≤ ρ) (q : ρ < 1) (ha : ‖m‖ ≤ a) (hm : 0 ≤ M)
    (db : ‖D 0‖ ≤ g)
    (h0 : 0 - G (w + travel 0) / b = m)
    (d1 : ∀ z, ‖z‖ ≤ ρ → HasDerivAt (fun v => v - G (w + travel v) / b) (D z) z)
    (d2 : ∀ z, ‖z‖ ≤ ρ → HasDerivAt D (D₂ z) z)
    (bound : ∀ z, ‖z‖ ≤ ρ → ‖D₂ z‖ ≤ M / ‖den z‖^2)
    (err : g*ρ+M/(1-ρ)*ρ^2/2 ≤ η) (size : a+η < ρ) (shrink : g+M/(1-ρ)*ρ < 1) :
    ∃ z, ‖z‖ ≤ ρ ∧ ‖z-m‖ ≤ η ∧ G (w+travel z) = 0 := by
  have h := motion q db hm d1 d2 bound
  let K : ℝ≥0 := ⟨g+M/(1-ρ)*ρ,add_nonneg ((norm_nonneg _).trans db)
    (mul_nonneg (div_nonneg hm (sub_nonneg.mpr q.le)) p)⟩
  let A (z : ℂ) := G (w + travel z)
  have e : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖z - A (0+z) / b - m‖ ≤ η := by
    intro z hz
    rw [zero_add,← h0]
    exact (h.1 _ hz).trans err
  have l : ∀ z u : ℂ, ‖z‖ ≤ ρ → ‖u‖ ≤ ρ →
      dist (z - A (0+z) / b) (u - A (0+u) / b) ≤ (K:ℝ) * dist z u := by
    intro z u hz hu
    rw [zero_add,zero_add]
    exact h.2 z u hz hu
  obtain ⟨z,hz,near,zero⟩ := displacement (G:=A) (w:=0) (K:=K) hb p ha size
    (show K < 1 from shrink) e l
  rw [zero_add] at zero
  exact ⟨z,hz,near,zero⟩

end
end ER01
#print axioms ER01.motion
#print axioms ER01.diskRoot
