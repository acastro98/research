import Barrier

/-! A direct proof without summing a binomial series. -/
open Set
open Complex (I)
namespace ER01
noncomputable section

def chooseTwo (y : ℂ) := y * (y-1) / 2
def rem (y w z : ℂ) :=
  Complex.exp (y * Complex.log (1+z*w)) - (1+y*w*z+chooseTwo y*w^2*z^2)
def slopeRem (y w z : ℂ) :=
  (y*w*rem y w z + (y-2)*chooseTwo y*w^3*z^2)/(1+z*w)

lemma rem_deriv {y z w : ℂ} (hz : ‖z*w‖ < 1) :
    HasDerivAt (rem y w) (slopeRem y w z) z := by
  have side := Complex.mem_slitPlane_of_norm_lt_one hz
  have nz := Complex.slitPlane_ne_zero side
  have H := (((((hasDerivAt_id' z).mul_const w).const_add 1).clog side).const_mul y).cexp
  have G := (((hasDerivAt_id' z).const_mul (y*w)).const_add 1).add
    (((hasDerivAt_id' z).pow 2).const_mul (chooseTwo y*w^2))
  convert H.sub G using 1
  dsimp only [slopeRem,rem,chooseTwo]
  norm_num
  field_simp
  ring

lemma rem_bound {y w : ℂ} {ρ : ℝ} (hy : ‖y‖ ≤ 179/200) (hw : ‖w‖ ≤ ρ)
    (q : ρ < 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (1-x*ρ)*‖slopeRem y w x‖ ≤ ρ*‖rem y w x‖ + 3*(193/200*‖chooseTwo y‖*ρ^3)*x^2 := by
  have p := (norm_nonneg _).trans hw
  have H : 1-x*ρ ≤ ‖1+(x:ℂ)*w‖ := by
    have e := norm_sub_norm_le (1:ℂ) (-((x:ℂ)*w))
    rw [norm_one,norm_neg,sub_neg_eq_add] at e
    exact (sub_le_sub_left (radial_small hw x hx) _).trans e
  have pos := (gap_pos p q hx).trans_le H
  have L : ‖y*w‖ ≤ ρ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : ‖y‖ ≤ 1)).trans hw
  have R : ‖y-2‖ ≤ 579/200 := by
    refine (norm_sub_le _ _).trans ?_
    have e : ‖(2:ℂ)‖ = 2 := by norm_num
    linarith
  calc
    _ ≤ ‖1+(x:ℂ)*w‖ * ‖slopeRem y w x‖ := mul_le_mul_of_nonneg_right H (norm_nonneg _)
    _ = ‖y*w*rem y w x + (y-2)*chooseTwo y*w^3*(x:ℂ)^2‖ := by
      rw [slopeRem,norm_div,mul_div_cancel₀ _ pos.ne']
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul (y*w)]; exact mul_le_mul_of_nonneg_right L (norm_nonneg _)
      · rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right R (norm_nonneg _)) (pow_le_pow_left (norm_nonneg _) hw 3)
          (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
        ring

def cubic (ρ : ℝ) : ℝ := (193/200)*ρ^3/(1-ρ)

theorem binomial_error {y w : ℂ} {ρ : ℝ}
    (hy : ‖y‖ ≤ 179/200) (hw : ‖w‖ ≤ ρ) (q : ρ < 1) :
    ‖Complex.exp (y * Complex.log (1+w)) - (1+y*w+chooseTwo y*w^2)‖ ≤
      cubic ρ * ‖chooseTwo y‖ := by
  let Q (x : ℝ) := rem y w x
  let D (x : ℝ) := slopeRem y w x
  have H : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt Q (D x) x := by
    intro x hx
    exact (rem_deriv (y:=y) ((radial_in hw x hx).trans_lt q)).comp_ofReal
  have zero : Q 0 = 0 := by simp [Q,rem]
  have z := barrier ((norm_nonneg _).trans hw) q zero H (fun x hx => rem_bound hy hw q hx)
  simp only [Q,rem,Complex.ofReal_one,one_mul,mul_one,one_pow] at z
  exact z.trans_eq (by unfold cubic; ring)

end
end ER01
#print axioms ER01.binomial_error
