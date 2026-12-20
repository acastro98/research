import Foundation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! ER01. The logarithmic change of variable on the whole closed disk. -/
open Set
open Complex (I)
namespace ER01
noncomputable section

def den (u : ℂ) : ℂ := 1 - I*u
def travel (u : ℂ) : ℂ := I * Complex.log (den u)

@[simp] theorem travel_zero : travel 0 = 0 := by simp [travel,den]
@[simp] theorem den_zero : den 0 = 1 := by simp [den]

lemma right_side {u : ℂ} (hu : ‖u‖ < 1) : den u ∈ Complex.slitPlane := by
  rw [den,sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  simpa [norm_mul,Complex.norm_I] using hu

lemma dden (u : ℂ) : HasDerivAt den (-I) u := by
  simpa [den] using ((hasDerivAt_id' u).const_mul I).const_sub 1

lemma dtravel {u : ℂ} (hu : ‖u‖ < 1) : HasDerivAt travel (1 / den u) u := by
  have H := ((dden u).clog (right_side hu)).const_mul I
  rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg] at H
  exact H

lemma radial_small {ρ : ℝ} {u : ℂ} (hu : ‖u‖ ≤ ρ) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : ‖(x : ℂ)*u‖ ≤ x*ρ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_left hu hx.1

lemma radial_in {ρ : ℝ} {u : ℂ} (hu : ‖u‖ ≤ ρ) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : ‖(x : ℂ)*u‖ ≤ ρ :=
  (radial_small hu x hx).trans (mul_le_of_le_one_left ((norm_nonneg _).trans hu) hx.2)

lemma den_bound {ρ : ℝ} {u : ℂ} (hu : ‖u‖ ≤ ρ) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : 1 - x*ρ ≤ ‖den (x*u)‖ := by
  have e := norm_sub_norm_le (1:ℂ) (I*((x:ℂ)*u))
  rw [norm_one,norm_mul I,Complex.norm_I,one_mul] at e
  exact (sub_le_sub_left (radial_small hu x hx) _).trans e

lemma gap_pos {ρ : ℝ} (p : 0 ≤ ρ) (q : ρ < 1) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1 - x*ρ :=
  sub_pos.mpr ((mul_le_of_le_one_left p hx.2).trans_lt q)

lemma radial {T D : ℂ → ℂ} {B E : ℝ → ℝ} {u : ℂ} {ρ : ℝ}
    (hu : ‖u‖ ≤ ρ)
    (dt : ∀ z, ‖z‖ ≤ ρ → HasDerivAt T (D z) z)
    (b0 : 0 ≤ B 0)
    (db : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt B (E x) x)
    (bound : ∀ x ∈ Icc (0:ℝ) 1, ‖D ((x:ℂ)*u)‖ * ‖u‖ ≤ E x) :
    ‖T u - T 0‖ ≤ B 1 := by
  let P (x : ℝ) := T ((x:ℂ)*u) - T 0
  let Dp (x : ℝ) := D ((x:ℂ)*u)*u
  have path : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt P (Dp x) x := by
    intro x hx
    have H := (dt _ (radial_in hu _ hx)).comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).mul_const u)
    simp only [one_mul] at H
    exact H.comp_ofReal.sub_const (T 0)
  have bd : ∀ x ∈ Ico (0:ℝ) 1, ‖Dp x‖ ≤ E x := by
    intro x hx
    rw [show Dp x = D ((x:ℂ)*u)*u from rfl,norm_mul]
    exact bound x (Ico_subset_Icc_self hx)
  have h0 : ‖P 0‖ ≤ B 0 := by simpa [P] using b0
  have H := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (a:=0) (b:=1) (f:=P)
    (fun x hx => (path x hx).continuousAt.continuousWithinAt)
    (fun x hx => (path x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    h0 (fun x hx => (db x hx).continuousAt.continuousWithinAt)
    (fun x hx => (db x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    bd (right_mem_Icc.mpr zero_le_one)
  simpa [P] using H

theorem travel_bound {ρ r : ℝ} {u : ℂ} (q : ρ < 1) (hu : ‖u‖ ≤ ρ)
    (hr : 1 < (1-ρ)*Real.exp r) : ‖travel u‖ < r := by
  have p := (norm_nonneg _).trans hu
  let B (x : ℝ) := -Real.log (1-x*ρ)
  let E (x : ℝ) := ρ/(1-x*ρ)
  have d : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt B (E x) x := by
    intro x hx
    have H := ((((hasDerivAt_id' x).mul_const ρ).const_sub 1).log
      (gap_pos p q hx).ne').neg
    simpa [B,E,neg_div] using H
  have b : ‖travel u - travel 0‖ ≤ B 1 := by
    apply radial hu (T:=travel) (D:=fun z => 1/den z)
      (fun z hz => dtravel (hz.trans_lt q)) (by simp [B]) d
    intro x hx
    rw [norm_div,norm_one,div_mul_eq_mul_div,one_mul]
    exact (div_le_div_of_nonneg_right hu ((gap_pos p q hx).le.trans (den_bound hu x hx))).trans
      (div_le_div_of_nonneg_left p (gap_pos p q hx) (den_bound hu x hx))
  rw [travel_zero,sub_zero] at b
  refine b.trans_lt ?_
  simp only [B, one_mul,← Real.log_inv]
  have l := sub_pos.mpr q
  rw [Real.log_lt_iff_lt_exp (inv_pos.mpr l),← one_div,div_lt_iff l,mul_comm]
  exact hr

end
end ER01
#print axioms ER01.travel_bound
