import Foundation
import Mathlib.Data.Nat.Choose.Sum

/-!
ER01. Algebraic change of basis used in generating both control hulls.
-/
open Finset
namespace ER01.Bernstein
noncomputable section

def weight (d i : ℕ) (u : ℝ) : ℝ :=
  u^i*(1-u)^(d-i)*(d.choose i:ℝ)

theorem nonneg {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (d i : ℕ) :
    0 ≤ weight d i u :=
  mul_nonneg (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _))
    (Nat.cast_nonneg _)

theorem unity (d : ℕ) (u : ℝ) :
    ∑ i ∈ range (d+1), weight d i u = 1 := by
  simp only [weight,← add_pow,add_sub_cancel,one_pow]

theorem power {d k : ℕ} (hk : k ≤ d) (u : ℝ) :
    (∑ i ∈ range (d+1), weight d i u * ((i.choose k:ℝ)/(d.choose k:ℝ))) = u^k := by
  let f (i : ℕ) := weight d i u * ((i.choose k:ℝ)/(d.choose k:ℝ))
  have start : ∑ i ∈ range k, f i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [f,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  have split := sum_range_add f k (d-k+1)
  rw [show k+(d-k+1)=d+1 by omega, start,zero_add] at split
  change ∑ i ∈ range (d+1), f i = u^k
  rw [split]
  calc
    _ = ∑ j ∈ range (d-k+1), u^k * weight (d-k) j u := by
      apply sum_congr rfl
      intro j hj
      have hl := mem_range.mp hj
      have B := Nat.choose_mul (by omega : k+j ≤ d) (by omega : k ≤ k+j)
      rw [Nat.add_sub_cancel_left] at B
      have C : (d.choose (k+j):ℝ)*((k+j).choose k:ℝ) =
          (d.choose k:ℝ)*((d-k).choose j:ℝ) := by exact_mod_cast B
      have nz : (d.choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
      dsimp only [f,weight]
      rw [pow_add,show d-(k+j)=d-k-j by omega]
      calc
        _ = u^k*u^j*(1-u)^(d-k-j)*
            ((d.choose (k+j):ℝ)*((k+j).choose k:ℝ))/(d.choose k:ℝ) := by ring
        _ = _ := by rw [C]; field_simp; ring
    _ = _ := by rw [← mul_sum,unity,mul_one]

end
end ER01.Bernstein
#print axioms ER01.Bernstein.unity
#print axioms ER01.Bernstein.nonneg
#print axioms ER01.Bernstein.power
