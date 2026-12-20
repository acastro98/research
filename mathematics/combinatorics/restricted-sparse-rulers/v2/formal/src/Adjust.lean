import Recombine

/-! Any affine combinations of the same capped lag rows can be used
as additional coefficients, without a second copy of the law. -/
namespace ER01.Cert
open Finset
noncomputable section

variable {J : Type} [Fintype J] {x y σ : ℝ}

def combination (P : J → Row) (u : J → ℂ) : Row := ∑ j, u j • P j
def charge (a : J → ℝ) (u : J → ℂ) : ℝ := ∑ j, ‖u j‖*a j

lemma sum_plain (s : Finset J) (v : J → ℂ) :
    (∑ j ∈ s, plain (v j)) = plain (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; rfl
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,ih,plain_add]

lemma combined_cap (hd : 0 < delta) {P : J → Row} {a : J → ℝ}
    (cap : ∀ j, Cap x y σ (P j) (a j)) (u : J → ℂ) :
    Cap x y σ (combination P u) (charge a u) := by
  intro z
  have H := supported_sum univ (fun j => plain (‖z*u j‖ * a j : ℝ) - (z*u j) • P j)
    hd (fun j _ => cap j (z*u j))
  rw [sum_sub_distrib,sum_plain] at H
  rw [combination,charge,Finset.mul_sum,Complex.ofReal_sum,Finset.smul_sum]
  simp only [norm_mul z,mul_assoc,row_twice] at H
  exact H

lemma charge_nonneg {a : J → ℝ} (pos : ∀ j, 0 ≤ a j) (u : J → ℂ) :
    0 ≤ charge a u :=
  sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (pos j))

def features (Z : Row) (W : J → Window) : Option J → Row
  | none => Z
  | some j => pred (W j)

def budget (W : J → Window) : Option J → ℝ
  | none => 1
  | some j => (W j).a

lemma feature_caps {Z : Row} {W : J → Window}
    (disks : ∀ j, DiskChecks x y σ (W j)) (ok : Cap x y σ Z 1) :
    ∀ j, Cap x y σ (features Z W j) (budget W j) := by
  intro j
  cases j with
  | none => exact ok
  | some j => exact (disks j).2.1

lemma budget_nonneg {W : J → Window} (disks : ∀ j, DiskChecks x y σ (W j)) :
    ∀ j, 0 ≤ budget W j := by
  intro j
  cases j with
  | none => exact zero_le_one
  | some j => exact (disks j).1.2.2.2.1

end
end ER01.Cert
#print axioms ER01.Cert.combined_cap
#print axioms ER01.Cert.feature_caps
