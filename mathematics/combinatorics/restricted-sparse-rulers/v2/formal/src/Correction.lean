import Pointwise
import Mixture

/-!
ER01. Correcting a rounded coefficient in the pointwise test.
A bound on the corrected mean need not hold separately at each lag.
Use the direction of the coefficient *error* to correct the product.
-/
namespace ER01.Cert
open Finset
noncomputable section

variable {x y σ a e : ℝ} {V P : Row}

lemma add_row (a b : ℂ) (V : Row) : (a+b) • V = a • V + b • V := add_smul a b V
lemma sub_row (a b : ℂ) (V : Row) : (a-b) • V = a • V - b • V := sub_smul a b V
lemma zero_row (V : Row) : (0:ℂ) • V = 0 := zero_smul ℂ V

lemma cone_add {U V : Row} (u : cone U) (v : cone V) : cone (U + V) := by
  constructor
  · simpa only [Prod.fst_add,Complex.add_re] using add_nonneg u.1 v.1
  · intro t ht
    simp only [Prod.fst_add,Prod.snd_add,ContinuousMap.add_apply,Complex.add_re,add_div,add_mul]
    linarith [u.2 t ht,v.2 t ht]

lemma supported_add {U V : Row} (u : Supported x y σ U) (v : Supported x y σ V) :
    Supported x y σ (U+V) := by
  obtain ⟨a,b,c,hu⟩ := u
  obtain ⟨d,e,f,hv⟩ := v
  refine ⟨a+d,b+e,c+f,?_⟩
  have H := cone_add hu hv
  convert H using 1
  simp only [correction,Complex.ofReal_add,add_row]
  abel

lemma strict_add {U V : Row} (u : Strict x y σ U) (v : Supported x y σ V) :
    Strict x y σ (U+V) := by
  obtain ⟨e,he,hu⟩ := u
  refine ⟨e,he,?_⟩
  rw [add_sub_right_comm]
  exact supported_add hu v

lemma supported_const (hd : 0 < delta) (he : 0 ≤ e) : Supported x y σ (plain e) := by
  refine ⟨0,0,0,?_⟩
  simp only [correction,Complex.ofReal_zero,zero_row,add_zero]
  refine ⟨he,?_⟩
  intro t _
  change 0 ≤ (0:ℂ).re + (e:ℂ).re / delta * _
  rw [Complex.zero_re,zero_add,Complex.ofReal_re]
  exact mul_nonneg (div_nonneg he hd.le) (debit_nonneg _)

lemma supported_sum {J : Type} (s : Finset J) (V : J → Row)
    (hd : 0 < delta) (hv : ∀ j ∈ s, Supported x y σ (V j)) :
    Supported x y σ (∑ j ∈ s, V j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    simpa [plain] using
      (supported_const (x:=x) (y:=y) (σ:=σ) hd (le_refl 0))
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact supported_add (hv j (mem_insert_self _ _))
      (ih fun i hi => hv i (mem_insert_of_mem hi))

theorem coefficient_error {z z₀ : ℂ} (hd : 0 < delta)
    (cap : Cap x y σ P a) (pay : ‖z₀-z‖ * a ≤ e) :
    Supported x y σ (plain e - (z₀-z) • P) := by
  have H := supported_add (cap (z₀-z)) (supported_const hd (sub_nonneg.mpr pay))
  convert H using 1
  rw [Complex.ofReal_sub]
  have sub (u v : ℂ) : plain (u-v) = plain u - plain v := by simp [plain]
  rw [sub]
  abel

/-- The β rounding with the rounded multiplier is charged separately.
Here e pays for using the actual multiplier against the actual predictor.
The all-zero choice of z₀ also gives the simple branch. -/
theorem recover_products {J : Type} [Fintype J] (hd : 0 < delta)
    (P : J → Row) (z z₀ : J → ℂ) (a e : J → ℝ)
    (cap : ∀ j, Cap x y σ (P j) (a j)) (pay : ∀ j, ‖z₀ j-z j‖ * a j ≤ e j)
    (ok : Strict x y σ (V + ∑ j, (z₀ j • P j - plain (e j)))) :
    Strict x y σ (V + ∑ j, z j • P j) := by
  have H := strict_add ok (supported_sum univ (fun j => plain (e j) - (z₀ j-z j) • P j)
      hd (fun j _ => coefficient_error hd (cap j) (pay j)))
  rw [add_assoc,← sum_add_distrib] at H
  convert H using 2
  apply sum_congr rfl
  intro i _
  simp only [sub_row]
  abel

end
end ER01.Cert
#print axioms ER01.Cert.supported_add
#print axioms ER01.Cert.strict_add
#print axioms ER01.Cert.coefficient_error
#print axioms ER01.Cert.recover_products
