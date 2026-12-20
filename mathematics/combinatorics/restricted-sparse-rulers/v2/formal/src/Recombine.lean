import Correction

/-! Convex mixing of corrected controls and the common slack correction. -/
namespace ER01.Cert
open Finset
noncomputable section

variable {x y σ k : ℝ} {V : Row}

lemma row_diff (k : ℂ) (U V : Row) : k • (U-V) = k • U - k • V := smul_sub k U V
lemma row_sum (k : ℂ) (U V : Row) : k • (U+V) = k • U + k • V := smul_add k U V
lemma row_twice (k a : ℂ) (U : Row) : (k*a) • U = k • (a • U) := mul_smul k a U
lemma plain_scale (k a : ℂ) : k • plain a = plain (k*a) := by
  apply Prod.ext
  · rfl
  · change k • (0:Curve) = 0
    apply ContinuousMap.ext
    intro _
    change k * (0:ℂ) = 0
    exact mul_zero k
lemma plain_add (a b : ℂ) : plain (a+b) = plain a + plain b := by simp [plain]
lemma plain_sub (a b : ℂ) : plain (a-b) = plain a - plain b := by simp [plain]

lemma cone_scale (hk : 0 ≤ k) (v : cone V) : cone ((k:ℂ) • V) := by
  constructor
  · simp only [Prod.smul_fst,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact mul_nonneg hk v.1
  · intro t ht
    simp only [Prod.smul_fst,Prod.smul_snd,ContinuousMap.smul_apply,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    convert mul_nonneg hk (v.2 t ht) using 1
    ring

lemma supported_scale (hk : 0 ≤ k) (v : Supported x y σ V) :
    Supported x y σ ((k:ℂ) • V) := by
  obtain ⟨a,b,c,h⟩ := v
  refine ⟨k*a,k*b,k*c,?_⟩
  have H := cone_scale hk h
  convert H using 1
  simp only [correction,Complex.ofReal_mul,row_twice,row_sum]

lemma cone_zero : cone 0 := by
  constructor
  · exact le_refl 0
  · intro t _
    change 0 ≤ (0:ℂ).re + (0:ℂ).re / delta * _
    simp

lemma supported_remove (a b c : ℝ) :
    Supported x y σ (-correction a b c x y σ) := by
  exact ⟨a,b,c,by simpa only [neg_add_self] using cone_zero⟩

/-- It is legitimate to mix simple and coupled tests. Both carry a strictly
positive margin, but their correcting slopes can be different. -/
theorem strict_mix {J : Type} [Fintype J] (hd : 0 < delta) (p : J → ℝ)
    (hp : Mixture.Mix p) (F : J → Row) (h : ∀ i, Strict x y σ (F i)) :
    Strict x y σ (∑ i, (p i:ℂ) • F i) := by
  have choose : ∀ i, ∃ d : ℝ, 0 < d ∧ Supported x y σ (F i - plain d) := h
  let d := fun i => Classical.choose (choose i)
  have ok : ∀ i, 0 < d i ∧ Supported x y σ (F i - plain (d i)) :=
    fun i => Classical.choose_spec (choose i)
  refine ⟨Mixture.avg p d, Mixture.strict hp (fun i => (ok i).1),?_⟩
  have H := supported_sum univ (fun i => (p i:ℂ) • (F i - plain (d i))) hd
    (fun i _ => supported_scale (hp.1 i) (ok i).2)
  simp only [row_diff,plain_scale,sum_sub_distrib] at H
  have E (s : Finset J) : plain ((∑ i ∈ s, p i * d i : ℝ) : ℂ) =
      ∑ i ∈ s, plain ((p i:ℂ) * d i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [plain]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,Complex.ofReal_add,Complex.ofReal_mul,plain_add,ih]
  rw [Mixture.avg,E]
  exact H

/-- Recover the true square root from a single common tangent.
Y may depend on the leaf. The slack correction depends on this tangent. -/
theorem recover_price (hd : 0 < delta) (hs : 0 ≤ σ)
    (M Y : ℝ) (hM : 0 ≤ M) (hY : 0 < Y)
    (ok : Strict x y σ
      (V - plain (M*(Y/2):ℝ) - ((M*(1/(2*Y)):ℝ):ℂ) • slack)) :
    Strict x y σ (V - plain (M*Real.sqrt σ:ℝ)) := by
  let k := M*(1/(2*Y))
  have gap : 0 ≤ (M*(Y/2)+k*σ) - M*Real.sqrt σ := by
    apply sub_nonneg.mpr
    dsimp only [k]
    rw [mul_assoc M (1/(2*Y)) σ,← mul_add]
    exact mul_le_mul_of_nonneg_left (Mixture.tangent hY hs) hM
  have H := strict_add (strict_add ok (supported_remove 0 0 k)) (supported_const hd gap)
  convert H using 1
  simp only [correction,Complex.ofReal_zero,zero_row,zero_add]
  simp only [row_diff,plain_scale,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,plain_add,plain_sub,k]
  abel

end
end ER01.Cert
#print axioms ER01.Cert.supported_scale
#print axioms ER01.Cert.strict_mix
#print axioms ER01.Cert.recover_price
