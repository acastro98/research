import Responses

/-!
ER01. Pointwise positivity for the shared lag variable and the slack.
There is no division by a quantity tending to zero at the origin.
-/
namespace ER01.Cert
open scoped ComplexConjugate
noncomputable section

def PositiveOnLags (L : Curve →ₗ[ℂ] ℂ) : Prop :=
  ∀ f : Curve, (∀ t, |t| ≤ span → 0 ≤ (f t).re) → 0 ≤ (L f).re

def cone (V : Row) : Prop :=
  0 ≤ V.1.re ∧ ∀ t, |t| ≤ span →
    0 ≤ (V.2 t).re + V.1.re / delta * (debit 0 angle t).re

def slack : Row := (delta:ℂ)⁻¹ • signal 0 angle

def coord (ω : ℝ) : Row :=
  (0, (((angle/ω)^2/delta : ℝ) : ℂ) • debit 0 ω)

def correction (a b e x y σ : ℝ) : Row :=
  (a:ℂ) • (plain x - coord 25) + (b:ℂ) • (plain y - coord 57) +
    (e:ℂ) • (plain σ - slack)

def Supported (x y σ : ℝ) (V : Row) : Prop :=
  ∃ a b e : ℝ, cone (V + correction a b e x y σ)

def Strict (x y σ : ℝ) (V : Row) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ Supported x y σ (V - plain ε)

def Cap (x y σ : ℝ) (V : Row) (r : ℝ) : Prop :=
  ∀ z : ℂ, Supported x y σ (plain (‖z‖ * r : ℝ) - z • V)

variable {L : Curve →ₗ[ℂ] ℂ}

lemma slack_re (L : Curve →ₗ[ℂ] ℂ) :
    (eval L slack).re = (eval L (signal 0 angle)).re / delta := by
  rw [slack,map_smul,smul_eq_mul,←Complex.ofReal_inv,Complex.mul_re]
  rw [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,mul_comm]

lemma debit_nonneg (t : ℝ) : 0 ≤ (debit 0 angle t).re := by
  have P (ω : ℝ) : (phase ω t).re ≤ 1 :=
    (Complex.re_le_abs _).trans (by rw [← Complex.norm_eq_abs,phase_unit])
  have N := P (-angle)
  rw [Complex.ofReal_neg] at N
  simp only [debit,ite_true,sym,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,waveC,
    ContinuousMap.coe_mk,wave,pow_zero,one_mul]
  rw [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.add_re]
  norm_num
  linarith [P angle]

lemma real_signal (L : Curve →ₗ[ℂ] ℂ) :
    (eval L (signal 0 angle)).re = delta - (L (debit 0 angle)).re := by
  change (base 0 angle + L (-debit 0 angle)).re = _
  rw [map_neg,← sub_eq_add_neg,Complex.sub_re,delta]

theorem cone_sound (pos : PositiveOnLags L) (hd : 0 < delta)
    (ht : 0 ≤ (eval L (signal 0 angle)).re) {V : Row} (h : cone V) :
    0 ≤ (eval L V).re := by
  have H := pos (V.2 + ((V.1.re/delta:ℝ):ℂ) • debit 0 angle) (by
    intro t ht'
    simpa [Complex.mul_re] using h.2 t ht')
  rw [map_add,map_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  rw [real_signal] at ht
  change 0 ≤ (V.1 + L V.2).re
  rw [Complex.add_re]
  have v := mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) (div_nonneg h.1 hd.le)
  rw [div_mul_cancel₀ _ hd.ne'] at v
  linarith

end
end ER01.Cert
#print axioms ER01.Cert.cone_sound
