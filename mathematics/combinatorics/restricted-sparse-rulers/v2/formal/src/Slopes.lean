import Positive

/-! The three conditional values in a test on a common distribution.
The last coordinate is the real-frequency slack, including its endpoint cases. -/
namespace ER01.Cert
open scoped ComplexConjugate
noncomputable section

structure Matches (L : Curve →ₗ[ℂ] ℂ) (x y σ : ℝ) : Prop where
  pos : PositiveOnLags L
  hd : 0 < delta
  ht : 0 ≤ (eval L (signal 0 angle)).re
  xval : (eval L (coord 25)).re = x
  yval : (eval L (coord 57)).re = y
  sig : (eval L slack).re = σ

variable {L : Curve →ₗ[ℂ] ℂ} {x y σ : ℝ}

theorem Matches.slack_range (h : Matches L x y σ) : σ ∈ Set.Icc (0:ℝ) 1 := by
  rw [← h.sig,slack_re]
  refine ⟨div_nonneg h.ht h.hd.le, (div_le_one h.hd).mpr ?_⟩
  rw [real_signal]
  exact sub_le_self _ (h.pos _ fun t _ => debit_nonneg t)

theorem Matches.room (h : Matches L x y σ) :
    delta*σ = (eval L (signal 0 angle)).re := by
  rw [← h.sig,slack_re,mul_div_cancel₀ _ h.hd.ne']

lemma cancel (h : Matches L x y σ) (a b e : ℝ) :
    (eval L (correction a b e x y σ)).re = 0 := by
  simp only [correction,map_add,map_smul,map_sub,smul_eq_mul,eval_plain,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,h.xval,h.yval,h.sig]
  ring

theorem supported_sound (h : Matches L x y σ) {V : Row} (v : Supported x y σ V) :
    0 ≤ (eval L V).re := by
  obtain ⟨a,b,e,t⟩ := v
  have H := cone_sound h.pos h.hd h.ht t
  rwa [map_add,Complex.add_re,cancel h,add_zero] at H

theorem strict_sound (h : Matches L x y σ) {V : Row} (v : Strict x y σ V) :
    0 < (eval L V).re := by
  obtain ⟨ε,pos,u⟩ := v
  have H := supported_sound h u
  rw [map_sub,eval_plain,Complex.sub_re,Complex.ofReal_re] at H
  exact lt_of_lt_of_le pos (sub_nonneg.mp H)

theorem cap_sound (h : Matches L x y σ) {V : Row} {r : ℝ}
    (hr : 0 ≤ r) (v : Cap x y σ V r) : ‖eval L V‖ ≤ r := by
  have H := supported_sound h (v (conj (eval L V)))
  rw [map_sub,eval_plain,map_smul,smul_eq_mul,Complex.sub_re,Complex.ofReal_re,
      RCLike.norm_conj,mul_comm (conj (eval L V)),Complex.mul_conj',←Complex.ofReal_pow,
      Complex.ofReal_re] at H
  by_cases z : eval L V = 0
  · simpa [z] using hr
  have pos := norm_pos_iff.mpr z
  exact le_of_mul_le_mul_left (by nlinarith : ‖eval L V‖ * ‖eval L V‖ ≤ ‖eval L V‖ * r) pos

end
end ER01.Cert
#print axioms ER01.Cert.Matches.slack_range
#print axioms ER01.Cert.supported_sound
#print axioms ER01.Cert.strict_sound
#print axioms ER01.Cert.cap_sound
