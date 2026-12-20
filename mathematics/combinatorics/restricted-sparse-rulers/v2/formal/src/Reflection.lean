import LagTest

/-! Only one global orientation is fixed. No independence of bits is used. -/
open scoped ComplexConjugate
open Complex (I exp)
namespace ER01
noncomputable section

def FirstBit {J : Type} [Fintype J] (W : J → Window) (s θ b : ℝ) : Prop :=
  ∃ j₀, ∀ flag : J → Bool, flag j₀ = true → ∃ (C : ℂ) (c U : J → ℂ) (d : J → ℝ),
    (∀ j, ‖U j‖ ≤ d j) ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖C‖ * b < (C * phase θ t).re + ∑ j, payoff (W j) s 1 (flag j) t (c j) (U j) (d j)

lemma phase_unit (θ t : ℝ) : ‖phase θ t‖ = 1 := by
  rw [phase,Complex.norm_eq_abs,Complex.abs_exp]
  simp [Complex.mul_re,Complex.mul_im]

lemma refl_theta (C : ℂ) (θ t : ℝ) :
    (conj (C * phase θ 1) * phase θ t).re = (C * phase θ (1-t)).re := by
  have eq : conj (conj (C * phase θ 1) * phase θ t) = C * phase θ (1-t) := by
    rw [map_mul,starRingEnd_self_apply,mul_assoc]
    congr 1
    unfold phase
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_one,Complex.ofReal_sub]
    congr 1
    ring
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re eq)

lemma refl_arg (s : ℝ) (flag : Bool) (t : ℝ) :
    arg s 1 (!flag) (1-t) = arg s 1 flag t := by
  cases flag <;> simp [arg]

theorem reflect_separator {J : Type} [Fintype J] {W : J → Window} {s θ b : ℝ}
    (h : FirstBit W s θ b) : Separator W 1 s θ b := by
  obtain ⟨j₀,P⟩ := h
  intro flag
  by_cases bit : flag j₀ = true
  · exact P flag bit
  obtain ⟨C,c,U,d,limits,hc⟩ := P (fun j => !(flag j)) (by simp [bit])
  refine ⟨conj (C * phase θ 1),c,U,d,limits,?_⟩
  intro t ht
  have ht' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have good := hc (1-t) ht'
  simp only [payoff,mode,refl_arg] at good
  rw [RCLike.norm_conj, norm_mul, phase_unit,mul_one,refl_theta]
  exact good

end
end ER01
#print axioms ER01.reflect_separator
