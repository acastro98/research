import Inverse

/-! A comparison principle for the cubic remainder. -/
open Set
namespace ER01
noncomputable section

lemma barrier {Q D : ℝ → ℂ} {ρ b : ℝ} (p : 0 ≤ ρ) (q : ρ < 1)
    (zero : Q 0 = 0)
    (deriv : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt Q (D x) x)
    (bd : ∀ x ∈ Icc (0:ℝ) 1, (1-x*ρ)*‖D x‖ ≤ ρ*‖Q x‖+3*b*x^2) :
    ‖Q 1‖ ≤ b/(1-ρ) := by
  rw [le_div_iff (sub_pos.mpr q)]
  apply le_of_forall_pos_le_add
  intro ε he
  let B (x : ℝ) := (b*x^3+ε*x)/(1-x*ρ)
  let E (x : ℝ) := (ρ*B x+3*b*x^2+ε)/(1-x*ρ)
  have diff : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt B (E x) x := by
    intro x hx
    have d := sub_pos.mpr ((mul_le_of_le_one_left p hx.2).trans_lt q)
    have h := ((((hasDerivAt_id' x).pow 3).const_mul b).add
      ((hasDerivAt_id' x).const_mul ε)).div (((hasDerivAt_id' x).mul_const ρ).const_sub 1) d.ne'
    convert h using 1
    dsimp only [E,B]
    norm_num
    field_simp
    ring
  have cmp : ∀ x ∈ Ico (0:ℝ) 1, ‖Q x‖ = B x → ‖D x‖ < E x := by
    intro x hx eq
    have ins := Ico_subset_Icc_self hx
    have h := bd x ins
    rw [eq,mul_comm (1-x*ρ)] at h
    exact (lt_div_iff (gap_pos p q ins)).mpr (h.trans_lt (lt_add_of_pos_right _ he))
  have start : ‖Q 0‖ ≤ B 0 := by simp [zero,B]
  have z := image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
    (a:=0) (b:=1) (f:=Q)
    (fun x hx => (deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (deriv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    start (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => (diff x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    cmp (right_mem_Icc.mpr zero_le_one)
  simp only [B, one_pow, mul_one, one_mul] at z
  exact (le_div_iff (sub_pos.mpr q)).mp z

end
end ER01
#print axioms ER01.barrier
