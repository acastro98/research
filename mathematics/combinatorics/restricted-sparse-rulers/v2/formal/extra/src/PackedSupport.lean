import LagTable
import Packed
import ExpControl

/-! A direct implication from the verified mask comparison and the control
enclosures to strict support of a real row. No probability with particular
values of the two conditioning coordinates needs to be constructed. -/
namespace ER01.Cert.Table
noncomputable section

def tested (v : List ℤ) := Packed.mask v.length &&&
    (Packed.eval v + Packed.bias v.length).toNat = Packed.mask v.length

theorem packed_support (v : List ℤ) (C : Chart v.length) (V : Row)
    {l u r s a b x y μ D : ℝ} (σ : ℝ)
    (hd : 0 < delta) (reprs : Represents C V)
    (ix : x ∈ Set.Icc l u) (iy : y ∈ Set.Icc r s)
    (bounded : Packed.bounded v) (success : tested v)
    (scaling : 0 < D)
    (rounding : ∀ i, (v.get i:ℝ) ≤ D *
      (C.value i + a * (Mixture.endpoint a (l-C.ε) (u+C.ε) - C.x i) +
       b * (Mixture.endpoint b (r-C.ε) (s+C.ε) - C.y i) - μ))
    (floor_pos : 0 < μ) : Strict x y σ V := by
  refine restore_strict C (a:=a) (b:=b) σ hd reprs ix iy ?_ floor_pos
  intro i
  have vpos := Packed.packed_positive v bounded success (v.get i) (List.get_mem v i.val i.isLt)
  have h : 0 < (v.get i:ℝ) := by exact_mod_cast vpos
  have val := h.trans_le (rounding i)
  exact (sub_pos.mp (pos_of_mul_pos_right val scaling.le)).le

/-- Apply even when t=0 is a genuine lag, or when no input law with
coordinates x, y and slack σ exists. -/
theorem conditional_support (v : List ℤ) (C : Chart v.length) (V : Row)
    {l u r s a b x y D : ℝ} (σ : ℝ)
    (hd : 0 < delta) (reprs : Represents C V)
    (ix : x ∈ Set.Icc l u) (iy : y ∈ Set.Icc r s)
    (bounded : Packed.bounded v) (success : tested v)
    (scaling : 0 < D)
    (rounding : ∀ i, (v.get i:ℝ) ≤ D *
      (C.value i + a * (Mixture.endpoint a (l-C.ε) (u+C.ε) - C.x i) +
       b * (Mixture.endpoint b (r-C.ε) (s+C.ε) - C.y i))) :
    Supported x y σ V := by
  have G : Pass C l u r s a b 0 := by
    intro i
    have vpos := Packed.packed_positive v bounded success (v.get i) (List.get_mem v i.val i.isLt)
    have h : 0 < (v.get i:ℝ) := by exact_mod_cast vpos
    exact (pos_of_mul_pos_right (h.trans_le (rounding i)) scaling.le).le
  have result := restore C σ hd reprs ix iy G
  have z : plain 0 = 0 := rfl
  simpa only [Complex.ofReal_zero,z,sub_zero] using result

end
end ER01.Cert.Table
#print axioms ER01.Cert.Table.packed_support
#print axioms ER01.Cert.Table.conditional_support
