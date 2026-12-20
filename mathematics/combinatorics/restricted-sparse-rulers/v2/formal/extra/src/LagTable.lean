import Conclusion

/-! Interpretation of one table with rounded conditioning coordinates.
The same nonnegative weights represent the loss, both coordinates and the
quantity being tested. They need not be probabilities. -/
namespace ER01.Cert.Table
open Finset
noncomputable section

/-- None is the isolated column. Some 0 is an actual zero lag. -/
def domain : Option ℝ → Prop
  | none => True
  | some t => |t| ≤ span

def weight : Option ℝ → ℝ
  | none => 1
  | some t => (debit 0 angle t).re

def view (V : Row) : Option ℝ → ℝ
  | none => V.1.re
  | some t => delta * (V.2 t).re + V.1.re * (debit 0 angle t).re

lemma views (V : Row) (t : Option ℝ) (a b x y σ μ : ℝ) :
    view (V - plain μ + correction a b 0 x y σ) t =
    view V t - μ * weight t + a * (x * weight t - view (coord 25) t) +
    b * (y * weight t - view (coord 57) t) := by
  cases t <;> simp [view,weight,correction,plain,Complex.mul_re] <;> ring

lemma view_cone (hd : 0 < delta) (V : Row)
    (h : ∀ t, domain t → 0 ≤ view V t) : cone V := by
  refine ⟨h none trivial,?_⟩
  intro t ht
  have H := h (some t) ht
  rw [← mul_nonneg_iff_of_pos_left hd]
  rw [mul_add,← mul_assoc,mul_comm delta (_ / delta),div_mul_cancel₀ _ hd.ne']
  exact H

structure Chart (n : ℕ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  value : Fin n → ℝ
  ε : ℝ

variable {n : ℕ} (C : Chart n)

/-- The control enclosure assumptions. For lag t use Bernstein weights
times exact loss controls. The isolated column takes mass one at None.
Zero mass is allowed. All comparisons are against rounded controls. -/
def Represents (V : Row) : Prop :=
  ∀ t, domain t → ∃ p X Y : Fin n → ℝ,
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = weight t ∧
    (∀ i, |X i - C.x i| ≤ C.ε) ∧ (∀ i, |Y i - C.y i| ≤ C.ε) ∧
    (∑ i, p i * X i) = view (coord 25) t ∧
    (∑ i, p i * Y i) = view (coord 57) t ∧
    (∑ i, p i * C.value i) ≤ view V t

lemma bound {l u x X z ε : ℝ} (inside : x ∈ Set.Icc l u) (err : |X-z| ≤ ε) (a : ℝ) :
    a * (Mixture.endpoint a (l-ε) (u+ε) - z) ≤ a * (x-X) := by
  unfold Mixture.endpoint
  rcases abs_le.mp err with ⟨hl,hu⟩
  split
  · next ha => exact mul_le_mul_of_nonpos_left (by linarith [inside.2]) ha.le
  · next ha => exact mul_le_mul_of_nonneg_left (by linarith [inside.1]) (le_of_not_gt ha)

/-- Slopes are selected once per row. Thresholds already include any
outward rounding debits, in the same units as the checked real part. -/
def Pass (l u r s a b μ : ℝ) : Prop :=
  ∀ i, μ ≤ C.value i + a * (Mixture.endpoint a (l-C.ε) (u+C.ε) - C.x i) +
                     b * (Mixture.endpoint b (r-C.ε) (s+C.ε) - C.y i)

theorem restore {V : Row} {l u r s a b x y μ : ℝ} (σ : ℝ)
    (hd : 0 < delta) (reprs : Represents C V)
    (ix : x ∈ Set.Icc l u) (iy : y ∈ Set.Icc r s)
    (good : Pass C l u r s a b μ) :
    Supported x y σ (V - plain μ) := by
  refine ⟨a,b,0,view_cone hd _ ?_⟩
  intro t ht
  obtain ⟨p,X,Y,hp,hw,ex,ey,hx,hy,hv⟩ := reprs t ht
  rw [views,← hw,← hx,← hy]
  have claim : 0 ≤ ∑ i, p i * (C.value i - μ + a * (x-X i) + b * (y-Y i)) := by
    refine sum_nonneg fun i _ => mul_nonneg (hp i) ?_
    linarith [good i,bound ix (ex i) a,bound iy (ey i) b]
  have same : (∑ i, p i * (C.value i - μ + a * (x-X i) + b * (y-Y i))) =
      (∑ i, p i * C.value i) - μ * (∑ i, p i) + a * (x * (∑ i, p i) - ∑ i, p i * X i) +
      b * (y * (∑ i, p i) - ∑ i, p i * Y i) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith

theorem restore_strict {V : Row} {l u r s a b x y μ : ℝ} (σ : ℝ)
    (hd : 0 < delta) (reprs : Represents C V)
    (ix : x ∈ Set.Icc l u) (iy : y ∈ Set.Icc r s)
    (good : Pass C l u r s a b μ) (positive : 0 < μ) :
    Strict x y σ V := ⟨μ, positive, restore C σ hd reprs ix iy good⟩

end
end ER01.Cert.Table
#print axioms ER01.Cert.Table.restore
#print axioms ER01.Cert.Table.restore_strict
