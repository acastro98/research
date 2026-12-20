import Tent

/-!
ER01. Shifts of the unit tent and the explicit transform identity
for the linearly interpolated ordered-difference counts.
-/
open Set MeasureTheory intervalIntegral
open Complex (I exp)

namespace ER01
noncomputable section

def span : ℝ := 501/500

lemma triangle_interval (q : ℂ) {a b : ℝ} (ha : a ≤ -1) (hb : 1 ≤ b) :
    (∫ x in a..b, atomTent q x) = ∫ x in (-1:ℝ)..1, atomTent q x := by
  have H : Function.support (atomTent q) ⊆ Ioc (-1) 1 := by
    intro x h
    change atomTent q x ≠ 0 at h
    by_contra hn
    have hh : 1 ≤ |x| := by
      by_contra hh
      obtain ⟨hl,hu⟩ := abs_lt.mp (not_le.mp hh)
      exact hn ⟨hl,hu.le⟩
    exact h (by simp [atomTent,tent,max_eq_right (sub_nonpos.mpr hh)])
  rw [integral_eq_integral_of_support_subset (H.trans (Ioc_subset_Ioc ha hb)),
      integral_eq_integral_of_support_subset H]

lemma pair_transform {n : ℝ} (hn : 501 ≤ n) {k : ℝ} (hk : |k| ≤ n) (z : ℂ) :
    (∫ t in -span..span, (tent (n*t-k) : ℂ) * phase z t) =
       (n:ℂ)⁻¹ * phase z (k/n) * kernel n z ^ 2 := by
  have hp : 0 < n := by linarith
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let q := I*z/n
  have eq (t : ℝ) : (tent (n*t-k) : ℂ) * phase z t =
      phase z (k/n) * atomTent q (n*t-k) := by
    unfold phase atomTent
    rw [mul_left_comm,← Complex.exp_add]
    dsimp only [q]
    push_cast
    congr 2
    field_simp
    ring
  have lo : n*(-span)-k ≤ -1 := by unfold span; linarith [(abs_le.mp hk).1]
  have hi : 1 ≤ n*span-k := by unfold span; linarith [(abs_le.mp hk).2]
  simp_rw [eq]
  rw [integral_const_mul, integral_comp_mul_left (fun u => atomTent q (u-k)) hp.ne',
      integral_comp_sub_right (atomTent q), triangle_interval q lo hi]
  dsimp only [q]
  rw [kernel_tent hp,Complex.real_smul,Complex.ofReal_inv]
  ring

lemma bound_lag {n : ℕ} {A : Finset ℕ} (h : A ⊆ Finset.range (n+1))
    {p : ℕ × ℕ} (hp : p ∈ A ×ˢ A) : |lag p| ≤ n := by
  have hi : (p.1:ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp (h (Finset.mem_product.mp hp).1))
  have hj : (p.2:ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp (h (Finset.mem_product.mp hp).2))
  rw [lag,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2]

def spectrum (n : ℕ) (A : Finset ℕ) (z : ℂ) : ℂ :=
  (∑ i ∈ A, phase z ((i:ℝ)/n)) / (A.card:ℂ)

lemma split_phase (p : ℕ × ℕ) (n : ℕ) (z : ℂ) :
    phase z (lag p / n) =
      phase (-z) ((p.1:ℝ)/n) * phase z ((p.2:ℝ)/n) := by
  unfold phase lag
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem finite_transform {n : ℕ} {A : Finset ℕ} (hn : 501 ≤ n)
    (h : A ⊆ Finset.range (n+1)) (hcard : A.Nonempty) (z : ℂ) :
    (∫ t in -span..span, (density n A t : ℂ) * phase z t) =
      ((target:ℂ) * kernel n z ^ 2) * spectrum n A z * spectrum n A (-z) := by
  let f (p : ℕ × ℕ) (t : ℝ) := (tent (n*t-lag p):ℂ) * phase z t
  have hnn : (501:ℝ) ≤ n := by exact_mod_cast hn
  have cont (p : ℕ × ℕ) : Continuous (f p) := by
    dsimp only [f,tent,phase]
    apply Continuous.mul
    · exact Complex.continuous_ofReal.comp
        ((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs).max
         continuous_const)
    · exact ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
  have eq (t : ℝ) : (density n A t:ℂ)*phase z t =
      ((target:ℂ)*n/(A.card:ℂ)^2)*(∑ p ∈ A ×ˢ A, f p t) := by
    unfold density grid
    push_cast
    rw [mul_assoc,Finset.sum_mul]
  simp_rw [eq]
  rw [integral_const_mul, integral_finset_sum (f:=f)
        (fun p _ => (cont p).intervalIntegrable _ _)]
  have sum : (∑ p ∈ A ×ˢ A, ∫ t in -span..span, f p t) =
      ∑ p ∈ A ×ˢ A, (n:ℂ)⁻¹ * phase (-(z:ℂ)) ((p.1:ℝ)/n)
                         * phase z ((p.2:ℝ)/n) * kernel n z ^ 2 := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only [f]
    rw [pair_transform hnn (bound_lag h hp), split_phase,Complex.ofReal_natCast]
    ring
  rw [sum, Finset.sum_product]
  dsimp only [spectrum]
  simp only [← Finset.sum_mul,← Finset.mul_sum]
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (A.card:ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hcard).ne'
  field_simp
  ring

end
end ER01
#print axioms ER01.finite_transform
