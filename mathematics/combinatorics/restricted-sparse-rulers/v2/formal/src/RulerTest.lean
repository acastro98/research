import Riemann

/-! Any nonnegative continuous test of the lag law dominates the grid. -/
namespace ER01.Asym
open Finset
noncomputable section

lemma test_pairs {n : ℕ} {A : Finset ℕ} (h : Covers n A)
    {g : ℝ → ℝ} (pos : ∀ u, 0 ≤ g u) :
    (∑ k ∈ range n, (g (((k:ℝ)+1)/n) + g (-(((k:ℝ)+1)/n)))) ≤
    ∑ p ∈ A ×ˢ A, g ((p.1:ℝ)/n - (p.2:ℝ)/n) := by
  obtain ⟨i,j,hij⟩ := selected h
  let D := range n ×ˢ (univ : Finset Bool)
  let f (z : ℕ × Bool) := if z.2 then (j z.1, i z.1) else (i z.1, j z.1)
  have incl : D.image f ⊆ A ×ˢ A := by
    intro p hp
    obtain ⟨⟨k,b⟩,hk,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hj,_⟩ := hij k (mem_range.mp (mem_product.mp hk).1)
    cases b <;> simp [f, hi, hj]
  have inj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b := by
    rintro ⟨k,b⟩ hk ⟨l,c⟩ hl
    have dk := (hij k (mem_range.mp (mem_product.mp hk).1)).2.2
    have dl := (hij l (mem_range.mp (mem_product.mp hl).1)).2.2
    cases b <;> cases c <;> simp [f] <;> omega
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => pos _)
  rw [sum_image inj,sum_product]
  apply sum_congr rfl
  intro k hk
  rw [Fintype.sum_bool]
  simp only [f,if_true,Bool.false_eq_true,if_false]
  rw [(hij k (mem_range.mp hk)).2.2]
  push_cast
  congr 2 <;> ring

lemma positive_card {n : ℕ} {A : Finset ℕ} (h : A ∈ restricted n) : 0 < A.card := by
  obtain ⟨i,hi,_⟩ := (mem_restricted.mp h).2 0 (Nat.zero_le _)
  exact Finset.card_pos.mpr ⟨i,hi⟩

theorem grid_dominated {n : ℕ} {A : Finset ℕ} (h : A ∈ restricted n)
    {f : ℝ → ℝ} (hf : Continuous f) (pos : ∀ u, 0 ≤ f u) :
    gridSum n f ≤ ((A.card:ℝ)^2/n)*differences U (quantile A n) f := by
  have hp := positive_card h
  have ha : (A.card:ℝ) ≠ 0 := by positivity
  obtain ⟨sub,cover⟩ := mem_restricted.mp h
  rw [quantile_pairs hp sub hf,gridSum]
  refine le_trans (div_le_div_of_nonneg_right (test_pairs cover pos) (Nat.cast_nonneg n)) ?_
  exact le_of_eq (by
    rw [div_mul_eq_mul_div,←mul_div_assoc,mul_comm ((A.card:ℝ)^2),mul_div_cancel_right₀ _ (pow_ne_zero 2 ha)])

end
end ER01.Asym
#print axioms ER01.Asym.test_pairs
#print axioms ER01.Asym.grid_dominated
