import Foundation

/-!
ER01. Restricted natural-number rulers, including the distance zero.
Independent formulation of the finite minimum from Erdős problem 170.
-/
open Finset
namespace ER01
noncomputable section

def Covers (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ≤ n, ∃ i ∈ A, ∃ j ∈ A, j - i = k

open Classical in
def restricted (n : ℕ) : Finset (Finset ℕ) :=
  (range (n+1)).powerset.filter (Covers n)

lemma mem_restricted {n : ℕ} {A : Finset ℕ} :
    A ∈ restricted n ↔ A ⊆ range (n+1) ∧ Covers n A := by
  simp [restricted]

lemma full (n : ℕ) : range (n+1) ∈ restricted n := by
  refine mem_restricted.mpr ⟨le_rfl,?_⟩
  intro k hk
  exact ⟨0, by simp, k, mem_range.mpr (by omega), by simp⟩

def F (n : ℕ) : ℕ := ((restricted n).image card).min'
  (image_nonempty.mpr ⟨_, full n⟩)

lemma minimizer (n : ℕ) :
    ∃ A ∈ restricted n, A.card = F n := by
  exact mem_image.mp (min'_mem _ _)

lemma selected {n : ℕ} {A : Finset ℕ} (h : Covers n A) :
    ∃ i j : ℕ → ℕ, ∀ k < n, i k ∈ A ∧ j k ∈ A ∧ j k = k + 1 + i k := by
  have H (k : ℕ) : ∃ p : ℕ × ℕ, k < n →
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 = k + 1 + p.1 := by
    by_cases hk : k < n
    · obtain ⟨i,hi,j,hj,d⟩ := h (k+1) hk
      exact ⟨(i,j),fun _ => ⟨hi,hj,by dsimp; omega⟩⟩
    · exact ⟨(0,0), fun h' => (hk h').elim⟩
  exact ⟨fun k => (H k).choose.1,fun k => (H k).choose.2,fun k => (H k).choose_spec⟩

def phaseLoss (t : ℝ) (p : ℕ × ℕ) : ℝ :=
  1 - Real.cos (t*p.1 - t*p.2)

lemma total_loss (A : Finset ℕ) (t : ℝ) :
    ∑ p ∈ A ×ˢ A, phaseLoss t p ≤ (A.card : ℝ)^2 := by
  have hh : ∑ p ∈ A ×ˢ A, Real.cos (t*p.1 - t*p.2) =
      (∑ i ∈ A, Real.cos (t*i))^2 + (∑ i ∈ A, Real.sin (t*i))^2 := by
    simp only [sum_product, Real.cos_sub,sum_add_distrib, sq, sum_mul, mul_sum, mul_comm]
  simp only [phaseLoss,sum_sub_distrib,hh, sum_const, nsmul_eq_mul, mul_one, card_product,
    Nat.cast_mul]
  linarith [sq_nonneg (∑ i ∈ A, Real.cos (t*i)), sq_nonneg (∑ i ∈ A, Real.sin (t*i))]

/-- Every positive distance contributes both directed pairs exactly once
to a subset of the nonnegative loss. No distinct-difference assumption. -/
theorem leech {n : ℕ} {A : Finset ℕ} (h : Covers n A) (t : ℝ) :
    2 * ∑ k ∈ range n, (1 - Real.cos (t*((k:ℝ)+1))) ≤ (A.card:ℝ)^2 := by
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
  have bound : ∑ p ∈ D.image f, phaseLoss t p ≤ (A.card:ℝ)^2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg incl ?_) (total_loss A t)
    intros p _ _
    exact sub_nonneg.mpr (Real.cos_le_one _)
  rw [sum_image inj,sum_product] at bound
  refine le_trans (le_of_eq ?_) bound
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [Fintype.sum_bool]
  simp only [f,phaseLoss, if_true, Bool.false_eq_true, if_false]
  rw [(hij k (mem_range.mp hk)).2.2]
  push_cast
  rw [show t*(k+1+i k) - t*i k = t*(k+1) by ring,
      show t*i k - t*(k+1+i k) = -(t*(k+1)) by ring,Real.cos_neg]
  ring

end
end ER01
#print axioms ER01.minimizer
#print axioms ER01.leech
