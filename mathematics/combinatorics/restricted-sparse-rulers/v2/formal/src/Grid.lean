import Small

/-!
ER01. Direct checks of both edge knots, spacing and support.
A uniform cell around a mark has a triangular autocorrelation.
-/
open Finset
namespace ER01
noncomputable section

def lag (p : ℕ × ℕ) : ℝ := (p.2:ℝ) - p.1

def tent (u : ℝ) : ℝ := max (1 - |u|) 0

def grid (A : Finset ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ A ×ˢ A, tent (u-lag p)

lemma has_lag {A : Finset ℕ} {n k : ℕ} (h : Covers n A) (hk : k ≤ n) :
    ∃ p ∈ A ×ˢ A, lag p = k := by
  obtain ⟨i,hi,j,hj,d⟩ := h k hk
  by_cases z : k = 0
  · exact ⟨(i,i),mem_product.mpr ⟨hi,hi⟩,by simp [lag,z]⟩
  have v : j = k+i := by omega
  exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,by simp [lag,v]⟩

lemma grid_even (A : Finset ℕ) (u : ℝ) : grid A (-u) = grid A u := by
  unfold grid
  rw [sum_product, sum_product, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [tent,lag]
  rw [show -u - ((i:ℝ)-j) = -(u - (j-i)) by ring, abs_neg]

lemma grid_positive {n : ℕ} {A : Finset ℕ} (hn : 0 < n) (h : Covers n A)
    {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ n) : 1 ≤ grid A u := by
  have pair : ∃ k : ℕ, k < n ∧ k ≤ u ∧ u ≤ (k:ℝ)+1 := by
    by_cases small : ⌊u⌋₊ < n
    · exact ⟨_,small,Nat.floor_le hl,(Nat.lt_floor_add_one u).le⟩
    · have e : ⌊u⌋₊ = n := le_antisymm (Nat.floor_le_of_le hu) (by omega)
      have lo := Nat.floor_le hl
      rw [e] at lo
      refine ⟨n-1, by omega,?_,?_⟩ <;> rw [Nat.cast_sub hn] <;> push_cast <;> linarith
  obtain ⟨k,hk,h1,h2⟩ := pair
  obtain ⟨p,hp,ep⟩ := has_lag h hk.le
  obtain ⟨q,hq,eq⟩ := has_lag h hk
  rw [Nat.cast_succ] at eq
  have ne : p ≠ q := by intro he; rw [he] at ep; linarith
  have sub : ({p,q} : Finset (ℕ × ℕ)) ⊆ A ×ˢ A := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl <;> assumption
  unfold grid
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun z _ _ => le_max_right (1-|u-lag z|) 0))
  rw [sum_insert (by simpa using ne : p ∉ ({q} : Finset (ℕ × ℕ))),
    sum_singleton, ep, eq]
  unfold tent
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]
  exact le_trans (le_of_eq (by ring)) (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem grid_cover {n : ℕ} {A : Finset ℕ} (hn : 0 < n) (h : Covers n A)
    {u : ℝ} (hu : |u| ≤ n) : 1 ≤ grid A u := by
  have hi := grid_positive hn h (abs_nonneg _) hu
  rcases le_total 0 u with hz|hz
  · simpa only [abs_of_nonneg hz] using hi
  · simpa only [abs_of_nonpos hz,grid_even] using hi

theorem grid_outside {n : ℕ} {A : Finset ℕ} (h : A ⊆ range (n+1)) {u : ℝ}
    (hu : (n:ℝ)+1 ≤ |u|) : grid A u = 0 := by
  apply sum_eq_zero
  rintro ⟨i,j⟩ hp
  have hi : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (h (mem_product.mp hp).1))
  have hj : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp (h (mem_product.mp hp).2))
  have bound : |lag (i,j)| ≤ n := by
    simp only [lag,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have e := abs_sub_abs_le_abs_sub u (lag (i,j))
  exact max_eq_right (by linarith)

def density (n : ℕ) (A : Finset ℕ) (t : ℝ) : ℝ :=
  (target*n/(A.card:ℝ)^2) * grid A (n*t)

theorem density_cover {n : ℕ} {A : Finset ℕ} (hn : 0 < n) (h : Covers n A)
    (low : (A.card:ℝ)^2 ≤ target*n) {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ density n A t := by
  obtain ⟨i,hi,_⟩ := h 0 (Nat.zero_le _)
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩)
  have h0 : 1 ≤ target*n/(A.card:ℝ)^2 := by rw [le_div_iff (by positivity),one_mul]; exact low
  refine one_le_mul_of_one_le_of_one_le h0 (grid_cover hn h ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) ht

theorem density_outside {n : ℕ} {A : Finset ℕ} (hn : 501 ≤ n) (h : A ⊆ range (n+1))
    {t : ℝ} (ht : 501/500 ≤ |t|) : density n A t = 0 := by
  have hu : (n:ℝ)+1 ≤ |(n:ℝ)*t| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    have hl : (501:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]
  rw [density,grid_outside h hu,mul_zero]

end
end ER01
#print axioms ER01.grid_cover
#print axioms ER01.density_cover
#print axioms ER01.density_outside
