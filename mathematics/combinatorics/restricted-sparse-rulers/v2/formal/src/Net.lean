import Foundation

/-! Geometry of the 40 rational directions in the integer verification.
Multipliers are conjugated because the verifier uses a real dot product. -/
namespace ER01.Net
noncomputable section

def D (k : ℝ) : ℂ := ⟨100-k^2,-20*k⟩
def N (k : ℝ) : ℝ := 100+k^2
def quarter (r : ℂ) : Prop := r = 1 ∨ r = Complex.I ∨ r = -1 ∨ r = -Complex.I

lemma rotate (z : ℂ) :
    ∃ r v : ℂ, quarter r ∧ 0 ≤ v.re ∧ v.im ≤ 0 ∧ z = r*v := by
  rcases le_total 0 z.re with a | a <;> rcases le_total z.im 0 with b | b
  · exact ⟨1,z,Or.inl rfl,a,b,(one_mul z).symm⟩
  · refine ⟨Complex.I,⟨z.im,-z.re⟩,Or.inr (Or.inl rfl), b,neg_nonpos.mpr a,?_⟩
    apply Complex.ext <;> simp
  · refine ⟨-Complex.I,⟨-z.im,z.re⟩,Or.inr (Or.inr (Or.inr rfl)),neg_nonneg.mpr b,a,?_⟩
    apply Complex.ext <;> simp
  · refine ⟨-1,-z,Or.inr (Or.inr (Or.inl rfl)),neg_nonneg.mpr a,neg_nonpos.mpr b,?_⟩
    simp

lemma cross (f : ℕ → ℝ) (start : 0 ≤ f 0) (n : ℕ) (stop : f (n+1) ≤ 0) :
    ∃ k : ℕ, k ≤ n ∧ 0 ≤ f k ∧ f (k+1) ≤ 0 := by
  induction n with
  | zero => exact ⟨0,le_refl _,start,stop⟩
  | succ n ih =>
    rcases le_total 0 (f (n+1)) with pos | neg
    · exact ⟨n+1,le_refl _,pos,stop⟩
    · obtain ⟨k,c,b,d⟩ := ih neg
      exact ⟨k,c.trans (Nat.le_succ n),b,d⟩

def det (v : ℂ) (k : ℝ) : ℝ := (k^2-100)*v.im-20*k*v.re

lemma span (v : ℂ) (a : 0 ≤ v.re) (b : v.im ≤ 0) :
    ∃ (k : ℕ) (X Y : ℝ), k ≤ 9 ∧ 0 ≤ X ∧ 0 ≤ Y ∧
      v = X * D k + Y * D ((k:ℝ)+1) := by
  obtain ⟨k,hk,A,B⟩ := cross (fun i => det v i)
    (by norm_num [det]; linarith) 9 (by norm_num [det]; linarith)
  change det v ↑(k+1) ≤ 0 at B
  rw [Nat.cast_add,Nat.cast_one] at B
  have hn : (0:ℝ) < 20*(100+(k:ℝ)+(k:ℝ)^2) := by positivity
  refine ⟨k,-det v ((k:ℝ)+1)/(20*(100+(k:ℝ)+(k:ℝ)^2)),
    det v k/(20*(100+(k:ℝ)+(k:ℝ)^2)),hk,
    div_nonneg (neg_nonneg.mpr B) hn.le,div_nonneg A hn.le,?_⟩
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,D,det] <;>
    field_simp [hn.ne'] <;> ring

lemma chord (k X Y : ℝ) (hk : 0 ≤ k) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (199/200)*(X*N k+Y*N (k+1)) ≤ ‖X * D k + Y * D (k+1)‖ := by
  have id : ‖X * D k + Y * D (k+1)‖^2 = (X*N k+Y*N (k+1))^2-400*X*Y := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [D,N,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    ring
  have bound : 100*101 ≤ N k * N (k+1) := by
    unfold N
    exact mul_le_mul (by nlinarith) (by nlinarith) (by norm_num) (by positivity)
  have lower : 40400*X*Y ≤ (X*N k+Y*N (k+1))^2 := by
    have H := mul_le_mul_of_nonneg_left bound (mul_nonneg hx hy)
    nlinarith [sq_nonneg (X*N k-Y*N (k+1))]
  have H : ((199/200)*(X*N k+Y*N (k+1)))^2 ≤ ‖X * D k + Y * D (k+1)‖^2 := by
    rw [id,mul_pow]
    linarith [mul_nonneg hx hy]
  exact (sq_le_sq.mp H).trans' (le_abs_self _) |>.trans (le_of_eq (abs_of_nonneg (norm_nonneg _)))

theorem decompose (z : ℂ) :
    ∃ (r : ℂ) (k : ℕ) (X Y : ℝ), quarter r ∧ k ≤ 9 ∧ 0 ≤ X ∧ 0 ≤ Y ∧
      z = X * (r * D k) + Y * (r * D ((k:ℝ)+1)) ∧
      (199/200)*(X*N k+Y*N ((k:ℝ)+1)) ≤ ‖z‖ := by
  obtain ⟨r,v,hr,a,b,E⟩ := rotate z
  obtain ⟨k,X,Y,hk,hx,hy,Dv⟩ := span v a b
  refine ⟨r,k,X,Y,hr,hk,hx,hy,?_,?_⟩
  · rw [E,Dv]
    ring
  · have u : ‖r‖ = 1 := by
      rcases hr with h|h|h|h <;> rw [h] <;> simp
    rw [E,norm_mul,u,one_mul,Dv]
    exact chord k X Y (Nat.cast_nonneg _) hx hy

end
end ER01.Net
#print axioms ER01.Net.span
#print axioms ER01.Net.chord
#print axioms ER01.Net.decompose
