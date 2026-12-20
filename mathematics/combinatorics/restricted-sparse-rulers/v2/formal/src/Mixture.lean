import Foundation

/-!
ER01. Finite averaging for the two-coordinate affine test. This part
is independent of the complex root construction. It includes the
normalized ratio of Bernstein convex combinations and a linear
majorant for the square root of the common slack.
-/
open Finset
namespace ER01.Mixture
noncomputable section

variable {K J : Type} [Fintype K] [Fintype J]

def avg (p u : K → ℝ) : ℝ := ∑ i, p i * u i

def Mix (p : K → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma const {p : K → ℝ} (h : Mix p) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg,← sum_mul,h.2,one_mul]

lemma add (p u v : K → ℝ) : avg p (fun i => u i + v i) = avg p u + avg p v := by
  simp only [avg,mul_add,sum_add_distrib]

lemma sub (p u v : K → ℝ) : avg p (fun i => u i - v i) = avg p u - avg p v := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma scale (p u : K → ℝ) (a : ℝ) : avg p (fun i => a*u i) = a * avg p u := by
  rw [avg,avg,mul_sum]
  apply sum_congr rfl
  intros
  ring

lemma swap (p : K → ℝ) (u : J → K → ℝ) :
    avg p (fun i => ∑ j, u j i) = ∑ j, avg p (u j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma strict {p u : K → ℝ} (h : Mix p) {b : ℝ} (hu : ∀ i, b < u i) :
    b < avg p u := by
  have some : ∃ i, 0 < p i := by
    by_contra! hz
    have H := sum_nonpos (s:=univ) (fun i _ => hz i)
    rw [h.2] at H
    exact (by norm_num : ¬ (1:ℝ) ≤ 0) H
  obtain ⟨i,hi⟩ := some
  rw [← const h b]
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hu j).le (h.1 j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hu i) hi⟩

/-- Eliminate a common denominator by one common change of weights.
Zero denominator columns are allowed exactly when their numerator
contribution vanishes. -/
theorem normalize {p d : K → ℝ} (hp : Mix p) (hd : ∀ i, 0 ≤ d i)
    (pos : 0 < avg p d) :
    ∃ a : K → ℝ, Mix a ∧ ∀ u : K → ℝ, (∀ i, d i = 0 → u i = 0) →
      avg p u / avg p d = avg a (fun i => u i / d i) := by
  refine ⟨fun i => p i * d i / avg p d,⟨?_,?_⟩,?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (hp.1 i) (hd i)) pos.le
  · rw [←sum_div]
    exact div_self pos.ne'
  · intro u zero
    unfold avg
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    by_cases h : d i = 0
    · simp [zero i h,h]
    have hn := pos.ne'
    unfold avg at hn
    field_simp [hn,h]
    ring

def endpoint (slope l u : ℝ) := if slope < 0 then u else l

lemma correction {p x : K → ℝ} {l u : ℝ} (h : Mix p)
    (hx : avg p x ∈ Set.Icc l u) (a : ℝ) :
    avg p (fun i => a*(endpoint a l u - x i)) ≤ 0 := by
  rw [scale,sub p (fun _ => endpoint a l u) x,const h]
  unfold endpoint
  split
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx.2)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hx.1)

theorem affine {p x y T : K → ℝ} {l u v w : ℝ} (h : Mix p)
    (hx : avg p x ∈ Set.Icc l u) (hy : avg p y ∈ Set.Icc v w) (a b : ℝ)
    (success : ∀ i, 0 < T i + a*(endpoint a l u - x i) + b*(endpoint b v w - y i)) :
    0 < avg p T := by
  have H := strict h (u:=fun i => T i + a*(endpoint a l u - x i) +
      b*(endpoint b v w - y i)) success
  rw [add,add] at H
  linarith [correction h hx a,correction h hy b]

lemma tangent {y v : ℝ} (hy : 0 < y) (hv : 0 ≤ v) :
    Real.sqrt v ≤ y/2 + (1/(2*y))*v := by
  have he := Real.sq_sqrt hv
  rw [show y/2+(1/(2*y))*v = (y^2+v)/(2*y) by field_simp; ring,
    le_div_iff (by positivity)]
  linarith [sq_nonneg (y-Real.sqrt v)]

/-- All modal first variations and the slack must use the same p.
Each row T may itself depend on the mark control under test. -/
theorem coupled {p star x y : K → ℝ} {l u v w : ℝ} (h : Mix p)
    (hx : avg p x ∈ Set.Icc l u) (hy : avg p y ∈ Set.Icc v w)
    (hs : 0 ≤ avg p star) (f : J → K → ℝ) (A D Y a b : ℝ)
    (hD : 0 ≤ D) (hY : 0 < Y)
    (success : ∀ i, 0 < A + (∑ j, f j i) - D * (Y/2 + (1/(2*Y))*star i) +
       a*(endpoint a l u - x i) + b*(endpoint b v w - y i)) :
    D*Real.sqrt (avg p star) < A + ∑ j, avg p (f j) := by
  have H := affine (T:=fun i => A + (∑ j, f j i)-D*(Y/2+(1/(2*Y))*star i))
      h hx hy a b success
  rw [sub,add,const h,swap,scale,add,const h,scale] at H
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tangent hY hs) hD) (sub_pos.mp H)

end
end ER01.Mixture
#print axioms ER01.Mixture.normalize
#print axioms ER01.Mixture.affine
#print axioms ER01.Mixture.coupled
