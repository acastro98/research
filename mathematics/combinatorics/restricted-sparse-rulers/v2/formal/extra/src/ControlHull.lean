import Bernstein

/-! Simultaneous controls for arbitrary complex polynomial coordinates, with
allocated Taylor residuals. The same real weights work for every component. -/
namespace ER01.Bernstein
noncomputable section
open Finset

def mix (d : ℕ) (u : ℝ) (v : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range (d+1), (weight d i u:ℂ) * v i

def ctrl (d : ℕ) (a : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ k ∈ range (d+1), (((i.choose k:ℝ)/(d.choose k:ℝ):ℝ):ℂ) * a k

def poly (d : ℕ) (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ k ∈ range (d+1), ((u^k:ℝ):ℂ)*a k

lemma exact_poly (d : ℕ) (a : ℕ → ℂ) (u : ℝ) :
    mix d u (ctrl d a) = poly d a u := by
  unfold mix ctrl poly
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have K : k ≤ d := Nat.lt_succ.mp (mem_range.mp hk)
  simp only [← mul_assoc,← sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,power K u]

def capacity (d : ℕ) (u : ℝ) (e : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (d+1), weight d i u * e i

lemma last_only (d : ℕ) (u r : ℝ) :
    capacity d u (fun i => if i=d then r else 0) = u^d*r := by
  simp [capacity,weight,mul_ite]

lemma uniform_error (d : ℕ) (u r : ℝ) :
    capacity d u (fun _ => r) = r := by
  rw [capacity,← sum_mul,unity,one_mul]

lemma last_bound {d q : ℕ} {u r : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (hq : d ≤ q) :
    u^q * r ≤ capacity d u (fun i => if i=d then r else 0) := by
  rw [last_only]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu.1 hu.2 hq) hr

lemma allocate {d : ℕ} {u : ℝ} {e : ℕ → ℝ} {z : ℂ}
    (he : ∀ i, 0 ≤ e i) (hz : ‖z‖ ≤ capacity d u e) :
    ∃ r : ℕ → ℂ, (∀ i, ‖r i‖ ≤ e i) ∧ mix d u r = z := by
  let B := capacity d u e
  have hb : 0 ≤ B := le_trans (norm_nonneg _) hz
  rcases hb.eq_or_lt with h0|hp
  · have zero : z = 0 := norm_le_zero_iff.mp (hz.trans h0.ge)
    exact ⟨fun _ => 0,fun i => by simpa using he i,by simp [mix,zero]⟩
  refine ⟨fun i => ((e i:ℂ) / (B:ℂ)) * z,?_,?_⟩
  · intro i
    rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (he i),abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hz (div_nonneg (he i) hp.le)).trans
      (le_of_eq (div_mul_cancel₀ _ hp.ne'))
  · have E : ∑ i ∈ range (d+1), (weight d i u:ℂ) * (e i:ℂ) = (B:ℂ) := by
      simp only [B,capacity,Complex.ofReal_sum,Complex.ofReal_mul]
    have nz : (B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    unfold mix
    simp only [← mul_assoc,← sum_mul,← mul_div_assoc,← sum_div,E,div_self nz,one_mul]

lemma representative {d : ℕ} {u : ℝ} {e : ℕ → ℝ} {z : ℂ} {a : ℕ → ℂ}
    (he : ∀ i, 0 ≤ e i) (hz : ‖z - poly d a u‖ ≤ capacity d u e) :
    ∃ v : ℕ → ℂ, (∀ i, ‖v i - ctrl d a i‖ ≤ e i) ∧ mix d u v = z := by
  obtain ⟨r,h,equal⟩ := allocate he hz
  refine ⟨fun i => r i + ctrl d a i,fun i => by simpa using h i,?_⟩
  rw [show mix d u (fun i => r i+ctrl d a i) = mix d u r + mix d u (ctrl d a) by
       simp only [mix,mul_add,sum_add_distrib],equal,exact_poly,sub_add_cancel]

theorem joint {J : Type} {d : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (a : J → ℕ → ℂ) (e : J → ℕ → ℝ) (z : J → ℂ)
    (he : ∀ j i, 0 ≤ e j i)
    (hz : ∀ j, ‖z j - poly d (a j) u‖ ≤ capacity d u (e j)) :
    (∀ i, 0 ≤ weight d i u) ∧ (∑ i ∈ range (d+1), weight d i u = 1) ∧
    ∃ v : J → ℕ → ℂ, ∀ j, (∀ i, ‖v j i - ctrl d (a j) i‖ ≤ e j i) ∧
      mix d u (v j) = z j := by
  refine ⟨nonneg hu d,unity d u,?_⟩
  exact Classical.axiomOfChoice fun j => representative (he j) (hz j)

end
end ER01.Bernstein
#print axioms ER01.Bernstein.exact_poly
#print axioms ER01.Bernstein.last_bound
#print axioms ER01.Bernstein.uniform_error
#print axioms ER01.Bernstein.allocate
#print axioms ER01.Bernstein.joint
