import MarkGrid
import Net

/-! Recover arbitrary complex test coefficients, with their two correcting
slopes, from the exact factors used by the 40 directional tests. -/
namespace ER01.Cert
open ER01.Net
noncomputable section

def Tilt (x y σ : ℝ) (P : Row) (z : ℂ) (t : ℝ) : Prop :=
  Supported x y σ (plain t - z • P)

def GridCap (x y σ : ℝ) (P : Row) (a : ℝ) : Prop :=
  ∀ r : ℂ, quarter r → ∀ k : ℕ, k ≤ 9 →
    Tilt x y σ P (r * D k) ((199/200)*N k*a)

variable {x y σ a b t : ℝ} {P : Row} {z w : ℂ}

lemma tilt_scale (h : Tilt x y σ P z a) (ht : 0 ≤ t) :
    Tilt x y σ P (t*z) (t*a) := by
  have H := supported_scale ht h
  unfold Tilt
  rw [row_twice,Complex.ofReal_mul,← plain_scale,← row_diff]
  exact H

lemma tilt_add (h : Tilt x y σ P z a) (g : Tilt x y σ P w b) :
    Tilt x y σ P (z+w) (a+b) := by
  unfold Tilt
  rw [add_row,Complex.ofReal_add,plain_add]
  have H := supported_add h g
  convert H using 1
  abel

lemma tilt_weaken (h : Tilt x y σ P z a) (hd : 0 < delta) (ab : a ≤ b) :
    Tilt x y σ P z b := by
  have H := supported_add h (supported_const hd (sub_nonneg.mpr ab))
  unfold Tilt
  rw [Complex.ofReal_sub,plain_sub] at H
  convert H using 1
  abel

lemma endpoint (grid : GridCap x y σ P a) {r : ℂ} (hr : quarter r) :
    Tilt x y σ P (r * D 10) ((199/200)*N 10*a) := by
  have q : quarter (r*(-Complex.I)) := by
    rcases hr with h|h|h|h <;> rw [h] <;> simp [quarter]
  have H := tilt_scale (grid _ q 0 (by decide)) (by norm_num : (0:ℝ) ≤ 2)
  have E : r * D 10 = ((2:ℝ):ℂ) * (r * -Complex.I * D ((0:ℕ):ℝ)) := by
    have H' : D 10 = ((2:ℝ):ℂ) * (-Complex.I * D ((0:ℕ):ℝ)) := by
      apply Complex.ext <;> norm_num [D,Complex.mul_re,Complex.mul_im]
    rw [H']
    ring
  rw [E,show (199/200)*N 10*a = 2*((199/200)*N ((0:ℕ):ℝ)*a) by simp [N]; ring]
  exact H

theorem cap_of_grid (hd : 0 < delta) (ha : 0 ≤ a)
    (grid : GridCap x y σ P a) : Cap x y σ P a := by
  intro z
  obtain ⟨r,k,X,Y,hr,hk,hx,hy,E,ineq⟩ := decompose z
  have next : Tilt x y σ P (r * D ((k:ℝ)+1)) ((199/200)*N ((k:ℝ)+1)*a) := by
    by_cases h : k+1 ≤ 9
    · simpa only [Nat.cast_add,Nat.cast_one] using grid r hr (k+1) h
    · have R : k = 9 := by omega
      rw [R,show ((9:ℕ):ℝ)+1 = 10 by norm_num]
      exact endpoint grid hr
  have result := tilt_add (tilt_scale (grid r hr k hk) hx) (tilt_scale next hy)
  rw [← E] at result
  apply tilt_weaken result hd
  calc
    _ = (199/200)*(X*N k+Y*N ((k:ℝ)+1))*a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ineq ha

def ProjectedDisk (x y σ : ℝ) (W : Window) : Prop :=
  W.Settings ∧ GridCap x y σ (pred W) W.a ∧ GridCap x y σ (change W) W.g ∧
  Strip x y σ (pred W) W.p ∧ (∀ v, ‖v‖ ≤ W.r → Cap x y σ (curvature W v) W.J)

def ProjectedTest : Prop :=
  0 < delta ∧ Covered 25 ∧ Covered 57 ∧
  ∀ x y σ : ℝ, inBand x → inBand y → σ ∈ Set.Icc (0:ℝ) 1 →
    ∃ (d : ℕ) (W : Fin d → Window), (∀ j, ProjectedDisk x y σ (W j)) ∧
      GridWords x y σ W

theorem point_of_projected (h : ProjectedTest) : PointTest := by
  apply point_of_controls
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x y σ hx hy hs
  obtain ⟨d,W,disks,words⟩ := h.2.2.2 x y σ hx hy hs
  refine ⟨d,W,?_,words⟩
  intro j
  obtain ⟨ok,cap,der,rest⟩ := disks j
  exact ⟨ok,cap_of_grid h.1 ok.2.2.2.1 cap,cap_of_grid h.1 ok.2.2.2.2.1 der,rest⟩

theorem projected_uniform (test : ProjectedTest) :
    ∃ b : ℝ, Real.sqrt (1949/800) < b ∧
      ∀ n : ℕ, 1 ≤ n → b ≤ (F n:ℝ)/Real.sqrt n :=
  Asym.uniform_ratio (point_of_projected test)

end
end ER01.Cert
#print axioms ER01.Cert.endpoint
#print axioms ER01.Cert.cap_of_grid
#print axioms ER01.Cert.point_of_projected
#print axioms ER01.Cert.projected_uniform
