import Adjust
import Uniform

/-!
ER01. A second entry point to PointTest through the two mark-control tests.
Only the algebraic implication is formalized. The control enclosures,
continuous projections, disk parameters and numerical inequalities still
have to be supplied by the conventional proof and the integer checker.
-/
namespace ER01.Cert
open Finset
noncomputable section

variable {J : Type} [Fintype J] {x y σ : ℝ} {V : Row}

/-- On one mark control, z is the true coefficient c*q of the predictor,
z₀ uses the rounded q in a coupled row and zero in a simple row.
u incorporates all terms independent of the lag before the price.
A charge e pays the multiplier error against the true predictor.
The rounded predictor times z₀ is separately enclosed in proving the
strict inequality. Neither test assumes a pointwise predictor bound. -/
def MarkCheck (x y σ : ℝ) (P : J → Row) (a : J → ℝ) (A : Row) : Prop :=
  ∃ (u : ℂ) (z z₀ : J → ℂ) (e : J → ℝ) (M : ℝ),
    0 ≤ M ∧ (∀ j, ‖z₀ j-z j‖ * a j ≤ e j) ∧
    A = (plain u + ∑ j, z j • P j) - plain (M*Real.sqrt σ:ℝ) ∧
    let B := plain u + ∑ j, (z₀ j • P j - plain (e j))
    Strict x y σ (B - plain M) ∨ ∃ Y : ℝ, 0 < Y ∧
      Strict x y σ (B - plain (M*(Y/2):ℝ) - ((M*(1/(2*Y)):ℝ):ℂ) • slack)

theorem mark_sound {P : J → Row} {a : J → ℝ} (hd : 0 < delta)
    (hs : σ ∈ Set.Icc (0:ℝ) 1) (cap : ∀ j, Cap x y σ (P j) (a j))
    (ok : MarkCheck x y σ P a V) : Strict x y σ V := by
  obtain ⟨u,z,z₀,e,M,hM,pay,rfl,H⟩ := ok
  have move (R : Row) (h : Strict x y σ
      ((plain u + ∑ j, (z₀ j • P j - plain (e j))) - R)) :
      Strict x y σ ((plain u + ∑ j, z j • P j) - R) := by
    rw [add_sub_right_comm] at h ⊢
    exact recover_products hd P z z₀ a e cap pay h
  rcases H with simple | ⟨Y,hY,coupled⟩
  · have gap : 0 ≤ M - M*Real.sqrt σ := by
      exact sub_nonneg.mpr (mul_le_of_le_one_right hM
        (by simpa using Real.sqrt_le_sqrt hs.2))
    have L := strict_add (move _ simple) (supported_const hd gap)
    convert L using 1
    rw [Complex.ofReal_sub,plain_sub]
    abel
  · apply recover_price hd hs.1 M Y hM hY
    rw [sub_sub] at coupled ⊢
    exact move _ coupled

/-- At each mark location choose common nonnegative weights. The
nonnegative gain covers any slack in the triangle bound on the cost. -/
def MarkHull (x y σ : ℝ) (P : J → Row) (a : J → ℝ) (A : Row) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (F : Fin n → Row) (gain : ℝ),
    Mixture.Mix p ∧ (∀ i, MarkCheck x y σ P a (F i)) ∧ 0 ≤ gain ∧
    A = (∑ i, (p i:ℂ) • F i) + plain gain

theorem hull_sound {P : J → Row} {a : J → ℝ} (hd : 0 < delta)
    (hs : σ ∈ Set.Icc (0:ℝ) 1) (cap : ∀ j, Cap x y σ (P j) (a j))
    (ok : MarkHull x y σ P a V) : Strict x y σ V := by
  obtain ⟨n,p,F,g,mix,passed,ng,rfl⟩ := ok
  exact strict_add (strict_mix hd p mix F (fun i => mark_sound hd hs cap (passed i)))
    (supported_const hd ng)

def GridWords (x y σ : ℝ) (W : J → Window) : Prop :=
  ∃ (Z : Row) (j₀ : J), Cap x y σ Z 1 ∧
    ∀ flag : J → Bool, flag j₀ = true →
    ∃ (C : ℂ) (c : J → ℂ) (u : J → Option J → ℂ),
    ∀ t ∈ Set.Icc (0:ℝ) 1, MarkHull x y σ (features Z W) (budget W)
      (plain (C * phase angle t) + (∑ j, testMode (W j) (flag j) (c j)
         (combination (features Z W) (u j)) (charge (budget W) (u j)) t)
        - plain (‖C‖ * price σ : ℝ))

def ControlTest : Prop :=
  0 < delta ∧ Covered 25 ∧ Covered 57 ∧
  ∀ x y σ : ℝ, inBand x → inBand y → σ ∈ Set.Icc (0:ℝ) 1 →
    ∃ (d : ℕ) (W : Fin d → Window), (∀ j, DiskChecks x y σ (W j)) ∧
      GridWords x y σ W

theorem point_of_controls (h : ControlTest) : PointTest := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x y σ hx hy hs
  obtain ⟨d,W,disks,Z,j,z,hj⟩ := h.2.2.2 x y σ hx hy hs
  refine ⟨d,W,disks,j,?_⟩
  intro flag bit
  obtain ⟨C,c,u,ok⟩ := hj flag bit
  have cap := feature_caps disks z
  refine ⟨C,c,fun i => combination (features Z W) (u i),
    fun i => charge (budget W) (u i),?_,?_⟩
  · intro i
    exact ⟨charge_nonneg (budget_nonneg disks) _,combined_cap h.1 cap _⟩
  · intro t ht
    exact hull_sound h.1 hs cap (ok t ht)

theorem controls_uniform (test : ControlTest) :
    ∃ b : ℝ, Real.sqrt (1949/800) < b ∧
      ∀ n : ℕ, 1 ≤ n → b ≤ (F n:ℝ)/Real.sqrt n :=
  Asym.uniform_ratio (point_of_controls test)

end
end ER01.Cert
#print axioms ER01.Cert.mark_sound
#print axioms ER01.Cert.hull_sound
#print axioms ER01.Cert.point_of_controls
#print axioms ER01.Cert.controls_uniform
