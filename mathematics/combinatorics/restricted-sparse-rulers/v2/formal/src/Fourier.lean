import Lift
import Obstruction

/-! Any orientations, including a common zero of the two factors, are allowed.
The new coefficients U, with caps d, may depend on the common lag law. -/
open MeasureTheory
open scoped BigOperators
namespace ER01
noncomputable section

structure Window where
  w : ℂ
  b : ℂ
  m : ℂ
  r : ℝ
  ρ : ℝ
  a : ℝ
  g : ℝ
  p : ℝ
  J : ℝ
  η : ℝ
  z : ℝ
  R : ℝ
  rate : ℝ

def Window.Regular (W : Window) : Prop :=
  0 ≤ W.ρ ∧ W.ρ < 1 ∧ 1 < (1-W.ρ)*Real.exp W.r ∧
  ‖W.m‖ ≤ W.a ∧ |W.m.re| ≤ W.p ∧
  SquareRule W.ρ (W.p+W.η) W.z W.R ∧ W.R+cubic W.ρ ≤ W.rate

def Window.Valid (W : Window) (G : ℂ → ℂ) : Prop :=
  W.Regular ∧ ∃ u, ‖u‖ ≤ W.ρ ∧ ‖u-W.m‖ ≤ W.η ∧ G (W.w + travel u) = 0

variable {X J : Type*} [MeasurableSpace X]

def phase (z : ℂ) (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * z)

def phi (μ : Measure X) (x : X → ℝ) (z : ℂ) : ℂ :=
  ∫ u, phase z (x u) ∂μ

def arg (s L : ℝ) (flag : Bool) (x : ℝ) : ℂ :=
  -Complex.I * (((if flag then x else L-x) - s : ℝ) : ℂ)

def mode (W : Window) (s L : ℝ) (flag : Bool) (x : ℝ) : ℂ :=
  Complex.exp (arg s L flag x * W.w)

theorem orientation {μ : Measure X} {x : X → ℝ} {w v R : ℂ}
    (hR : R ≠ 0) (L s : ℝ)
    (hi : ∀ z, Integrable (fun a => phase z (x a)) μ)
    (zero : R * phi μ x (w+v) * phi μ x (-(w+v)) = 0) :
    ∃ flag, let A := fun a => Complex.exp (arg s L flag (x a)*w) *
                                  Complex.exp (arg s L flag (x a)*v)
            Integrable A μ ∧ (∫ a, A a ∂μ) = 0 := by
  rcases mul_eq_zero.mp zero with h|h
  · have hh := (mul_eq_zero.mp h).resolve_left hR
    let d := Complex.exp (-Complex.I * ((L:ℂ)-(s:ℂ)) * (w+v))
    have eq : (fun a => Complex.exp (arg s L false (x a)*w) *
          Complex.exp (arg s L false (x a)*v)) =
        fun a => d * phase (w+v) (x a) := by
      funext a
      dsimp only [d,phase,arg]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Bool.false_eq_true, if_false, Complex.ofReal_sub]
      ring
    refine ⟨false,?_⟩
    dsimp only
    rw [eq]
    refine ⟨(hi _).const_mul _,?_⟩
    rw [integral_mul_left]
    exact mul_eq_zero_of_right _ hh
  · let d := Complex.exp (Complex.I * (s:ℂ) * (w+v))
    have eq : (fun a => Complex.exp (arg s L true (x a)*w) *
          Complex.exp (arg s L true (x a)*v)) =
        fun a => d * phase (-(w+v)) (x a) := by
      funext a
      dsimp only [d,phase,arg]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [if_true,Complex.ofReal_sub]
      ring
    refine ⟨true,?_⟩
    dsimp only
    rw [eq]
    refine ⟨(hi _).const_mul _,?_⟩
    rw [integral_mul_left]
    exact mul_eq_zero_of_right _ h


def payoff (W : Window) (s L : ℝ) (flag : Bool) (x : ℝ) (c U : ℂ) (d : ℝ) : ℝ :=
  score (mode W s L flag x) (arg s L flag x) W.m c U W.z W.η W.rate W.a d

def Separator [Fintype J] (W : J → Window) (L s θ b : ℝ) : Prop :=
  ∀ flag : J → Bool, ∃ (C : ℂ) (c U : J → ℂ) (d : J → ℝ), (∀ j, ‖U j‖ ≤ d j) ∧
    ∀ t ∈ Set.Icc (0:ℝ) L,
      ‖C‖ * b < (C * phase θ t).re + ∑ j, payoff (W j) s L (flag j) t (c j) (U j) (d j)

theorem fourierObstruction [Fintype J] {μ : Measure X} [IsProbabilityMeasure μ]
    {x : X → ℝ} {L s θ b : ℝ} {fac : ℂ → ℂ} {W : J → Window}
    (support : ∀ a, x a ∈ Set.Icc (0:ℝ) L) (shift : L ≤ 2*s ∧ s ≤ 179/200)
    (hR : ∀ j v, ‖v‖ ≤ (W j).r → fac ((W j).w + v) ≠ 0)
    (hi : ∀ z, Integrable (fun a => phase z (x a)) μ)
    (theta : ‖phi μ x θ‖ ≤ b)
    (windows : ∀ j, (W j).Valid (fun z => fac z * phi μ x z * phi μ x (-z)))
    (separate : Separator W L s θ b) : False := by
  classical
  choose u hu close product using fun j => (windows j).2
  have rad : ∀ j, ‖travel (u j)‖ ≤ (W j).r := by
    intro j
    have H := (windows j).1
    exact (travel_bound H.2.1 (hu j) H.2.2.1).le
  have pick := fun j => orientation (hR j _ (rad j)) L s hi (product j)
  choose flag hf zero using pick
  obtain ⟨C,c,U,d,limits,hc⟩ := separate flag
  let f (j : J) (a : X) := mode (W j) s L (flag j) (x a)
  let h (j : J) (a : X) := arg s L (flag j) (x a)
  have near : ∀ j a, ‖h j a‖ ≤ 179/200 := by
    intro j a
    have a1 := (support a).1
    have a2 := (support a).2
    dsimp only [h,arg]
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    split <;> rw [abs_le] <;> constructor <;> linarith [shift.1,shift.2]
  apply obstruction (μ:=μ) (g:=fun a => phase θ (x a)) (C:=C) (k:=fun j => c j+U j)
    (W:=fun j a => f j a * Complex.exp (h j a * travel (u j)))
    (P:=fun j a => payoff (W j) s L (flag j) (x a) (c j) (U j) (d j))
    (hi θ) theta hf zero _ (fun a => hc _ (support a))
  intro j a
  obtain ⟨_,q,_,hm,hr,rule,budget⟩ := (windows j).1
  exact score_le (c j) (limits j) hm
    (modeError (f:=f j a) (hu j) (near j a) q (close j) hr rule budget)

end
end ER01
#print axioms ER01.orientation
#print axioms ER01.fourierObstruction
