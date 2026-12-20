import Slopes

/-! No unknown measure or mark set occurs in PointTest. Each additional
coefficient is a row of the same lag functional. -/
namespace ER01.Cert
open Complex (I)
noncomputable section

def pred (W : Window) : Row := -(W.b⁻¹ • signal 0 W.w)
def change (W : Window) : Row := plain 1 - W.b⁻¹ • signal 1 W.w
def curvature (W : Window) (v : ℂ) : Row :=
  W.b⁻¹ • (signal 2 (W.w+v) + I • signal 1 (W.w+v))

def Strip (x y σ : ℝ) (P : Row) (p : ℝ) : Prop :=
  Supported x y σ (plain p - P) ∧ Supported x y σ (plain p + P)

def DiskChecks (x y σ : ℝ) (W : Window) : Prop :=
  W.Settings ∧ Cap x y σ (pred W) W.a ∧ Cap x y σ (change W) W.g ∧
  Strip x y σ (pred W) W.p ∧ (∀ v, ‖v‖ ≤ W.r → Cap x y σ (curvature W v) W.J)

def center (L : Curve →ₗ[ℂ] ℂ) (W : Window) : Window :=
  { W with m := eval L (pred W) }

def shift : ℝ := 179/200

def testMode (W : Window) (flag : Bool) (c : ℂ) (U : Row) (d t : ℝ) : Row :=
  let f := mode W shift 1 flag t
  let h := arg shift 1 flag t
  let F := nominal f h W.z
  c • (plain F + (f*h) • pred W) + F • U - plain (fee f h c W.η W.rate W.a d)

def price (σ : ℝ) : ℝ := Real.sqrt (delta*σ/target) / allowance

def WordChecks {J : Type} [Fintype J] (x y σ : ℝ) (W : J → Window) : Prop :=
  ∃ j₀, ∀ flag : J → Bool, flag j₀ = true →
    ∃ (C : ℂ) (c : J → ℂ) (U : J → Row) (d : J → ℝ),
    (∀ j, 0 ≤ d j ∧ Cap x y σ (U j) (d j)) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, Strict x y σ
      (plain (C * phase angle t) + (∑ j, testMode (W j) (flag j) (c j) (U j) (d j) t)
        - plain (‖C‖ * price σ : ℝ))

def inBand (v : ℝ) : Prop := v ∈ Set.Icc (-1/500:ℝ) (501/500)

def Covered (ω : ℝ) : Prop :=
  cone (coord ω - plain (-1/500:ℝ)) ∧ cone (plain (501/500:ℝ) - coord ω)

/-- The remaining external data and pointwise inequalities. No global
strict margin in the unknown excess is assumed. The margin in Strict
may depend on the mark coordinate t, the condition values and word. -/
def PointTest : Prop :=
  0 < delta ∧ Covered 25 ∧ Covered 57 ∧
  ∀ x y σ : ℝ, inBand x → inBand y → σ ∈ Set.Icc (0:ℝ) 1 →
    ∃ (d : ℕ) (W : Fin d → Window), (∀ j, DiskChecks x y σ (W j)) ∧
      WordChecks x y σ W

variable {L : Curve →ₗ[ℂ] ℂ} {x y σ ω : ℝ}

theorem coord_range (h : Matches L x y σ) (hc : Covered ω) :
    inBand (eval L (coord ω)).re := by
  have P := cone_sound h.pos h.hd h.ht hc.1
  have Q := cone_sound h.pos h.hd h.ht hc.2
  rw [map_sub,eval_plain,Complex.sub_re,Complex.ofReal_re] at P Q
  exact ⟨sub_nonneg.mp P,sub_nonneg.mp Q⟩

theorem disk_sound (h : Matches L x y σ) {G D D₂ : ℂ → ℂ}
    (val : ∀ z, eval L (signal 0 z) = G z)
    (diff : ∀ z, eval L (signal 1 z) = D z)
    (sec : ∀ z, eval L (signal 2 z) = D₂ z)
    {W : Window} (ok : DiskChecks x y σ W) :
    (center L W).Bounds G D D₂ := by
  obtain ⟨settings,cap,der,strip,curve⟩ := ok
  have ha := settings.2.2.2.1
  have hg := settings.2.2.2.2.1
  have hJ := settings.2.2.2.2.2.1
  refine ⟨settings,?_,cap_sound h ha cap,?_,?_,?_⟩
  · change eval L (pred W) = -G W.w / W.b
    rw [pred,map_neg,map_smul,val,smul_eq_mul,div_eq_mul_inv]
    ring
  · have P := supported_sound h strip.1
    have Q := supported_sound h strip.2
    rw [map_sub,eval_plain,Complex.sub_re,Complex.ofReal_re] at P
    rw [map_add,eval_plain,Complex.add_re,Complex.ofReal_re] at Q
    change |(eval L (pred W)).re| ≤ W.p
    rw [abs_le]
    constructor <;> linarith
  · have H := cap_sound h hg der
    rw [change,map_sub,eval_plain,map_smul,diff,smul_eq_mul,mul_comm,←div_eq_mul_inv] at H
    exact H
  · intro v hv
    have H := cap_sound h hJ (curve v hv)
    rw [curvature,map_smul,map_add,map_smul,sec,diff,smul_eq_mul,smul_eq_mul,
      mul_comm W.b⁻¹,←div_eq_mul_inv] at H
    exact H

theorem mode_eval (L : Curve →ₗ[ℂ] ℂ) (W : Window) (b : Bool) (c : ℂ) (U : Row) (d t : ℝ) :
    (eval L (testMode W b c U d t)).re =
      payoff (center L W) shift 1 b t c (eval L U) d := by
  simp only [testMode,map_sub,map_smul,map_add,eval_plain,smul_eq_mul,
    payoff,score,center,mode,Complex.sub_re,Complex.ofReal_re]
  rw [mul_comm _ (eval L U)]

theorem words_sound (h : Matches L x y σ) {J : Type} [Fintype J] {W : J → Window}
    (ok : WordChecks x y σ W) :
    FirstBit (fun j => center L (W j)) shift angle (price σ) := by
  obtain ⟨i,hi⟩ := ok
  refine ⟨i,?_⟩
  intro flag bit
  obtain ⟨C,c,U,d,limits,pass⟩ := hi flag bit
  refine ⟨C,c,fun j => eval L (U j),d,fun j => cap_sound h (limits j).1 (limits j).2,?_⟩
  intro t ht
  have H := strict_sound h (pass t ht)
  rw [map_sub,map_add,eval_plain,map_sum,eval_plain,Complex.sub_re,Complex.ofReal_re,
      Complex.add_re,Complex.re_sum] at H
  simp only [mode_eval] at H
  exact sub_pos.mp H

end
end ER01.Cert
#print axioms ER01.Cert.coord_range
#print axioms ER01.Cert.disk_sound
#print axioms ER01.Cert.words_sound
