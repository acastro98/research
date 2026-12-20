import Residual

/-! Spectral tests are represented by a constant and a continuous
function of one lag. All pairs use the very same linear functional. -/
namespace ER01.Cert
open MeasureTheory
noncomputable section

abbrev Row := ℂ × Curve
def plain (a : ℂ) : Row := (a,0)
def eval (L : Curve →ₗ[ℂ] ℂ) : Row →ₗ[ℂ] ℂ where
  toFun p := p.1 + L p.2
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' c u := by simp [mul_add]

@[simp] lemma eval_plain (L : Curve →ₗ[ℂ] ℂ) (a : ℂ) :
    eval L (plain a) = a := by
  change a + L 0 = a
  simp

def waveC (j : ℕ) (z : ℂ) : Curve := ⟨wave j z,wave_cont j z⟩
def sym (j : ℕ) (z : ℂ) : Curve :=
  (1/2:ℂ) • (waveC j z + ((-1:ℂ)^j) • waveC j (-z))
def debit (j : ℕ) (z : ℂ) : Curve := (if j=0 then (1:Curve) else 0) - sym j z
def base (j : ℕ) (z : ℂ) : ℂ :=
  (if j=0 then (target:ℂ)-2 else 0) + lengthLaw (sym j z)
def signal (j : ℕ) (z : ℂ) : Row := (base j z,-debit j z)
def delta : ℝ := (base 0 angle).re

variable {T : Type} [MeasurableSpace T] {m : Measure T} {t ρ : T → ℝ}

theorem even_moment (h : Admissible m t ρ)
    (even : ∀ z, fromLag m t ρ (-z) = fromLag m t ρ z) (j : ℕ) (z : ℂ) :
    (-1:ℂ)^j * moment m t ρ j (-z) = moment m t ρ j z := by
  induction j generalizing z with
  | zero => simpa [zero_moment] using even z
  | succ j ih =>
    have H := ((moment_deriv h j (-z)).comp z (hasDerivAt_id' z).neg).const_mul ((-1:ℂ)^j)
    have E : (fun y => (-1:ℂ)^j * ((moment m t ρ j) ∘ fun a => -a) y) = moment m t ρ j :=
      funext ih
    rw [E] at H
    rw [← H.unique (moment_deriv h j z),pow_succ]
    ring

lemma sym_law (h : Admissible m t ρ)
    (even : ∀ z, fromLag m t ρ (-z) = fromLag m t ρ z) (j : ℕ) (z : ℂ) :
    law h (sym j z) = moment m t ρ j z := by
  have E : ∀ a : ℂ, law h (waveC j a) = moment m t ρ j a := fun _ => rfl
  simp only [sym,_root_.map_smul,map_add,E,smul_eq_mul,even_moment h even]
  ring

theorem signal_eval (h : Admissible m t ρ) (mass : fromLag m t ρ 0 = target)
    (even : ∀ z, fromLag m t ρ (-z) = fromLag m t ρ z) (j : ℕ) (z : ℂ) :
    eval (excess h) (signal j z) = moment m t ρ j z := by
  change base j z + excess h (-debit j z) = _
  rw [map_neg,debit,map_sub]
  have C : excess h (if j=0 then (1:Curve) else 0) =
      if j=0 then (target:ℂ)-2 else 0 := by
    split
    · exact excess_one h mass
    · exact map_zero _
  rw [C,base,excess,LinearMap.sub_apply,sym_law h even]
  ring

end
end ER01.Cert
#print axioms ER01.Cert.even_moment
#print axioms ER01.Cert.signal_eval
