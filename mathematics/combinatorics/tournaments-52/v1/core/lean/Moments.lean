import Profiles
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def dots (Y : V → Prop) (w : V) := won Y w
def twos (Y : V → Prop) (F : V → V → Int) :=
  wt Y (fun u => wt Y (fun v => I (v ≠ u) * F u v))
def threes (Y : V → Prop) (F : V → V → V → Int) :=
  twos Y (fun u v => wt Y (fun z => I (z ≠ u ∧ z ≠ v) * F u v z))

theorem second (Y : V → Prop) (w : V) :
    twos Y (fun u v => I (R u v w)) = dots Y w * (dots Y w - 1) := by
  have E (u : V) (hu : Y u) :
      wt Y (fun v => I (v ≠ u) * I (R u v w)) = I (w ▷ u) * (dots Y w - 1) := by
    by_cases wu : w ▷ u
    · have eq (v : V) : I (v ≠ u)*I (R u v w) =
          I (w ▷ v) - I (v = u) := by
        by_cases f : v = u <;> simp [f,I,R,wu]
      rw [wt_congr (fun v _ => eq v),wt_sub,wt_point,Ipos hu,Ipos wu,Int.one_mul,wt_I]
      rfl
    · simp [R,I,wu,wt_const]
  unfold twos
  rw [wt_congr E,wt_rmul,wt_I]; rfl

theorem third (Y : V → Prop) (w : V) :
    threes Y (fun u v z => I (T u v z w)) =
        dots Y w * (dots Y w - 1) * (dots Y w - 2) := by
  have E (u v : V) (hu : Y u) (hv : Y v) :
      I (v ≠ u) * wt Y (fun z => I (z ≠ u ∧ z ≠ v) * I (T u v z w)) =
      I (v ≠ u) * I (R u v w) * (dots Y w - 2) := by
    by_cases ne : v = u
    · simp [ne,I]
    by_cases q : R u v w
    · have eq (z : V) : I (z ≠ u ∧ z ≠ v) * I (T u v z w) =
          I (w ▷ z) - I (z = u) - I (z = v) := by
        by_cases a : z = u
        · subst z; simp [T,I,q,q.1,Ne.symm ne]
        by_cases b : z = v
        · subst z; simp [T,I,q,q.2,ne]
        simp [I,T,q,a,b]
      rw [wt_congr (fun z _ => eq z),wt_sub,wt_sub,wt_point,wt_point,Ipos hu,Ipos hv,
          Ipos q,Int.mul_one,wt_I]
      change _ * (dots Y w - 1 - 1) = _
      rw [Int.sub_sub,show (1:Int)+1 = 2 by decide]
    · simp [T,I,q,wt_const]
  rw [← second Y w]
  unfold threes twos
  rw [← wt_rmul]
  apply wt_congr
  intro u hu
  rw [← wt_rmul]
  exact wt_congr fun v hv => E u v hu hv

theorem sum1 (W Y : V → Prop) :
    wt Y (fun u => num (fun w => W w ∧ D u w)) = wt W (dots Y) := by
  simp only [← wt_I]
  rw [wt_swap]; simp only [wt_I]; rfl

theorem sum2 (W Y : V → Prop) :
    twos Y (fun u v => num (fun w => W w ∧ R u v w)) =
    wt W (fun w => dots Y w * (dots Y w - 1)) := by
  simp only [← second Y,twos, ← wt_I, ← wt_mul]
  rw [wt_swap W Y]
  apply wt_congr
  intro u _
  rw [wt_swap W Y]

theorem sum3 (W Y : V → Prop) :
    threes Y (fun u v z => num (fun w => W w ∧ T u v z w)) =
    wt W (fun w => dots Y w * (dots Y w - 1) * (dots Y w - 2)) := by
  simp only [← third Y,threes,twos, ← wt_I, ← wt_mul]
  rw [wt_swap W Y]
  apply wt_congr
  intro u _
  rw [wt_swap W Y]
  apply wt_congr
  intro v _
  rw [wt_swap W Y]

end Local
end EP
#print axioms EP.Local.sum1
#print axioms EP.Local.sum2
#print axioms EP.Local.sum3
