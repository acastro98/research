import PairBudget
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def jSum (i j : V) (d : Int) := wt (R i j) (er i j d)
def xSum2 (i j : V) (d : Int) := wt (R i j) (fun u => wt (R i j) (xr i j d u))
def sSum6 (i j : V) := wt (R i j) (fun u => wt (R i j) (S i j u))

theorem flow (i j : V) (W : V → Prop) (f : V → Int) :
    wt (R i j) (fun u => wt W (fun w => I (D u w) * f w)) =
        wt W (fun w => len i j w * f w) := by
  rw [wt_swap]
  apply wt_congr
  intro w _
  rw [wt_rmul,wt_I]
  rfl

theorem plain_flow (i j : V) (W : V → Prop) :
    wt (R i j) (fun u => num (fun w => W w ∧ D u w)) = wt W (len i j) := by
  have E := flow i j W (fun _ => 1)
  simp only [Int.mul_one,wt_I] at E
  exact E

theorem j_sum (s : S4 V) (h : Tight i j) (d : Int) :
    jSum i j d = wt (live i j d) (len i j) - 220 := by
  have eq := plain_flow i j (live i j d)
  change wt (R i j) (fun u => kept i j d (D u)) = _ at eq
  rw [wt_congr (P := R i j) (fun _ a => de_one s h a d),wt_add,wt_const,h.2] at eq
  unfold jSum; omega

theorem x_sum (s : S4 V) (h : Tight i j) (d : Int) :
    xSum2 i j d = 5 * jSum i j d -
      wt (live i j d) (fun w => len i j w * (6 - len i j w)) := by
  unfold xSum2 jSum
  rw [wt_congr (P := R i j) (fun _ a => row_red s h a d),wt_sub,wt_mul]
  unfold liveLoad
  exact congrArg (_ - ·) (flow i j _ _)

theorem exc_total (i j : V) (d : Int) :
    wt (R i j) (fun u => exc i j d (D u)) = num (exception i j d) * 3 := by
  unfold exc
  rw [plain_flow]
  rw [wt_congr (P := exception i j d) (f := len i j) (g := fun _ => 3)
    (fun _ a => a.2),wt_const]

theorem cost_total (i j : V) (d : Int) :
    wt (R i j) (pointCost i j d) =
      wt (live i j d) (fun w => len i j w * ((6-len i j w)*(3+len i j w))) := by
  unfold pointCost
  simp only [Int.mul_assoc]
  exact flow i j _ _

theorem s_sum (s : S4 V) (h : Tight i j) (ad : admissible i j d) :
    sSum6 i j = 110 + 20 * jSum i j d -
      wt (live i j d) (fun w => len i j w * ((6-len i j w)*(3+len i j w))) + 6*(d-3) := by
  unfold sSum6 jSum
  rw [wt_congr (P := R i j) (fun _ a => T_red s h ad a),wt_add,wt_sub,wt_add,wt_const,h.2,
    wt_mul,wt_mul,exc_total,except_count ad,cost_total]
  omega

def number (i j : V) (d a : Int) := kept i j d (fun w => len i j w = a)
theorem classify (s : S4 V) (h : Tight i j) (ad : admissible i j d) (f : Int → Int) :
    wt (live i j d) (fun w => f (len i j w)) =
     number i j d 3 * f 3 + number i j d 4 * f 4 + number i j d 5 * f 5 +
        number i j d 6 * f 6 := by
  unfold number kept
  simp only [← wt_I, ← wt_rmul, ← wt_add]
  apply wt_congr
  intro w a
  have bounds := side_d s h a.1
  have := a.2
  have lo : 3 ≤ d := by unfold admissible at ad; omega
  have cases : len i j w = 3 ∨ len i j w = 4 ∨ len i j w = 5 ∨ len i j w = 6 := by omega
  rcases cases with l|l|l|l <;> simp [l,I]

theorem n_sum (s : S4 V) (h : Tight i j) (ad : admissible i j d) :
    num (live i j d) = number i j d 3 + number i j d 4 + number i j d 5 + number i j d 6 := by
  have eq := classify s h ad (fun _ => 1)
  simp only [wt_const,Int.mul_one] at eq; exact eq

theorem masses (s : S4 V) (h : Tight i j) (ad : admissible i j d) :
    let a := number i j d 3
    let b := number i j d 4
    let c := number i j d 5
    let f := number i j d 6
    jSum i j d = 3*a+4*b+5*c+6*f-220 ∧
    xSum2 i j d = 2*(3*a+6*b+10*c+15*f-550) ∧
    sSum6 i j = 6*(a+4*b+10*c+20*f+(d-3)-715) := by
  have J1 := j_sum s h d
  rw [classify s h ad (fun t => t)] at J1
  have X1 := x_sum s h d
  rw [classify s h ad (fun t => t*(6-t))] at X1
  have S1 := s_sum s h ad
  rw [classify s h ad (fun t => t*((6-t)*(3+t)))] at S1
  dsimp only
  omega

end Local
end EP
#print axioms EP.Local.n_sum
#print axioms EP.Local.masses
