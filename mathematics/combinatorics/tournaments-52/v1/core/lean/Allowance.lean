import Disjoint
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def bill (i j : V) (W P : V → Prop) :=
  wt W (fun w => I (P w)*(6-len i j w))
def doubleCost (i j : V) (W : V → Prop) (u : V) :=
  wt W (fun w => I (D u w)*(6 - len i j w)*(3+len i j w))
def restLoad (i j : V) (d : Int) (W : V → Prop) :=
  wt (live i j d) (fun w => 6-len i j w) - wt W (fun w => 6-len i j w)

variable {W : V → Prop}

theorem residual (s : S4 V) (h : Tight i j) (sub : ∀ w, W w → live i j d w)
    (P : V → Prop) :
    bill i j W P ≤ liveLoad i j d P ∧
    liveLoad i j d P ≤ bill i j W P + restLoad i j d W := by
  have lower := wt_mono (f := fun w => I (P w)*(6-len i j w)) sub
    (fun _ a => Int.mul_nonneg (Inonneg _) (Int.sub_nonneg.mpr (side_d s h a.1).2.1))
  have upper := wt_mono (f := fun w => (6-len i j w) - I (P w)*(6-len i j w)) sub
    (by intro w a; have := (side_d s h a.1).2.1
        dsimp only; unfold I; split <;> omega)
  rw [wt_sub W,wt_sub (live i j d)] at upper
  unfold bill liveLoad restLoad; omega

theorem leftover_cost (s : S4 V) (h : Tight i j) (sub : ∀ w, W w → live i j d w)
    (u v : V) :
    doubleCost i j W u - 2*bill i j W (R u v) ≤
    pointCost i j d u - 2*liveLoad i j d (R u v) := by
  unfold doubleCost bill pointCost liveLoad
  rw [← wt_mul, ← wt_mul, ← wt_sub, ← wt_sub]
  apply wt_mono sub
  intro w a
  have b := side_d s h a.1
  have t : 0 ≤ (6-len i j w)*(3+len i j w) :=
    Int.mul_nonneg (by omega) (by omega)
  have f : 2*(6-len i j w) ≤ (6-len i j w)*(3+len i j w) := by
    rw [Int.mul_comm 2]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  by_cases k : R u v w
  · rw [Ipos k,Ipos (show D u w from k.1),Int.one_mul]
    omega
  · rw [Ineg k,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.mul_assoc]
    exact Int.mul_nonneg (Inonneg _) t

theorem allowance (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    (sub : ∀ w, W w → live i j d w)
    (hu : R i j u) (hv : R i j v) (ne : u ≠ v) :
    8 * xr i j d u v ≤ 2*(2 + inside i j u v + 10 * er i j d u
      + bill i j W (R u v) + (d-3)) - doubleCost i j W u := by
  have B := sig_sum (y := u) s hv
  rw [S_red s h ad hu hv ne,T_red s h ad hu] at B
  have := exc_bounds ad (D u)
  have := exc_bounds ad (R u v)
  have := leftover_cost s h sub u v
  omega

theorem charge_extra (i j u w : V) (a : ¬W w) (win : w ▷ u) (P : V → Prop) :
    let E := fun k => W k ∨ k = w
    let l := 6-len i j w
    bill i j E P = bill i j W P + I (P w)*l ∧
    doubleCost i j E u = doubleCost i j W u + l*(9-l) := by
  have union (f : V → Int) : wt (fun k => W k ∨ k = w) f = wt W f + f w := by
    have H := unionWt W (fun k => k = w) f
    have Z : wt (fun k => W k ∧ k = w) f = 0 := by
      rw [wt_congr (P := fun k => W k ∧ k = w) (f := f) (g := fun _ => 0)
          (by intro k hk; exact False.elim (a (hk.2 ▸ hk.1))),wt_const,Int.mul_zero]
    rw [Z,Int.add_zero] at H
    exact H.trans (congrArg (_ + ·) (pointSum w f))
  dsimp only [bill,doubleCost]
  rw [union,union (fun k => I (D u k)*(6-len i j k)*(3+len i j k)),
    Ipos (show D u w from win),Int.one_mul]
  constructor
  · rfl
  · grind

end Local
end EP
#print axioms EP.Local.residual
#print axioms EP.Local.allowance
#print axioms EP.Local.charge_extra
