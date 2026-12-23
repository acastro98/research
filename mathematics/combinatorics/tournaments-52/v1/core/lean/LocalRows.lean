import PruneHits
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def liveLoad (i j : V) (d : Int) (P : V → Prop) :=
  wt (live i j d) (fun w => I (P w) * (6 - len i j w))

theorem wt_split (i j : V) (d : Int) (f : V → Int) :
    wt (live i j d) f + wt (gone i j d) f = wt (side i j) f := by
  have E : gone i j d = (fun w => side i j w ∧ ¬d ≤ len i j w) := by
    funext w; apply propext; unfold gone; grind
  rw [E]
  exact splitWt _ _ _

theorem loads (s : S4 V) (h : Tight i j) (d : Int) (P : V → Prop) :
    wt P (δ i j) = liveLoad i j d P + 6 * erased i j d P -
      wt (gone i j d) (fun w => I (P w) * len i j w) := by
  have H := side_delta s h (fun k => I (P k))
  simp only [Int.mul_comm _ (I (P _))] at H
  change wt P (δ i j) = _ at H
  rw [← wt_split i j d] at H
  have E : wt (gone i j d) (fun w => I (P w) * (6 - len i j w)) =
       erased i j d P * 6 - wt (gone i j d) (fun w => I (P w) * len i j w) := by
    simp only [Int.mul_sub,wt_sub,wt_rmul,wt_I]; rfl
  rw [E] at H
  unfold liveLoad; omega

theorem erase_sum (i j : V) (d : Int) (u : V) :
    wt (R i j) (fun v => erased i j d (R u v)) =
    wt (gone i j d) (fun w => I (D u w) * len i j w) := by
  unfold erased
  simp only [← wt_I]
  rw [wt_swap]
  apply wt_congr
  intro w _
  simp only [R,Iand,D,wt_mul,wt_I]; rfl

theorem row_red (s : S4 V) (h : Tight i j) (a : R i j u) (d : Int) :
    wt (R i j) (xr i j d u) = 5 * er i j d u - liveLoad i j d (D u) := by
  have q := row_local s h a
  unfold L X at q
  rw [loads s h d] at q
  unfold xr
  rw [wt_add, wt_sub, erase_sum, wt_rmul, wt_point,Ipos a,Int.one_mul]
  unfold er
  omega

theorem nn_load (s : S4 V) (h : Tight i j) (d : Int) (P : V → Prop) :
    0 ≤ liveLoad i j d P := by
  apply wt_nn
  intro k hk
  exact Int.mul_nonneg (Inonneg _) (Int.sub_nonneg.mpr (side_d s h hk.1).2.1)

theorem load_le (s : S4 V) (h : Tight i j) (a : R i j u)
    (ad : admissible i j d) : liveLoad i j d (D u) ≤ 5 * er i j d u := by
  have px : 0 ≤ wt (R i j) (xr i j d u) := wt_nn (fun _ b => xr_nn s h ad a b)
  rw [row_red s h a] at px; omega

theorem er_nn (s : S4 V) (h : Tight i j) (a : R i j u) (ad : admissible i j d) :
    0 ≤ er i j d u := by
  have := load_le s h a ad
  have := nn_load s h d (D u)
  omega

theorem er_small (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    (a : live i j d w) (b : raw i j w u) (sm : len i j w < 6) : 0 < er i j d u := by
  have f : I (D u w) * (6 - len i j w) ≤ liveLoad i j d (D u) :=
    leWt (P := live i j d) (f := fun k => I (D u k) * (6 - len i j k))
      (fun k hk => Int.mul_nonneg (Inonneg _) (Int.sub_nonneg.mpr (side_d s h hk.1).2.1)) a
  rw [Ipos (show D u w from b.2),Int.one_mul] at f
  have := load_le s h b.1 ad
  omega

theorem xr_supp (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    (a : R i j u) (b : R i j v) (q : 0 < xr i j d u v) : 0 < er i j d u := by
  have fx := leWt (f := xr i j d u) (fun _ t => xr_nn s h ad a t) b
  rw [row_red s h a] at fx
  have := nn_load s h d (D u); omega

end Local
end EP
#print axioms EP.Local.row_red
#print axioms EP.Local.er_nn
#print axioms EP.Local.er_small
#print axioms EP.Local.xr_supp
