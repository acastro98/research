import LocalRows
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def exc (i j : V) (d : Int) (P : V → Prop) :=
  num (fun w => exception i j d w ∧ P w)

theorem at_least_two (a : R i j u) (b : R i j v) (ne : u ≠ v) (t : R u v w) :
    2 ≤ len i j w := by
  apply byContradiction
  intro small
  have eq := num_le_one (P := raw i j w) (show len i j w ≤ 1 by omega)
    (i := u) (j := v) ⟨a,t.1⟩ ⟨b,t.2⟩
  exact ne eq

theorem er_length (ad : admissible i j d) (a : R i j u) (b : R i j v) (ne : u ≠ v) :
    wt (gone i j d) (fun w => I (R u v w) * len i j w) =
        2 * erased i j d (R u v) + exc i j d (R u v) := by
  have mx : d ≤ 4 := by unfold admissible at ad; omega
  unfold wt erased exc num
  rw [← mulSum,← addSum]
  apply congrSum
  intro k
  dsimp only
  by_cases q : gone i j d k ∧ R u v k
  · have := at_least_two a b ne q.2
    have := q.1.2
    rw [Ipos q,Ipos q.1,Ipos q.2,Int.one_mul,Int.one_mul]
    by_cases three : len i j k = 3
    · rw [Ipos (show exception i j d k ∧ R u v k from ⟨⟨q.1,three⟩,q.2⟩)]
      omega
    · rw [Ineg (show ¬(exception i j d k ∧ R u v k) from fun t => three t.1.2)]
      omega
  · unfold exception I; grind

theorem exc_bounds (ad : admissible i j d) (P : V → Prop) :
    0 ≤ exc i j d P ∧ exc i j d P ≤ d-3 := by
  refine ⟨num_nn _,?_⟩
  rw [← except_count ad]
  apply num_le
  exact fun _ a => a.1

theorem S_red (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    (a : R i j u) (b : R i j v) (ne : u ≠ v) :
    S i j u v = 3 - inside i j u v + 4 * xr i j d u v -
      liveLoad i j d (R u v) + exc i j d (R u v) := by
  rw [S_eq h a b ne,xr,Ineg (Ne.symm ne),Int.zero_mul,shared,loads s h d,er_length ad a b ne]
  omega

theorem S_unif (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    (a : R i j u) (b : R i j v) :
    S i j u v = 3 - inside i j u v + 4 * xr i j d u v -
      liveLoad i j d (R u v) + exc i j d (R u v) +
      (2 + liveLoad i j d (D u) - exc i j d (D u))*I (v = u) := by
  by_cases ne : u = v
  · subst v
    have eq : R u u = D u := by funext; exact propext and_self_iff
    have E : S i j u u = 0 := by
      unfold S
      rw [show σ u u = (fun _ => 0) by funext; simp [σ], wt_const,Int.mul_zero]
    rw [inside_self s h a,xr_diag,eq,E,Ipos rfl,Int.mul_one]
    omega
  · rw [S_red s h ad a b ne,Ineg (Ne.symm ne),Int.mul_zero,Int.add_zero]

theorem live_sum (i j : V) (d : Int) (u : V) :
    wt (R i j) (fun v => liveLoad i j d (R u v)) =
    wt (live i j d) (fun w => I (D u w) * (6 - len i j w) * len i j w) := by
  unfold liveLoad
  rw [wt_swap]
  apply wt_congr
  intro w _
  simp only [R,Iand,D,wt_rmul,wt_mul,wt_I]
  change I (w ▷ u) * len i j w * _ = _
  grind

theorem exc_sum (i j : V) (d : Int) (u : V) :
    wt (R i j) (fun v => exc i j d (R u v)) = 3 * exc i j d (D u) := by
  unfold exc
  simp only [← wt_I]
  rw [wt_swap, ← wt_mul]
  apply wt_congr
  intro w a
  simp only [R,Iand,D,wt_mul,wt_I]
  change I (w ▷ u) * len i j w = _
  rw [a.2]
  grind

def pointCost (i j : V) (d : Int) (u : V) :=
    wt (live i j d) (fun w => I (D u w) * (6 - len i j w) * (3 + len i j w))

theorem pointCost_eq (i j : V) (d : Int) (u : V) :
    pointCost i j d u = 3*liveLoad i j d (D u) +
        wt (R i j) (fun v => liveLoad i j d (R u v)) := by
  rw [live_sum,liveLoad, ← wt_mul, ← wt_add]
  apply wt_congr
  intro w _
  grind

theorem T_red (s : S4 V) (h : Tight i j) (ad : admissible i j d) (a : R i j u) :
    wt (R i j) (S i j u) = 10 + 20*er i j d u -
        pointCost i j d u + 2 * exc i j d (D u) := by
  rw [wt_congr (fun _ b => S_unif s h ad a b)]
  rw [wt_add,wt_add,wt_sub,wt_add,wt_sub,wt_const,h.2,inside_total s h a,wt_mul,
    row_red s h a,exc_sum,wt_mul,wt_point,Ipos a,Int.mul_one,pointCost_eq]
  simp only [live_sum]
  omega

end Local
end EP
#print axioms EP.Local.S_red
#print axioms EP.Local.T_red
