import Marks
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def surplus (i : V) := e i - I (High i)
def highs (P : V → Prop) := num (fun i => P i ∧ High i)
def lows (P : V → Prop) := num (fun i => P i ∧ Low i)
variable {i j p : V}

theorem lo_hi (h : Base V) (i : V) : Low i ∨ High i := by
  have := h.mn i; unfold Low High; omega
theorem lo_not {i : V} (lo : Low i) : ¬ High i := by unfold Low at lo; unfold High; omega
theorem neg_hi (h : Base V) (i : V) : (¬ High i) ↔ Low i :=
  ⟨fun n => (lo_hi h i).resolve_right n,lo_not⟩
theorem sur_nn (h : Base V) (i : V) : 0 ≤ surplus i := by
  unfold surplus
  rcases lo_hi h i with u|u
  · rw [Ineg (lo_not u), show e i = 0 from u]; omega
  · rw [Ipos u]; unfold High at u; omega
theorem sur_total : allsum (surplus (V := V)) = bonus V := by
  unfold surplus bonus num; rw [subSum, excess_sum]
theorem bonus_nn (h : Base V) : 0 ≤ bonus V := by
  rw [← sur_total]; exact sumNonneg (sur_nn h)
theorem bonus_one (h : Base V) (i : V) : e i ≤ bonus V + 1 := by
  have H := leSum (sur_nn h) i
  rw [sur_total, surplus] at H
  have := Imax (High i)
  omega
theorem bonus_two (h : Base V) {i j : V} (ne : i ≠ j) : e i + e j ≤ bonus V + 2 := by
  have b := wt_extra (P := fun k => k = i) (sur_nn h) (Ne.symm ne)
  have f : wt (fun k => k = i) surplus = surplus i := pointSum i surplus
  rw [f,sur_total,surplus,surplus] at b
  have := Imax (High i)
  have := Imax (High j)
  omega
theorem bonus_H (h : Base V) (i j : V) : J i j - g i j ≤ bonus V := by
  have b := wt_mono_all (P := R i j) (sur_nn h)
  rw [sur_total] at b
  unfold surplus at b
  rw [wt_sub,wt_I] at b
  exact b

theorem H_range (h : Base V) (a : Tight i j) :
    10 ≤ J i j ∧ J i j ≤ 14 ∧ 4 ≤ g i j ∧ 18 ≤ J i j + g i j ∧
    J i j ≤ bonus V + g i j := by
  have nn := sumNonneg (delta_nn h.s a)
  rw [delta_total a] at nn
  have := bonus_H h i j
  obtain ⟨j1,j2⟩ := h.h i j a
  omega

theorem high_low (h : Base V) (P : V → Prop) : highs P + lows P = num P := by
  have sp := split_num P High
  simp only [neg_hi h] at sp
  exact sp

theorem quiet_size (h : Base V) :
    num (Quiet (V := V)) = 26 + bonus V - num (Active (V := V)) := by
  have C := compl_num (High (V := V))
  simp only [neg_hi h] at C
  change num (Low (V := V)) = _ at C
  have sp := split_num (Low (V := V)) Active
  have id : (fun i : V => Low i ∧ Active i) = Active := by
    funext; exact propext ⟨fun h => h.2, fun h => ⟨h.1,h⟩⟩
  rw [id] at sp
  unfold Quiet bonus
  omega

theorem active_max (h : Base V) : num (Active (V := V)) ≤ 8 := by
  have := active_bound h
  have := bonus_nn h
  omega
theorem quiet_min (h : Base V) : 18 + bonus V ≤ num (Quiet (V := V)) := by
  rw [quiet_size h]
  have := active_max h
  omega

theorem quiet_cap (h : Base V) (q : Quiet p) : wt (D p) e ≤ 13 := by
  have n : 0 ≤ X p (Out p) := wt_nn (fun j w => quiet_nonneg h.s q w)
  rw [low_out q.1] at n
  omega

theorem quiet_point (h : Base V) (i j p k : V) :
    I (R i p k) * e k + I (R j p k) * I (High k) ≤
    I (D p k) * e k + I (R i p k ∧ R j p k) := by
    let P := R i p
    let Q := R j p
    change I (P k) * e k + I (Q k) * I (High k) ≤ I (D p k) * e k + I (P k ∧ Q k)
    have hn := h.mn k
    have hn' := sur_nn h k
    unfold surplus at hn'
    have m := Imax (High k)
    by_cases pi : P k
    · have pd : D p k := pi.2
      by_cases qj : Q k
      · simp only [Ipos pi,Ipos pd,Ipos qj,Ipos (And.intro pi qj), Int.one_mul]
        omega
      · rw [Ipos pi, Ipos pd, Ineg qj, Ineg (show ¬ (P k ∧ Q k) from fun r => qj r.2)]
        simp
    · rw [Ineg pi, Ineg (show ¬ (P k ∧ Q k) from fun r => pi r.1), Int.zero_mul]
      by_cases qj : Q k
      · rw [Ipos qj,Ipos (show D p k from qj.2),Int.one_mul,Int.one_mul]
        omega
      · rw [Ineg qj,Int.zero_mul]
        have := Int.mul_nonneg (Inonneg (D p k)) hn
        omega

theorem quiet_multi_weight (h : Base V)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) :
    J i p + g j p ≤ wt (D p) e + 5 := by
  have hc := head_meet h.s a b ne
  let P := R i p
  let Q := R j p
  have H : wt P e + wt Q (fun u => I (High u)) ≤
      wt (D p) e + num (fun u => P u ∧ Q u) := by
    unfold wt num
    rw [← addSum, ← addSum]
    apply monoSum
    intro k
    exact quiet_point h i j p k
  rw [wt_I, show num (fun u => P u ∧ Q u) = 5 from hc] at H
  exact H

end EP
#print axioms EP.quiet_min
#print axioms EP.quiet_multi_weight
