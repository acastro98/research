import Degree
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def won (P : V → Prop) (i : V) := num (fun j => P j ∧ i ▷ j)

theorem won_identity (P : V → Prop) (i : V) :
    won P i + inn P i + I (P i) = num P := by
  rw [← wt_point P i]
  unfold won inn
  rw [← wt_I, ← wt_I, ← wt_add, ← wt_add]
  calc
    _ = wt P (fun _ => 1) := by
      apply wt_congr
      intro j _
      rcases game i j with u|u|u
      · subst j; simp [I,loop]
      · simp [I,u,rev u,Ne.symm (diff u)]
      · simp [I,u,rev u,diff u]
    _ = _ := by rw [wt_const, Int.mul_one]

theorem win_adj (P Q : V → Prop) :
    wt P (inn Q) = wt Q (won P) := by
  unfold inn won
  simp only [← wt_I]
  rw [wt_swap]

theorem inn_pair (i j : V) : inn (D i) j = num (R i j) := rfl
theorem inn_triple (i j k : V) : inn (R i j) k = num (T i j k) := rfl

theorem rowX (P : V → Prop) (y : V) :
    X y P = wt P (inn (D y)) - num P * 12 - I (P y) * (13 + e y) := by
  unfold X x
  simp only [wt_sub, wt_const, wt_rmul, wt_point]
  rfl

theorem altX (P : V → Prop) (y : V) :
    X y P = wt (D y) (won P) - num P * 12 - I (P y) * (13 + e y) := by
  rw [rowX, win_adj]

theorem weight_in (y : V) : 2 * X y (D y) = (25 + e y) * e y := by
  rw [rowX, Ineg (irref y), Int.zero_mul]
  have h := internal (D y)
  rw [degree] at *
  grind

theorem low_in {y : V} (lo : Low y) : X y (D y) = 0 := by
  have h := weight_in y
  rw [show e y = 0 from lo, Int.mul_zero] at h
  omega

theorem count_x (i j : V) (ne : i ≠ j) (li : Low i) (lj : Low j) :
    X j (D i) + X i (D j) = - x i j := by
  have hs : wt (D i) (inn (D j)) + wt (D j) (inn (D i)) =
      num (D i) * num (D j) - num (R i j) := wins_sum (D i) (D j)
  rw [rowX, rowX, xoff ne]
  have hi : e i = 0 := li
  have hj : e j = 0 := lj
  rw [degree, degree, hi, hj] at hs
  rw [degree, degree, hi, hj]
  rcases G.total ne with w|w
  · rw [Ineg (show ¬ D i j from rev w), Ipos (show D j i from w)]; omega
  · rw [Ipos (show D i j from w), Ineg (show ¬ D j i from rev w)]; omega

theorem wt_trivial (f : V → Int) : wt (fun _ => True) f = allsum f := by
  simp only [wt,Ipos True.intro, Int.one_mul]

theorem all_x (y : V) :
    allsum (x y) = (25 + e y)*26 - wt (D y) e - 52*12 - (13 + e y) := by
  have h := altX (fun _ => True) y
  have eq (i : V) : won (fun _ => True) i = 26 - e i := by
    rw [← out_degree]
    exact num_congr (fun _ => ⟨fun h => h.2, fun q => ⟨.intro,q⟩⟩)
  unfold X at h
  rw [wt_trivial, full_num, Ipos True.intro, Int.one_mul] at h
  rw [h, show won (fun _ : V => True) = (fun i => 26 - e i) from funext eq,
    wt_sub, wt_const, degree]

theorem x_parts (y : V) : allsum (x y) = X y (D y) + X y (Out y) := by
  unfold X
  unfold wt
  rw [← addSum]
  apply congrSum
  intro i
  rcases game i y with a|a|a
  · subst i; simp [xdiag]
  · simp [D,Out,I,a,rev a]
  · simp [D,Out,I,a,rev a]

theorem low_out {y : V} (lo : Low y) :
    X y (Out y) = 13 - wt (D y) e := by
  have h := all_x y
  rw [show e y = 0 from lo, x_parts, low_in lo] at h
  omega

end EP
#print axioms EP.count_x
#print axioms EP.low_out
