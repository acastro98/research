import Rows
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def δ (i j k : V) := inn (R i j) k - 5 - 6 * (I (k = i) + I (k = j))
def A (i j : V) := wt (D i) (δ i j)
def B (i j : V) := wt (D j) (δ i j)
def L (i j y : V) := wt (D y) (δ i j)
def shared (i j y z : V) := wt (R y z) (δ i j)
def inside (i j y z : V) := num (fun k => R i j k ∧ R y z k)

variable {i j y z : V}

theorem innL (h : Tight i j) : inn (R i j) i = 11 := by
  rw [← h.2]
  exact num_congr (fun _ => ⟨fun h => h.1, fun h => ⟨h,h.1⟩⟩)

theorem innR (h : Tight i j) : inn (R i j) j = 11 := by
  rw [flipR]; exact innL h.symm

theorem delta_flip (i j : V) : δ i j = δ j i := by
  funext k
  unfold δ
  rw [flipR, Int.add_comm (I (k = i))]

theorem delta_nn (s : S4 V) (h : Tight i j) (k : V) : 0 ≤ δ i j k := by
  unfold δ
  by_cases a : k = i
  · subst k; rw [Ipos rfl, Ineg h.1, innL h]; omega
  by_cases b : k = j
  · subst k; rw [Ipos rfl, Ineg (Ne.symm h.1), innR h]; omega
  rw [Ineg a,Ineg b,inn_triple]
  have := triple_min s i j k
  omega

theorem delta_zero (s : S4 V) (h : Tight i j) (hy : R i j y) : δ i j y = 0 := by
  unfold δ
  rw [Ineg (diff hy.1), Ineg (diff hy.2), tight_reg s h hy]
  omega

theorem win_expand (h : Tight i j) (k : V) :
    won (R i j) k = 6 - I (R i j k) - 6 * (I (k = i) + I (k = j)) - δ i j k := by
  unfold δ
  have := won_identity (R i j) k
  rw [h.2] at this
  omega

theorem row_won (P : V → Prop) (h : Tight i j) :
    wt P (won (R i j)) = num P * 6 - num (fun k => P k ∧ R i j k)
        - 6 * (I (P i) + I (P j)) - wt P (δ i j) := by
  rw [show won (R i j) = _ from funext (win_expand h),
      wt_sub, wt_sub, wt_sub, wt_const, wt_I, wt_mul, wt_add, wt_point, wt_point]

theorem delta_total (h : Tight i j) : allsum (δ i j) = 14 - J i j := by
  let U := fun _ : V => True
  have hn : wt U (inn (R i j)) = 11*26 - J i j := by
    rw [win_adj]
    have w : won U = (fun k => 26 - e k) := by
      funext k
      rw [← out_degree]
      exact num_congr (fun _ => ⟨fun h => h.2, fun q => ⟨.intro,q⟩⟩)
    rw [w, wt_sub, wt_const, h.2]
    rfl
  change wt (fun _ => True) _ = _ at hn
  rw [wt_trivial] at hn
  unfold δ
  simp only [subSum, constSum, mulSum, addSum]
  rw [hn, show allsum (fun k => I (k = i)) = 1 from num_point i,
    show allsum (fun k => I (k = j)) = 1 from num_point j]
  omega

theorem localX (h : Tight i j) (p : V) :
    X p (R i j) = 6 * (25 + e p) - inn (R i j) p
       - 6 * (I (i ▷ p) + I (j ▷ p)) - L i j p - 132 - I (R i j p) * (13 + e p) := by
  rw [altX, row_won _ h, inter, degree, h.2, Int.mul_comm (25 + e p)]
  unfold L inn D
  omega

theorem row_local (s : S4 V) (h : Tight i j) (hy : R i j y) :
    X y (R i j) = 5 * e y - L i j y := by
  rw [localX h, tight_reg s h hy, Ineg (rev hy.1), Ineg (rev hy.2),
    Ipos hy, Int.one_mul]
  omega

theorem tail_X (w : Arc i j) : X i (R i j) = 7 + 6 * e i - A i j := by
  rw [localX w.2, innL w.2, Ineg (loop i), Ineg (rev w.1), Ineg (selfL i j),
    Int.zero_mul]
  unfold L A
  omega

theorem head_X (w : Arc i j) : X j (R i j) = 1 + 6 * e j - B i j := by
  rw [localX w.2, innR w.2, Ipos w.1, Ineg (loop j), Ineg (selfR i j),
    Int.zero_mul]
  unfold L B
  omega

theorem L_nn (s : S4 V) (h : Tight i j) (p : V) : 0 ≤ L i j p :=
  wt_nn (fun k _ => delta_nn s h k)

theorem Dbudget (s : S4 V) (h : Tight i j) (P : V → Prop) :
    wt P (δ i j) ≤ 14 - J i j := by
  rw [← delta_total h]
  exact wt_mono_all (delta_nn s h)

theorem defect_pair (s : S4 V) (h : Tight i j) :
    A i j + B i j = wt (fun k => D i k ∨ D j k) (δ i j) := by
  unfold A B
  rw [← unionWt]
  have Hz : wt (fun k => D i k ∧ D j k) (δ i j) = 0 := by
    rw [wt_congr (P := fun k => D i k ∧ D j k) (f := δ i j) (g := fun _ => 0) (fun _ hk => delta_zero s h hk), wt_const, Int.mul_zero]
  rw [Hz, Int.add_zero]

theorem defect_le (s : S4 V) (h : Tight i j) :
    A i j + B i j ≤ 14 - J i j := by
  rw [defect_pair s h]
  exact Dbudget s h _

theorem wt_extra {P : V → Prop} {f : V → Int} (hn : ∀ i, 0 ≤ f i) {k : V}
    (hk : ¬ P k) : wt P f + f k ≤ allsum f := by
  rw [← pointSum k f] -- the value only
  unfold wt
  rw [← addSum]
  apply monoSum
  intro u
  by_cases h : u = k
  · subst u; simp [I,hk]
  · rw [Ineg h, Int.zero_mul, Int.add_zero]
    by_cases v : P u
    · simp [Ipos v]
    · simp [Ineg v, hn u]

theorem distinguish_X (s : S4 V) (h : Tight i j) (lo : Low y)
    (a : y ▷ i) (b : j ▷ y) : J i j - 7 ≤ X y (R i j) := by
  have H := wt_extra (P := D y) (delta_nn s h) (irref y)
  rw [delta_total h, δ, Ineg (diff a), Ineg (Ne.symm (diff b))] at H
  rw [localX h, show e y = 0 from lo, Ineg (rev a),Ipos b,
    Ineg (show ¬ R i j y from fun hy => rev b hy.2),Int.zero_mul]
  unfold L
  omega

theorem victim_X (s : S4 V) (h : Tight i j) (lo : Low y)
    (a : i ▷ y) (b : j ▷ y) : X y (R i j) ≤ 1 := by
  rw [localX h, show e y = 0 from lo, Ipos a, Ipos b,
    Ineg (show ¬ R i j y from fun hy => rev b hy.2),Int.zero_mul,inn_triple]
  have := triple_min s i j y
  have := L_nn s h y
  omega

end EP
#print axioms EP.row_local
#print axioms EP.defect_le
#print axioms EP.distinguish_X
#print axioms EP.victim_X
