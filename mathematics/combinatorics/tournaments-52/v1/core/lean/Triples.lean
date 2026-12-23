import Defect
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j y z : V}

def σ (a b c : V) := if a = b ∨ c = a ∨ c = b then (0 : Int) else num (T a b c) - 5
def S (i j y z : V) := wt (R i j) (σ y z)

theorem sig_nn (s : S4 V) (a b c : V) : 0 ≤ σ a b c := by
  have := triple_min s a b c
  unfold σ
  split <;> omega
theorem sig_flip (a b c : V) : σ a b c = σ a c b := by
  have h : T a b c = T a c b := by
    funext; apply propext; unfold T R; grind
  unfold σ
  rw [h]
  grind
theorem S_nn (s : S4 V) (i j y z : V) : 0 ≤ S i j y z :=
  wt_nn (fun k _ => sig_nn s y z k)
theorem sig_sum {i j y z : V} (s : S4 V) (hz : R i j z) :
    2 * S i j y z ≤ wt (R i j) (S i j y) := by
  have h (u : V) (_ : R i j u) :
      I (u = z) * S i j y z + σ y z u ≤ S i j y u := by
    by_cases ne : u = z
    · subst u; rw [Ipos rfl, Int.one_mul, show σ y z z = 0 by simp [σ]]; omega
    · rw [Ineg ne,Int.zero_mul,Int.zero_add,sig_flip]
      exact leWt (f := σ y u) (fun k _ => sig_nn s y u k) hz
  have upper := wt_le h
  rw [wt_add, wt_rmul, wt_point, Ipos hz, Int.one_mul] at upper
  change S i j y z + S i j y z ≤ _ at upper
  omega

theorem sig_eq (ne : y ≠ z) (u : V) :
    σ y z u = inn (R y z) u - 5 - (I (u = y) + I (u = z)) * (num (R y z) - 5) := by
  by_cases a : u = y
  · subst u
    have eq : inn (R y z) y = num (R y z) :=
      num_congr (fun _ => ⟨fun h => h.1,fun h => ⟨h,h.1⟩⟩)
    simp [eq,σ,I,ne]
  by_cases b : u = z
  · subst u
    have eq : inn (R y z) z = num (R y z) :=
      num_congr (fun _ => ⟨fun h => h.1,fun h => ⟨h,h.2⟩⟩)
    simp [eq,σ,I,Ne.symm ne]
  simp [σ, inn_triple, I,ne,a,b]

theorem S_eq (h : Tight i j) (hy : R i j y) (hz : R i j z) (ne : y ≠ z) :
    S i j y z = 3 - inside i j y z + 4*x y z - shared i j y z := by
  have hi : ¬ R y z i := fun hi => rev hy.1 hi.1
  have hj : ¬ R y z j := fun hj => rev hy.2 hj.1
  unfold S
  rw [show σ y z = _ from funext (sig_eq ne), wt_sub, wt_sub, wt_const,
    wt_rmul, wt_add, wt_point, wt_point, Ipos hy, Ipos hz,
    win_adj, row_won _ h, inter, Ineg hi, Ineg hj, h.2, xoff ne]
  unfold shared inside
  omega

theorem local_nonneg (s : S4 V) (h : Tight i j) (hy : R i j y) (hz : R i j z) :
    0 ≤ x y z := by
  by_cases ne : y = z
  · rw [ne,xdiag]; omega
  have hs := S_nn s i j y z
  rw [S_eq h hy hz ne] at hs
  have hg : 0 ≤ shared i j y z := wt_nn (fun k _ => delta_nn s h k)
  have hc : 0 ≤ inside i j y z := num_nn _
  omega

theorem local_zero (s : S4 V) (h : Tight i j) (hy : R i j y) (hz : R i j z)
    (lo : Low y) : x y z = 0 := by
  have a : ∀ u, R i j u → 0 ≤ x y u := fun u hu => local_nonneg s h hy hu
  have hx : x y z ≤ X y (R i j) := leWt a hz
  rw [row_local s h hy, show e y = 0 from lo] at hx
  have := L_nn s h y
  have := a z hz
  omega

theorem inside_self (s : S4 V) (h : Tight i j) (hy : R i j y) :
    inside i j y y = 5 := by
  rw [← tight_reg s h hy]
  exact num_congr (fun _ => ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h.2⟩⟩)

theorem inside_ordered (s : S4 V) (h : Tight i j) (hy : R i j y) (hz : R i j z)
    (w : y ▷ z) : inside i j y z ≤ 4 := by
  let Q := fun u => R i j u ∧ R y z u
  have n : ¬ Q y := fun v => selfL _ _ v.2
  have sub : num (fun u => Q u ∨ u = y) ≤ inn (R i j) z := by
    apply num_le
    intro u hu
    rcases hu with hu|hu
    · exact ⟨hu.1,hu.2.2⟩
    · subst u; exact ⟨hy,w⟩
  rw [one_more n,tight_reg s h hz] at sub
  change num Q ≤ 4
  omega

theorem inside_le (s : S4 V) (h : Tight i j) (hy : R i j y) (hz : R i j z)
    (ne : y ≠ z) : inside i j y z ≤ 4 := by
  rcases G.total ne with w|w
  · exact inside_ordered s h hy hz w
  · unfold inside; rw [flipR y z]; exact inside_ordered s h hz hy w

theorem inside_total (s : S4 V) (h : Tight i j) (hy : R i j y) :
    wt (R i j) (inside i j y) = 25 := by
  let P := fun u => R i j u ∧ u ▷ y
  have E : inside i j y = inn P := by
    funext z; apply num_congr; intro u; unfold P R; grind
  rw [E, win_adj]
  rw [wt_congr (f := won (R i j)) (P := P) (g := fun _ => 5) (by
    intro u hu
    have H := won_identity (R i j) u
    rw [Ipos hu.1, h.2, tight_reg s h hu.1] at H
    dsimp only; omega), wt_const, show num P = 5 from tight_reg s h hy]
  omega


theorem S_total_le (s : S4 V) (h : Tight i j) (hy : R i j y) :
    wt (R i j) (S i j y) ≤ 10 + 4 * X y (R i j) := by
  have point (u : V) (hu : R i j u) :
      S i j y u ≤ 3 - inside i j y u + 4*x y u + 2*I (u = y) := by
    by_cases ne : y = u
    · subst u
      rw [inside_self s h hy, xdiag, Ipos rfl]
      have E : S i j y y = 0 := by
        unfold S
        rw [show σ y y = (fun _ => 0) by funext; simp [σ], wt_const,Int.mul_zero]
      omega
    · rw [S_eq h hy hu ne, Ineg (Ne.symm ne)]
      have : 0 ≤ shared i j y u := wt_nn (fun k _ => delta_nn s h k)
      omega
  have H := wt_le point
  rw [wt_add, wt_add, wt_sub, wt_const, h.2, inside_total s h hy, wt_mul, wt_mul,
    wt_point,Ipos hy] at H
  unfold X
  omega

theorem local_pair_bound (s : S4 V) (h : Tight i j) (hy : R i j y) (hz : R i j z) :
    4*x y z ≤ 6 + 10*e y := by
  have row := row_local s h hy
  have nn := L_nn s h y
  have nnX : 0 ≤ X y (R i j) := wt_nn (fun _ hu => local_nonneg s h hy hu)
  by_cases ne : y = z
  · rw [← ne,xdiag]; omega
  have all := S_total_le s h hy
  have part := sig_sum (i := i) (j := j) (y := y) s hz
  have c := inside_le s h hy hz ne
  have bound : shared i j y z ≤ L i j y :=
    wt_mono (P := R y z) (Q := D y) (fun _ h => h.1) (fun k _ => delta_nn s h k)
  rw [S_eq h hy hz ne] at part
  omega

end EP
#print axioms EP.S_eq
#print axioms EP.local_zero
#print axioms EP.inside_total
#print axioms EP.local_pair_bound
