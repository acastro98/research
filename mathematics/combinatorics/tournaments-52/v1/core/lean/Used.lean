import Labels
import Budget
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j u v p : V}

theorem label_cap (h : Base V) (a : Label i j u) :
    10*e u ≤ 4*J i j + 14 := by
  have K (v : V) (hv : R i j v) :
      x u v ≤ 5 * e v - I (v = u) * (5 * e u) := by
    by_cases ne : v = u
    · subst v; rw [xdiag,Ipos rfl,Int.one_mul]; omega
    rw [Ineg ne,Int.zero_mul,Int.sub_zero,xflip]
    have z : x v u ≤ X v (R i j) :=
      leWt (f := x v) (fun _ hw => local_nonneg h.s a.1 hv hw) a.2.2
    rw [row_local h.s a.1 hv] at z
    have := L_nn h.s a.1 v
    omega
  have hi := wt_le (f := x u) K
  rw [wt_sub,wt_mul,wt_rmul,wt_point,Ipos a.2.2,Int.one_mul] at hi
  change X u (R i j) ≤ 5 * J i j - 5 * e u at hi
  rw [row_local h.s a.1 a.2.2] at hi
  have ub : L i j u ≤ 14 - J i j := Dbudget h.s a.1 (D u)
  omega

theorem used_upper (h : Base V) (a : Used u) : e u ≤ 7 := by
  obtain ⟨i,j,f⟩ := a
  have := label_cap h f
  have := H_range h f.1
  omega
theorem used_bound (h : Base V) (a : Used u) (b : Tight i j) : d u ≤ g i j := by
  have := free_size h (used_Q a)
  have := free_bound h (used_Q a)
  have := used_upper h a
  have := H_range h b
  have := active_bound h
  omega

theorem no_used_tight (h : Base V) (a : Used u) (v : V) : ¬Tight u v :=
  Alternate.loser_no_tight h (used_Q a) v

theorem active_pos (h : Base V) (a : Tight i j) : 0 < num (Active (V := V)) := by
  obtain ⟨u,l⟩ := has_label h a
  apply byContradiction
  intro no
  have small := free_bound h l.2.1
  have cnt : 5 ≤ lows (R i j) := by
    rw [← tight_reg h.s a l.2.2]
    apply num_le
    intro v hv
    have q : Quiet v := by
      apply byContradiction
      intro c
      have count : 1 ≤ d u := num_ge (P := free u) (p := v) ⟨hv.2,c⟩
      omega
    exact ⟨hv.1,q.1⟩
  have := free_size h l.2.1
  have nn : 0 ≤ d u := num_nn _
  have := H_range h a
  have := label_cap h l
  rw [local_lows h a] at cnt
  omega

theorem label_extra (h : Base V) (a : Label i j u) :
    12 ≤ num (fun p => Quiet p ∧ p ▷ j) + d u := by
  have nn : 0 ≤ x u j := nonnegX h.s (no_used_tight h ⟨i,j,a⟩ j)
  rw [xoff (diff a.2.2.2)] at nn
  have E := split_num (R u j) Quiet
  have y : num (fun p => R u j p ∧ Quiet p) ≤ num (fun p => Quiet p ∧ p ▷ j) :=
    num_le (fun _ z => ⟨z.2,z.1.2⟩)
  have z : num (fun p => R u j p ∧ ¬Quiet p) ≤ d u :=
    num_le (fun _ z => ⟨z.1.1,z.2⟩)
  omega

theorem clean_distinguish (h : Base V) (a : Label i j u) :
    ∃ p, Quiet p ∧ p ▷ j ∧ i ▷ p := by
  have many := label_extra h a
  have cap := used_bound h ⟨i,j,a⟩ a.1
  have low := local_lows h a.1
  obtain ⟨y,hy,ny⟩ := pick_out (P := fun p => Quiet p ∧ p ▷ j)
    (Q := fun p => R i j p ∧ Low p)
    (by change lows (R i j) < _; omega)
  have ne : i ≠ y := fun e => no_quiet_endpoint h a.1 (e.symm ▸ hy.1)
  have w := (G.total ne).resolve_right (fun v => ny ⟨⟨v,hy.2⟩,hy.1.1⟩)
  exact ⟨y,hy.1,hy.2,w⟩

end EP
#print axioms EP.no_used_tight
#print axioms EP.active_pos
#print axioms EP.clean_distinguish
