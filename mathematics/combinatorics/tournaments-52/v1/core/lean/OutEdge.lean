import Absent
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}


theorem outgoing_A (m : Small p) (a : Arc p i) : 2 ≤ A p i ∧ A p i ≤ 4 := by
  obtain ⟨j,b,ne⟩ := pick_out (P := Arc p) (Q := fun j => j = i)
    (by rw [num_point]; have := F_bound m; have := many_outgoing m; omega)
  have discr := overlap_out a b
  have E : inn (R p i) j = inn (R p j) i := by
    apply num_congr
    intro k; unfold R; grind
  have A1 : wt (R p j) (δ p i) ≤ A p i :=
    wt_mono (P := R p j) (Q := D p) (fun _ z => z.1) (fun k _ => delta_nn m.s a.2 k)
  have A2 : wt (R p i) (δ p j) ≤ A p j :=
    wt_mono (P := R p i) (Q := D p) (fun _ z => z.1) (fun k _ => delta_nn m.s b.2 k)
  have L := wt_extra (P := D p) (k := i) (delta_nn m.s b.2) (rev a.1)
  change A p j + δ p j i ≤ _ at L
  rw [delta_total b.2,δ,Ineg (Ne.symm (diff a.1)),Ineg (Ne.symm ne)] at L
  have := (m.h p j b.2).1
  have := ab4 m.s m.h a.2
  have nn : 0 ≤ B p i := L_nn m.s a.2 i
  omega

theorem outgoing_K (m : Small p) (a : Arc p i) :
    8 ≤ wt (R p i) (k p) ∧ wt (R p i) (k p) ≤ 10 := by
  have eq : X p (R p i) = wt (R p i) (k p) - 11 := by
    have d (v : V) (w : R p i v) : x p v = k p v - 1 := by
      rw [xoff (Ne.symm (diff w.1)),k,inn_pair]; omega
    unfold X
    rw [wt_congr (f := x p) d,wt_sub,wt_const,a.2.2,Int.mul_one]
  rw [tail_X a, m.e] at eq
  have := outgoing_A m a
  omega

theorem k_indicator (m : Small p) (a : absent p u) (dv : D p v) (ne : v ≠ u) :
    k p v = I (u ▷ v) := by
  by_cases q : 0 < k p v
  · have b : posK p v := ⟨dv,q⟩
    rw [Ipos (absent_beats m a b (Ne.symm ne))]
    exact (absent_misses m a).2 v b ne
  · have := k_nn m.s p v
    have b : front p v := ⟨dv,by omega⟩
    rw [Ineg (rev (a.2 v b))]
    omega

theorem absent_row (m : Small p) (a : absent p u) (i : V) :
    wt (R p i) (k p) = won (R p i) u + I (R p i u) * k p u := by
  have eq (v : V) (hv : R p i v) :
      k p v = I (u ▷ v) + I (v = u) * k p u := by
    by_cases ne : v = u
    · subst v; rw [Ineg (loop u),Ipos rfl,Int.one_mul,Int.zero_add]
    · rw [Ineg ne, Int.zero_mul,Int.add_zero]
      exact k_indicator m a hv.1 ne
  rw [wt_congr (P := R p i) (f := k p) eq,wt_add,wt_rmul,wt_point,wt_I]
  rfl

theorem in_every_out (m : Small p) (a : absent p u) (b : Arc p i) : R p i u := by
  have bd := (outgoing_K m b).1
  rw [absent_row m a i] at bd
  have := won_identity (R p i) u
  rw [b.2.2,inn_triple] at this
  have low := triple_min m.s p i u
  apply byContradiction
  intro no
  rw [Ineg no,Int.zero_mul] at bd
  rw [Ineg no] at this
  omega

theorem front_bounds (m : Small p) (a : absent p u) :
    8 ≤ num (posK p) ∧ num (posK p) ≤ 10 ∧ 14 ≤ num (front p) ∧ num (front p) ≤ 16 := by
  obtain ⟨i,b⟩ := pick (P := Arc p) (by have := F_bound m; have := many_outgoing m; omega)
  have r := in_every_out m a b
  have kx := (absent_misses m a).1
  have eq := absent_row m a i
  rw [Ipos r,Int.one_mul] at eq
  have z := won_identity (R p i) u
  rw [Ipos r,b.2.2,tight_reg m.s b.2 r] at z
  have := outgoing_K m b
  have := m.partition
  omega

theorem outgoing_e (m : Small p) (a : absent p u) : 0 ≤ e u := by
  obtain ⟨i,b⟩ := pick (P := Arc p) (by have := F_bound m; have := many_outgoing m; omega)
  exact covered_degree m.s b.2 (in_every_out m a b)

theorem weight_bound (m : Small p) (a : absent p u) :
    F p + e u ≤ 26 - num (posK p) := by
  have sub (v : V) :
      I (posK p v) + I (Arc p v) + I (v = p) ≤ I (Out u v) + I (v = u) := by
    by_cases q : posK p v
    · rw [Ipos q,Ineg (show ¬ Arc p v from fun h => rev q.1 h.1), Ineg (diff q.1)]
      by_cases ne : v = u
      · rw [Ipos ne]; have := Inonneg (Out u v); omega
      · rw [Ipos (show Out u v from absent_beats m a q (Ne.symm ne)), Ineg ne]; omega
    rw [Ineg q]
    by_cases b : Arc p v
    · rw [Ipos b, Ineg (Ne.symm (diff b.1)), Ipos (show Out u v from (in_every_out m a b).2)]
      have := Inonneg (v = u); omega
    rw [Ineg b]
    by_cases n : v = p
    · subst v
      rw [Ipos rfl,Ipos (show Out u p from a.1.1)]
      have := Inonneg (p = u); omega
    rw [Ineg n]
    have := Inonneg (Out u v)
    have := Inonneg (v = u)
    omega
  have sum := monoSum sub
  rw [addSum,addSum,addSum] at sum
  change num (posK p) + num (Arc p) + num (fun v => v = p) ≤
    num (Out u) + num (fun v => v = u) at sum
  rw [num_point,num_point,out_degree] at sum
  have := many_outgoing m
  omega

end EP
#print axioms EP.front_bounds
#print axioms EP.weight_bound
