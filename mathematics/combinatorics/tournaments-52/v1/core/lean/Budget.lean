import Losers
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Alternate
variable {V : Type} [G : Game V] {u v : V}

-- This inequality by itself needs no S4 or H assumption.
theorem low_victims (m : ∀ i : V, 0 ≤ e i) (u : V) :
    wt (D u) e ≤ num (fun p => Out u p ∧ Low p) := by
  have E : wt (D u) e + e u + num (Out u) ≤
      allsum (e (V := V)) + num (fun p => Out u p ∧ Low p) := by
    rw [←pointSum u e]
    unfold wt num
    rw [←addSum,←addSum,←addSum]
    apply monoSum
    intro i
    have := m i
    rcases game u i with w|w|w
    · subst i; simp [D,Out,I,loop]
    · have a := Ne.symm (diff w)
      by_cases q : Low i
      · simp [D,Out,I,w,rev w,a,q]; omega
      · simp [D,Out,I,w,rev w,a,q]
        unfold Low at q; omega
    · simp [D,Out,I,w,rev w,diff w]
  rw [excess_sum,out_degree] at E
  omega

theorem loser_bound (m : ∀ i : V, 0 ≤ e i) (uQ : Q u) :
    wt (D u) e ≤ num (Active (V := V)) := by
  refine Int.le_trans (low_victims m u) (num_le ?_)
  intro p hp
  exact byContradiction (fun n => rev hp.1 (uQ p ⟨hp.2,n⟩))

theorem loser_no_tight (h : Base V) (uQ : Q u) (v : V) : ¬Tight u v := by
  intro t
  have sub : J u v ≤ wt (D u) e :=
    wt_mono (fun _ w => w.1) (fun i _ => h.mn i)
  have := loser_bound h.mn uQ
  have := active_max h
  have := h.h u v t
  omega

end EP.Alternate
#print axioms EP.Alternate.low_victims
#print axioms EP.Alternate.loser_bound
#print axioms EP.Alternate.loser_no_tight
