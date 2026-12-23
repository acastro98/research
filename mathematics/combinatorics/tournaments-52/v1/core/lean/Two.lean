import WeightBound
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j p u : V}

def Multi (p : V) := Quiet p ∧ 2 ≤ t p

theorem two_multi (q : Quiet p) (a : Arc i p) (b : Arc j p) (ne : i ≠ j) :
    Multi p := by
  refine ⟨q,?_⟩
  apply byContradiction
  intro small
  unfold t at small
  exact ne (num_le_one (P := tails p) (by omega) a b)

theorem other (m : Multi p) (i : V) : ∃ j, Arc j p ∧ j ≠ i := by
  have n := m.2
  unfold t at n
  exact pick_out (P := tails p) (Q := fun j => j = i) (by rw [num_point]; omega)

theorem two_weights (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) :
    wt (D p) e = 13 ∧ J i p + g i p = 18 ∧ g i p = g j p := by
  have := quiet_multi_weight h a b ne
  have := quiet_multi_weight h b a (Ne.symm ne)
  have := (h.h i p a.2).2
  have := (h.h j p b.2).2
  have := quiet_cap h q
  omega

theorem point_balance (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) (k : V) :
    I (R i p k) * e k + I (R j p k) * I (High k) =
    I (D p k) * e k + I (R i p k ∧ R j p k) := by
  have eq := two_weights h q a b ne
  have meet := head_meet h.s a b ne
  have K : J i p + g j p = wt (D p) e + inside i p j p := by omega
  have pbal := single_loss G.vs
    (f := fun u => I (R i p u) * e u + I (R j p u) * I (High u))
    (g := fun u => I (D p u) * e u + I (R i p u ∧ R j p u))
    (fun u _ => quiet_point h i j p u) (G.complete k)
  simp only [tot_add] at pbal
  have hg : tot G.vs (fun u => I (R j p u) * I (High u)) = g j p :=
    wt_I (R j p) High
  rw [hg] at pbal
  unfold J inside wt num allsum at K
  dsimp only at K
  have := quiet_point h i j p k
  omega

theorem meet_high (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) (ui : R i p u) (uj : R j p u) :
    High u := by
  have H := point_balance h q a b ne u
  rw [Ipos ui, Ipos uj, Ipos (show D p u from ui.2), Ipos (And.intro ui uj)] at H
  apply byContradiction
  intro n
  rw [Ineg n] at H
  omega

theorem high_union (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) (up : D p u) (hi : High u) :
    R i p u ∨ R j p u := by
  have H := point_balance h q a b ne u
  rw [Ipos up, Ipos hi] at H
  unfold High at hi
  by_cases r : R i p u
  · exact .inl r
  by_cases t : R j p u
  · exact .inr t
  rw [Ineg r, Ineg t, Ineg (show ¬(R i p u ∧ R j p u) from fun e => r e.1)] at H
  omega

theorem two_highs (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) :
    highs (D p) = 2*g i p - 5 ∧ 5 ≤ g i p := by
  let P := fun u => R i p u ∧ High u
  let Q := fun u => R j p u ∧ High u
  have join : num (fun u => P u ∨ Q u) = highs (D p) := by
    apply num_congr
    intro k
    constructor
    · intro r
      rcases r with r|r
      · exact ⟨r.1.2,r.2⟩
      · exact ⟨r.1.2,r.2⟩
    · intro r
      exact (high_union h q a b ne r.1 r.2).imp (fun w => ⟨w,r.2⟩) (fun w => ⟨w,r.2⟩)
  have both : num (fun u => P u ∧ Q u) = 5 := by
    rw [← head_meet h.s a b ne]
    apply num_congr
    intro k
    constructor
    · exact fun r => ⟨r.1.1,r.2.1⟩
    · intro r
      have hi := meet_high h q a b ne r.1 r.2
      exact ⟨⟨r.1,hi⟩,r.2,hi⟩
  have H := num_union P Q
  have M := num_le (P := fun u => P u ∧ Q u) (Q := P) (fun _ z => z.1)
  rw [join, both, show num P = g i p from rfl, show num Q = g j p from rfl] at H
  rw [both,show num P = g i p from rfl] at M
  have := (two_weights h q a b ne).2.2
  omega

theorem multi_info (h : Base V) (m : Multi p) (a : Arc i p) :
    wt (D p) e = 13 ∧ J i p + g i p = 18 ∧
    highs (D p) = 2*g i p - 5 ∧ lows (D p) = 30 - 2*g i p ∧
    5 ≤ g i p ∧ g i p ≤ 8 ∧ 18 - 2*g i p ≤ bonus V := by
  obtain ⟨j,b,n⟩ := other m i
  have := two_highs h m.1 a b (Ne.symm n)
  have := two_weights h m.1 a b (Ne.symm n)
  have := H_range h a.2
  have z := high_low h (D p)
  rw [degree, show e p = 0 from m.1.1] at z
  omega

theorem multi_g (h : Base V) (m : Multi p) (a : Arc i p) (b : Arc j p) :
    g i p = g j p := by
  have := multi_info h m a
  have := multi_info h m b
  omega

theorem multi_out (h : Base V) (m : Multi p) : X p (Out p) = 0 := by
  obtain ⟨i,a⟩ := pick (P := tails p) (by have := m.2; unfold t at this; omega)
  rw [low_out m.1.1,(multi_info h m a).1]
  omega

theorem dead_out (h : Base V) (m : Multi p) (w : p ▷ u) : x p u = 0 := by
  apply point_lower (P := Out p) (f := x p) (fun _ r => quiet_nonneg h.s m.1 r) _ w
  rw [Int.mul_zero]; exact Int.le_of_eq (multi_out h m)

end EP
#print axioms EP.multi_info
#print axioms EP.dead_out
