import Tails
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Alternate

variable {V : Type} [G : Game V]


variable {i j k p u y : V}

-- A low winner must fail on a tail of any multiple head.
theorem failed_tail (h : Base V) (q : Quiet y) (m : Multi p) (w : y ▷ p) :
    ∃ i, Arc i p ∧ i ▷ y := by
  apply byContradiction
  intro no
  have all (i : V) (a : Arc i p) : R i p y := by
    refine ⟨?_,w⟩
    rcases game y i with n|v|v
    · subst y; exact False.elim (quiet_no_out q p a)
    · exact v
    exact (no ⟨i,a,v⟩).elim
  obtain ⟨i,a⟩ := pick (P := tails p) (by have := m.2; unfold t at this; omega)
  obtain ⟨j,b,ne⟩ := other m i
  exact lo_not q.1 (meet_high h m.1 b a ne (all j b) (all i a))

theorem cycle_low (h : Base V) (r : Cycle p i j k) (a : Arc u p) : Low u := by
  rcases r.only h a with e|e|e
  · subst u; exact r.low h
  · subst u; exact r.rot.low h
  · subst u; exact r.rot.rot.low h

-- As a consequence, a multiple winner has exactly three tails.
-- It can fail only against a high tail of its opponent.
theorem pair_order (h : Base V) (m : Multi y) (n : Multi p) (w : y ▷ p) :
    t y = 3 ∧ t p = 2 := by
  obtain ⟨i,a,v⟩ := failed_tail h m.1 n w
  have gain := distinguish_X h.s a.2.symm m.1.1 w v
  have := (h.h p i a.2.symm).1
  have price := total_limit h m (R p i)
  have := num_nn (fun k => tails y k ∧ R p i k)
  have := at_most_three h m.1
  have three : t y = 3 := by omega
  have limit (k : V) (d : Arc k y) : ¬ k ▷ i := by
    intro ki
    have low := num_ge (P := fun k => tails y k ∧ R p i k)
      (p := k) ⟨d,no_reverse h m.1 n.1 d w,ki⟩
    omega
  obtain ⟨j,k,l,r⟩ := make_cycle h m.1 (by omega)
  have both (k : V) (d : Arc k y) (ne : i ≠ k) : R k y i :=
    ⟨(G.total ne).resolve_right (limit k d),v⟩
  have ij : i ≠ j := by intro e; subst i; exact limit l r.c r.ca
  have ik : i ≠ k := by intro e; subst i; exact limit j r.a r.ab
  have hi := meet_high h m.1 r.a r.b (diff r.ab) (both j r.a ij) (both k r.b ik)
  refine ⟨three,?_⟩
  have := n.2
  apply byContradiction
  intro ne
  obtain ⟨j',k',l',r'⟩ := make_cycle h n.1 (by omega)
  exact lo_not (cycle_low h r' a) hi

theorem at_most_two (h : Base V) : num (Multi (V := V)) ≤ 2 := by
  have eq := split_num (Multi (V := V)) (fun v => t v = 2)
  have one : num (fun v : V => Multi v ∧ t v = 2) ≤ 1 := by
    apply num_unique
    intro i j mi mj
    rcases game i j with n|w|w
    · exact n
    · have := (pair_order h mi.1 mj.1 w).1; have := mi.2; omega
    · have := (pair_order h mj.1 mi.1 w).1; have := mj.2; omega
  have two : num (fun v : V => Multi v ∧ ¬ t v = 2) ≤ 1 := by
    apply num_unique
    intro i j mi mj
    rcases game i j with n|w|w
    · exact n
    · exact (mj.2 (pair_order h mi.1 mj.1 w).2).elim
    · exact (mi.2 (pair_order h mj.1 mi.1 w).2).elim
  omega

theorem low_budget (s : S4 V) (q : Quiet p) (y : V) :
    0 ≤ X p (D y) + t p := by
  have bd := wt_nn (P := D y) (f := credit p) (fun u _ => credit_nn s q u)
  rw [credit_in] at bd
  have := owe_upper p y
  omega

theorem same_side (h : Base V) (q : Quiet p) (r : Quiet y) (a : Arc i p)
    (ne : y ≠ p) (sm : t p + t y ≤ 2) :
    (R i p y ∧ Low y) ∨ Victims i p y := by
  rcases G.total ne with w|w
  · refine .inl ⟨⟨?_,w⟩,r.1⟩
    rcases game y i with n|v|v
    · subst y; exact False.elim (quiet_no_out r p a)
    · exact v
    have H := distinguish_X h.s a.2.symm r.1 w v
    have j := (h.h p i a.2.symm).1
    have cr := credit_sum y (R p i)
    have := num_nn (fun k => tails y k ∧ R p i k)
    have higher : wt (R p i) (credit y) ≤ wt (D p) (credit y) :=
      wt_mono (fun _ z => z.1) (fun k _ => credit_nn h.s r k)
    rw [credit_in] at higher
    have := owe_upper y p
    have := count_x p y (Ne.symm ne) q.1 r.1
    have := low_budget h.s q y
    have nn := quiet_nonneg h.s r w
    rw [xflip] at nn
    omega
  · exact .inr ⟨no_reverse h q r a w,w⟩

theorem head_obstruction (h : Base V) (q : Quiet p) (a : Arc i p)
    (sm : ∀ y : V, Quiet y → ¬ Multi y → t p + t y ≤ 2) : False := by
  let L := fun y => R i p y ∧ Low y
  have bound : num (Quiet (V := V)) ≤
      num (fun y => y = p) + num (Multi (V := V)) + num L + num (Victims i p) := by
    unfold num
    rw [← addSum, ← addSum, ← addSum]
    apply monoSum
    intro y
    have side : Quiet y → y = p ∨ Multi y ∨ L y ∨ Victims i p y := by
      intro r
      by_cases ey : y = p
      · exact .inl ey
      by_cases m : Multi y
      · exact .inr (.inl m)
      exact .inr (.inr (same_side h q r a ey (sm y r m)))
    unfold I
    grind
  have loc : num L = 11 - g i p := local_lows h a.2
  rw [num_point, loc, common_out a.2.1, tightX a.2] at bound
  have := at_most_two h
  have := quiet_min h
  have := H_range h a.2
  have := h.mn i
  have := h.mn p
  omega

theorem no_single (h : Base V) (q : Quiet p) (sm : t p ≤ 1) : t p = 0 := by
  have nn : 0 ≤ t p := num_nn _
  apply byContradiction
  intro nz
  obtain ⟨i,a⟩ := pick (P := tails p) (by change 0 < t p; omega)
  apply head_obstruction h q a
  intro y r m
  have : ¬2 ≤ t y := fun n => m ⟨r,n⟩
  omega

end EP.Alternate
#print axioms EP.Alternate.no_single
