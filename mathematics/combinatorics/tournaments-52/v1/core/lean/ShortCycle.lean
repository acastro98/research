import ShortClean
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Alternate

variable {V : Type} [G : Game V]


variable {i j k p u y : V}

-- Every tail of a triple head beats every inactive low.
theorem all_loss (h : Base V) (q : Quiet p) (tr : t p = 3)
    (a : Arc i p) (r : Quiet y) : i ▷ y := by
  rcases game p y with e|w|w
  · subst y; exact a.1
  · exact no_reverse h q r a w
  have m : Multi p := ⟨q,by omega⟩
  have ns : t y ≤ 1 := by
    apply byContradiction
    intro no
    have := (pair_order h ⟨r,by omega⟩ m w).2
    omega
  have zero := no_single h r ns
  obtain ⟨k,b,kb⟩ := failed_tail h r m w
  have demand := quiet_demand h r q b (.inr ⟨kb,w⟩)
  rw [credit_in] at demand
  have := owe_upper y p
  have := count_x y p (diff w) r.1 q.1
  have := quiet_nonneg h.s r w
  have bound := wt_nn (P := D y) (f := credit p) (fun u _ => credit_nn h.s q u)
  rw [credit_in] at bound
  rcases game i y with n|v|v
  · subst i; exact False.elim (tail_not_quiet a r)
  · exact v
  have := owe_strict a v
  omega

theorem pair_seven (h : Base V) (r : Cycle p i j k) (tr : t p = 3) : 7 ≤ x i k := by
  have le : num (Quiet (V := V)) ≤ num (Victims i k) :=
    num_le (fun _ q => ⟨all_loss h r.q tr r.a q, all_loss h r.q tr r.c q⟩)
  rw [common_out (Ne.symm (diff r.ca)), show e i = 0 from r.low h,
    show e k = 0 from r.rot.rot.low h] at le
  have := quiet_min h
  have := multi_info h r.mul r.a
  omega

-- The only negative on R i p can be at k. Same identity as in NoCycle.
theorem n_upper (r : Cycle p i j k) (h : Base V) : X i (D p) ≤ 2 := by
  have eq := count_x i p (diff r.a.1) (r.low h) r.q.1
  rw [tightX r.a.2] at eq
  have outside : X p (D i) = X p (R i p) := by
    have H := splitWt (D i) (D p) (x p)
    have zero : wt (fun v => D i v ∧ ¬ D p v) (x p) = 0 := by
      rw [wt_congr (P := fun v => D i v ∧ ¬ D p v) (f := x p) (g := fun _ => 0)
          (by
            intro v hv
            rcases game p v with a|a|a
            · subst v; exact xdiag _
            · exact dead_out h r.mul a
            · exact False.elim (hv.2 a)), wt_const,Int.mul_zero]
    rw [zero,Int.add_zero] at H
    exact H.symm
  have charge : ∀ v, R i p v → (-1)*I (v = k) ≤ x p v := by
    intro v hv
    by_cases w : v = k
    · rw [Ipos w, Int.mul_one]
      exact xbound h.s p v
    rw [Ineg w,Int.mul_zero]
    apply nonnegX h.s
    intro t
    have d : Arc v p := ⟨hv.2,t.symm⟩
    rcases r.only h d with e|e|e
    · subst v; exact loop _ hv.1
    · subst v; exact rev r.ab hv.1
    · exact w e
  have lo := wt_le (g := x p) charge
  rw [wt_mul, wt_point,Ipos (show R i p k from ⟨r.ca,r.c.1⟩)] at lo
  change (-1)*1 ≤ X p (R i p) at lo
  omega

-- Four disjoint pieces in D p. Use R k p, R j p minus R k p,
-- the singleton k, and account for at most seven other losses.
theorem short_contradiction (h : Base V) (r : Cycle p i j k) (tr : t p = 3) : False := by
  let L := fun v => R j p v ∨ R k p v
  let E := fun v => D p v ∧ ¬ L v
  have size : num L = 17 := by
    have u := num_union (R j p) (R k p)
    have m := head_meet h.s r.b r.c (diff r.bc)
    rw [r.b.2.2,r.c.2.2] at u
    unfold inside at m
    unfold L
    omega
  have sub (v : V) : D p v ∧ L v ↔ L v :=
    ⟨fun z => z.2, fun z => ⟨z.elim (fun a => a.2) (fun a => a.2),z⟩⟩
  have sizeE : num E = 8 := by
    have n := split_num (D p) L
    rw [num_congr sub, size, degree, show e p = 0 from r.q.1] at n
    unfold E
    omega
  have ek : E k := ⟨r.c.1,fun v => v.elim (fun a => rev r.bc a.1) (fun a => loop _ a.1)⟩
  have paid : 0 ≤ wt E (x i) := by
    have B : wt E (fun v => (8 : Int) * I (v = k) - 1) ≤ wt E (x i) := by
      apply wt_le
      intro v _
      by_cases a : v = k
      · rw [Ipos a, a]; have := pair_seven h r tr; omega
      rw [Ineg a]; have := xbound h.s i v; omega
    rw [wt_sub,wt_mul,wt_point,Ipos ek,wt_const,sizeE] at B
    omega
  have Z (v : V) (a : R j p v) : x i v = 0 :=
    local_zero h.s r.b.2 (show R j p i from ⟨r.ab,r.a.1⟩) a (r.low h)
  have hand : wt L (x i) = X i (R k p) := by
    have u := unionWt (R j p) (R k p) (x i)
    rw [wt_congr Z,wt_congr (P := fun v => R j p v ∧ R k p v)
      (f := x i) (g := fun _ => 0) (fun v a => Z v a.1),
      wt_const,wt_const,Int.mul_zero,Int.mul_zero,Int.add_zero,Int.zero_add] at u
    exact u
  have pieces := splitWt (D p) L (x i)
  rw [wt_eq sub,hand] at pieces
  change X i (R k p) + wt E (x i) = X i (D p) at pieces
  have need := distinguish_X h.s r.c.2.symm (r.low h) r.a.1 r.ca
  have := (h.h p k r.c.2.symm).1
  rw [flipR p k] at need
  have := n_upper r h
  omega

theorem quiet_two (h : Base V) (q : Quiet p) : t p ≤ 2 := by
  have := at_most_three h q
  apply byContradiction
  intro no
  obtain ⟨i,j,k,r⟩ := make_cycle h q (by omega)
  exact short_contradiction h r (by omega)

theorem quiet_clean (h : Base V) (q : Quiet p) : Clean p := by
  refine ⟨q.1,?_⟩
  intro i hi
  have a : Arc i p := ⟨(G.total hi.1).resolve_left (fun w => quiet_no_out q i ⟨w,hi⟩),hi.symm⟩
  apply head_obstruction h q a
  intro y r m
  have : ¬2 ≤ t y := fun n => m ⟨r,n⟩
  rw [no_single h r (by omega)]
  have := quiet_two h q
  omega

end EP.Alternate
#print axioms EP.Alternate.quiet_clean
#check EP.Alternate.quiet_clean
