import Credit
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j k p u : V}

theorem tail_not_quiet (a : Arc i p) : ¬Quiet i := fun hi => quiet_no_out hi p a

theorem victim_lower (P F : V → Prop) (hi : ¬ P i) (hj : ¬ P j)
    (fv : ∀ u, F u → Victims i j u) (fp : ∀ u, F u → ¬ P u) :
    num P + num F ≤ num (Victims i j) +
    num (fun u => P u ∧ u ▷ i) + num (fun u => P u ∧ u ▷ j) := by
  unfold num
  rw [← addSum, ← addSum, ← addSum]
  apply monoSum
  intro u
  by_cases a : F u
  · rw [Ipos a,Ineg (fp u a),Ipos (fv u a)]
    dsimp only
    have := Inonneg (P u ∧ u ▷ i)
    have := Inonneg (P u ∧ u ▷ j)
    omega
  · rw [Ineg a]
    by_cases b : P u
    · have ni : u ≠ i := fun h => hi (h ▸ b)
      have nj : u ≠ j := fun h => hj (h ▸ b)
      have := G.total ni
      have := G.total nj
      unfold I Victims
      grind
    · rw [Ineg b]
      dsimp only
      have := Inonneg (Victims i j u)
      have := Inonneg (P u ∧ u ▷ i)
      have := Inonneg (P u ∧ u ▷ j)
      omega

theorem tails_positive (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) : 0 < x i j := by
  have K := victim_lower Quiet (fun _ => False) (tail_not_quiet a) (tail_not_quiet b)
    (fun _ u => u.elim) (fun _ u => u.elim)
  rw [common_out ne,num_zero (P := fun _ : V => False) (by intro u; exact id)] at K
  have := quiet_losses h q a
  have := quiet_losses h q b
  have m := two_multi q a b ne
  have := multi_g h m a b
  have := (geometry h m a).1
  have := h.mn i
  have := h.mn j
  omega

theorem high_tail (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (ne : i ≠ j) (hi : High i) : i ▷ j :=
  ((high_union h q a b ne a.1 hi).resolve_left (selfL i p)).1

theorem beaten_low (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (w : i ▷ j) : Low j :=
  (neg_hi h j).mp (fun hj => rev w (high_tail h q b a (Ne.symm (diff w)) hj))

theorem no_sink (h : Base V) (q : Quiet p)
    (a : Arc i p) (b : Arc j p) (c : Arc k p) (ki : k ▷ i) (ji : j ▷ i) : k = j := by
  apply byContradiction
  intro ne
  have z := tails_positive h q c b ne
  have rk : R i p k := ⟨ki,c.1⟩
  have rj : R i p j := ⟨ji,b.1⟩
  rcases G.total ne with w|w
  · have := local_zero h.s a.2 rj rk (beaten_low h q c b w)
    rw [xflip] at this
    omega
  · have := local_zero h.s a.2 rk rj (beaten_low h q b c w)
    omega

theorem at_most_three (h : Base V) (q : Quiet p) : t p ≤ 3 := by
  have nn := num_nn (tails p)
  by_cases pos : 0 < t p
  · have u (v : V) (a : tails p v) : inn (tails p) v ≤ 1 :=
      num_unique (fun _ _ b c => no_sink h q a c.1 b.1 b.2 c.2)
    have bound := wt_upper u
    have I := internal (tails p)
    unfold t at *
    have le : num (tails p) * (num (tails p) - 1) ≤ num (tails p)*2 := by omega
    have := Int.le_of_mul_le_mul_left le pos
    omega
  · omega

structure Cycle (p i j k : V) : Prop where
  q : Quiet p
  a : Arc i p
  b : Arc j p
  c : Arc k p
  ab : i ▷ j
  bc : j ▷ k
  ca : k ▷ i

theorem Cycle.rot (r : Cycle p i j k) : Cycle p j k i :=
  ⟨r.q,r.b,r.c,r.a,r.bc,r.ca,r.ab⟩
theorem Cycle.low (r : Cycle p i j k) (h : Base V) : Low i := beaten_low h r.q r.c r.a r.ca
theorem Cycle.act (r : Cycle p i j k) (h : Base V) : Active i := ⟨r.low h,p,r.a⟩
theorem Cycle.mul (r : Cycle p i j k) : Multi p := two_multi r.q r.a r.b (diff r.ab)
theorem Cycle.only (r : Cycle p i j k) (h : Base V) (d : Arc u p) :
    u = i ∨ u = j ∨ u = k := by
  by_cases n₁ : u = i
  · exact .inl n₁
  by_cases n₂ : u = j
  · exact .inr (.inl n₂)
  by_cases n₃ : u = k
  · exact .inr (.inr n₃)
  have iu := (G.total n₁).resolve_left (fun w => n₃ (no_sink h r.q r.a r.c d w r.ca))
  have ju := (G.total n₂).resolve_left (fun w => n₁ (no_sink h r.q r.b r.a d w r.ab))
  exact False.elim (diff r.ab (no_sink h r.q d r.b r.a iu ju))

theorem make_cycle (h : Base V) (q : Quiet p) (n : 3 ≤ t p) :
    ∃ i j k, Cycle p i j k := by
  have mt : Multi p := ⟨q,by omega⟩
  obtain ⟨i,a⟩ := pick (P := tails p) (by unfold t at n; omega)
  obtain ⟨j,b,ji⟩ := other mt i
  have sz : num (fun u => u = i ∨ u = j) ≤ 2 := by
    have e := num_union (fun u => u = i) (fun u => u = j)
    rw [num_point,num_point] at e
    have := num_nn (fun u => u = i ∧ u = j)
    omega
  obtain ⟨k,c,nk⟩ := pick_out (P := tails p) (Q := fun u => u = i ∨ u = j)
    (by unfold t at n; omega)
  have ki : k ≠ i := fun e => nk (.inl e)
  have kj : k ≠ j := fun e => nk (.inr e)
  rcases G.total ji with w|w
  · have ik := (G.total ki).resolve_left (fun r => kj (no_sink h q a b c r w))
    have kj' := (G.total kj).resolve_right (fun r => ji (no_sink h q c a b r ik))
    exact ⟨j,i,k,q,b,a,c,w,ik,kj'⟩
  · have jk := (G.total kj).resolve_left (fun r => ki (no_sink h q b a c r w))
    have ki' := (G.total ki).resolve_right (fun r => ji (no_sink h q c a b jk r))
    exact ⟨i,j,k,q,a,b,c,w,jk,ki'⟩

end EP
#print axioms EP.at_most_three
#print axioms EP.make_cycle
#print axioms EP.Cycle.only
