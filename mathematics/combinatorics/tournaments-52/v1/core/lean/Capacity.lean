import Two
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j p u : V}

theorem cap_count {P Q : V → Prop} {W : V → V → Prop} {k : Int}
    (used : ∀ i, P i → k ≤ num (fun v => Q v ∧ W i v))
    (unique : ∀ v, Q v → ∀ i j, P i → P j → W i v → W j v → i = j) :
    num P * k ≤ num Q := by
  let f := fun i v => I (W i v)
  have bd (i : V) (pi : P i) : k ≤ wt Q (f i) := by
    unfold f
    rw [wt_I]; exact used i pi
  have h := wt_lower bd
  rw [wt_swap] at h
  have hu : wt Q (fun v => wt P (fun i => f i v)) ≤ num Q * 1 := by
    apply wt_upper
    intro v hv
    unfold f
    rw [wt_I]
    exact num_unique (fun i j a b => unique v hv i j a.1 b.1 a.2 b.2)
  omega

theorem high_use (h : Base V) (m : Multi p) (a : Arc i p) :
    t p * (g i p - 5) ≤ 2 * g i p - 5 := by
  let Q := fun v => D p v ∧ High v
  have eq : num Q = 2*g i p - 5 := (multi_info h m a).2.2.1
  rw [← eq]
  apply cap_count (P := tails p) (Q := Q) (W := fun j v => ¬ R j p v)
  · intro j bj
    have H := split_num Q (R j p)
    have E : num (fun v => Q v ∧ R j p v) = g j p := by
      apply num_congr
      intro v
      exact ⟨fun r => ⟨r.2, r.1.2⟩,fun r => ⟨⟨r.1.2,r.2⟩,r.1⟩⟩
    rw [E, ← multi_g h m a bj] at H
    omega
  · intro v hv j k bj bk vj vk
    apply byContradiction
    intro n
    exact (high_union h m.1 bj bk n hv.1 hv.2).elim vj vk

theorem local_lows (h : Base V) (a : Tight i p) : lows (R i p) = 11 - g i p := by
  have E := high_low h (R i p)
  rw [a.2] at E
  change g i p + lows (R i p) = _ at E
  omega

theorem low_use (h : Base V) (m : Multi p) (a : Arc i p) :
    t p * (11 - g i p) ≤ 30 - 2 * g i p := by
  let Q := fun v => D p v ∧ Low v
  have eq : num Q = 30 - 2*g i p := (multi_info h m a).2.2.2.1
  rw [← eq]
  apply cap_count (P := tails p) (Q := Q) (W := fun j v => R j p v)
  · intro j bj
    have E : num (fun v => Q v ∧ R j p v) = lows (R j p) := by
      apply num_congr
      intro v
      exact ⟨fun r => ⟨r.2, r.1.2⟩,fun r => ⟨⟨r.1.2,r.2⟩,r.1⟩⟩
    rw [E, local_lows h (show Arc j p from bj).2, ← multi_g h m a bj]
    exact Int.le_refl _
  · intro v hv j k bj bk vj vk
    apply byContradiction
    intro n
    exact lo_not hv.2 (meet_high h m.1 bj bk n vj vk)

theorem tail_limit (h : Base V) (q : Quiet p) (a : Arc i p) :
    t p ≤ J i p - 7 := by
  have j := (h.h i p a.2).1
  by_cases n : 2 ≤ t p
  · have m : Multi p := ⟨q,n⟩
    have info := multi_info h m a
    have x := high_use h m a
    have y := low_use h m a
    have options : g i p = 5 ∨ g i p = 6 ∨ g i p = 7 ∨ g i p = 8 := by omega
    rcases options with u|u|u|u <;> rw [u] at x y <;> omega
  · omega

theorem geometry (h : Base V) (m : Multi p) (a : Arc i p) :
    13 < num (Quiet (V := V)) - 2*(11 - g i p) ∧
    99 < 3*num (Quiet (V := V)) + 5*g i p := by
  have := active_bound h
  have := quiet_size h
  have := multi_info h m a
  omega

end EP
#print axioms EP.tail_limit
#print axioms EP.geometry
