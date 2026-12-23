import ValueDeg
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}
variable {V : Type} [G : Game V]


omit G in
theorem with_player (P : V → Prop) (a : V) (U : V → Prop) :
    event (plus P a) U = event P U * I (U a) := by
  have E : included (plus P a) U ↔ included P U ∧ U a := by
    exact ⟨fun h => ⟨fun v t => h v (.inl t), h a (.inr rfl)⟩,
      fun h v t => t.elim (h.1 v) (fun e => e.symm ▸ h.2)⟩
  rw [event,event,E,Iand]

theorem outside_sum (P : V → Prop) (l : Int) (f : (V → Prop) → V → Int)
    (all : ∀ a, Span l 7 (fun U => event (plus P a) U * f U a)) :
    Span l 7 (fun U => event P U * tot (pickList U) (f U)) := by
  have h := finite_span G.vs (fun a U => event (plus P a) U * f U a) (fun a _ => all a)
  simpa only [tot_pick,wt,allsum,with_player,Int.mul_assoc,tot_mul] using h

theorem begin_sum (l : Int) (f : (V → Prop) → V → Int)
    (all : ∀ a, Span l 7 (fun U => event (plus empty a) U * f U a)) :
    Span l 7 (fun U => tot (pickList U) (f U)) := by
  have emp (U : V → Prop) : event empty U = 1 :=
    Ipos (show included empty U from fun _ t => False.elim t)
  simpa only [emp,Int.one_mul] using outside_sum empty l f all

theorem guard_value {F : (V → Prop) → Int} {P : V → Prop} {l : Int} {b : Prop}
    (val : Span 0 (7-l) F) (mask : b → num P = l) :
    Span l 7 (fun U => event P U * (I b * F U)) := by
  by_cases h : b
  · simp only [Ipos h,Int.one_mul]
    exact rooted (mask h) val
  · simp only [Ineg h,Int.zero_mul,Int.mul_zero]; exact .zero

theorem one (x : V) : num (plus empty x) = 1 := by
  exact (one_more (show ¬empty x from fun h => h)).trans
    (congrArg (· + 1) (num_zero (P := empty) (fun _ q => q)))

theorem two {x y : V} (ne : x ≠ y) : num (plus (plus empty x) y) = 2 := by
  have d : ¬plus empty x y := fun h => h.elim (fun q => q) (Ne.symm ne)
  exact (one_more d).trans (congrArg (· + 1) (one _))

theorem three {x y z : V} (d : diff3 x y z) : num (plus (plus (plus empty x) y) z) = 3 := by
  have n : ¬plus (plus empty x) y z := by unfold diff3 at d; unfold plus empty; grind
  exact (one_more n).trans (congrArg (· + 1) (two d.1))

theorem four_size {x y z u : V} (d : diff4 x y z u) :
    num (plus (plus (plus (plus empty x) y) z) u) = 4 := by
  have n : ¬plus (plus (plus empty x) y) z u := by unfold diff4 at d; unfold plus empty; grind
  exact (one_more n).trans (congrArg (· + 1) (three d.1))

theorem rooted1 (p : Cert) : Span 1 7 (fun U => F1 p G.beats (pickList U)) := by
  unfold F1
  apply begin_sum
  intro a
  exact rooted (one a) (span1 p G.beats a)

theorem rooted2 (p : Cert) (m : Int) :
    Span 2 7 (fun U => F2 p m G.beats (pickList U)) := by
  unfold F2 twice
  apply begin_sum
  intro a
  apply outside_sum
  intro b
  exact guard_value (span_t p m G.beats a b) (fun h => two (diff h))

theorem rooted3 (p : Cert) : Span 3 7 (fun U => F3 p G.beats (pickList U)) := by
  unfold F3 thrice twice
  apply begin_sum
  intro a
  apply outside_sum
  intro b
  apply outside_sum
  intro c
  exact guard_value (span_th p G.beats a b c) (fun h => three ⟨diff h.1,h.2.2,diff h.2.1⟩)

theorem rooted4 (p : Cert) : Span 4 7 (fun U => F4 p G.beats (pickList U)) := by
  unfold F4 four thrice twice
  apply begin_sum
  intro a
  apply outside_sum
  intro b
  apply outside_sum
  intro c
  apply outside_sum
  intro d
  exact guard_value (span_f p G.beats a b c d) four_size

end Flag
end EP
#print axioms EP.Flag.rooted1
#print axioms EP.Flag.rooted2
#print axioms EP.Flag.rooted3
#print axioms EP.Flag.rooted4
