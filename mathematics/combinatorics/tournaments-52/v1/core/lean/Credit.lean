import Capacity
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def credit (p i : V) := x p i + I (tails p i)
def owe (p y : V) := num (fun i => tails p i ∧ D y i)
variable {i j p u y : V}

theorem credit_nn (s : S4 V) (q : Quiet p) (v : V) : 0 ≤ credit p v := by
  unfold credit
  by_cases a : x p v < 0
  · have t := negTight s a
    have d : tails p v := ⟨(G.total t.1).resolve_left (fun w => quiet_no_out q v ⟨w,t⟩),
      t.symm⟩
    rw [Ipos d,tightX t]
    omega
  · have := Inonneg (tails p v)
    omega

theorem credit_sum (p : V) (P : V → Prop) :
    wt P (credit p) = X p P + num (fun v => tails p v ∧ P v) := by
  unfold credit X
  rw [wt_add, wt_I, inter]
theorem credit_in (p y : V) : wt (D y) (credit p) = X p (D y) + owe p y :=
  credit_sum _ _

theorem credit_total (h : Base V) (m : Multi p) : allsum (credit p) = t p := by
  unfold credit t num
  rw [addSum,x_parts,low_in m.1.1,multi_out h m, Int.zero_add, Int.zero_add]

theorem total_limit (h : Base V) (m : Multi p) (P : V → Prop) :
    X p P + num (fun i => tails p i ∧ P i) ≤ t p := by
  rw [← credit_sum, ← credit_total h m]
  exact wt_mono_all (credit_nn h.s m.1)
theorem owe_upper (p y : V) : owe p y ≤ t p := num_le (fun _ x => x.1)
theorem owe_strict (a : Arc i p) (w : y ▷ i) : owe p y < t p := by
  let Q := fun v => tails p v ∧ D y v
  have n : ¬ Q i := fun h => rev w h.2
  have b : num (fun v => Q v ∨ v = i) ≤ t p := by
    apply num_le
    intro v hv
    rcases hv with r|r
    · exact r.1
    · subst v; exact a
  rw [one_more n] at b
  change num Q < t p
  omega

theorem quiet_demand (h : Base V) (q : Quiet p) (r : Quiet y) (a : Arc i y)
    (w : p ▷ i ∧ y ▷ p ∨ i ▷ p ∧ p ▷ y) :
    t y ≤ wt (D y) (credit p) := by
  have bd : J i y - 7 ≤ X p (R i y) := by
    rcases w with w|w
    · exact distinguish_X h.s a.2 q.1 w.1 w.2
    · have dd := distinguish_X h.s a.2.symm q.1 w.2 w.1
      unfold J at *
      rw [flipR y i] at dd
      exact dd
  have cr := credit_sum p (R i y)
  have := num_nn (fun v => tails p v ∧ R i y v)
  have := tail_limit h r a
  have mw : wt (R i y) (credit p) ≤ wt (D y) (credit p) :=
    wt_mono (fun _ hv => hv.2) (fun u _ => credit_nn h.s q u)
  omega

theorem no_reverse (h : Base V) (q : Quiet p) (r : Quiet y)
    (a : Arc i p) (w : p ▷ y) : i ▷ y := by
  rcases game i y with n|v|v
  · subst i; exact False.elim (rev w a.1)
  · exact v
  have demand := quiet_demand h r q a (.inl ⟨v,w⟩)
  have ex := count_x p y (diff w) q.1 r.1
  have xy := quiet_nonneg h.s q w
  have op := owe_strict a v
  rw [credit_in] at demand
  by_cases cg : 0 < owe y p
  · obtain ⟨j,bj,jp⟩ := pick cg
    have demand' := quiet_demand h q r bj (.inr ⟨jp,w⟩)
    rw [credit_in] at demand'
    have := owe_upper y p
    omega
  · have nn := wt_nn (P := D y) (f := credit p) (fun k _ => credit_nn h.s q k)
    rw [credit_in] at nn
    omega

theorem quiet_in_R (h : Base V) (q : Quiet p) (a : Arc i p) (r : Quiet y)
    (w : y ▷ i) : R i p y := by
  refine ⟨w,?_⟩
  rcases game y p with n|b|b
  · subst y; exact False.elim (rev w a.1)
  · exact b
  · exact False.elim (rev w (no_reverse h q r a b))

theorem quiet_losses (h : Base V) (q : Quiet p) (a : Arc i p) :
    num (fun y => Quiet y ∧ y ▷ i) ≤ 11 - g i p := by
  rw [← local_lows h a.2]
  exact num_le (fun _ r => ⟨quiet_in_R h q a r.1 r.2, r.1.1⟩)

end EP
#print axioms EP.no_reverse
#print axioms EP.quiet_losses
