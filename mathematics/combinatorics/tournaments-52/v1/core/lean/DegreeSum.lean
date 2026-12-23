import Scores
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}
variable {V : Type} [G : Game V]


theorem span_const (v : Int) {k : Int} (h : 0 ≤ k) :
    Span 0 k (fun _ : V → Prop => v) :=
  extend (const_span v) (by decide) h

theorem span_inside (a : V) : Span 0 1 (fun U => I (U a)) := by
  have E : (fun U : V → Prop => I (U a)) = event (fun x => x = a) := by
    funext U
    unfold event
    rw [show included (fun x => x = a) U ↔ U a from
      ⟨fun h => h a rfl,fun h x eq => eq.symm ▸ h⟩]
  rw [E]
  exact .atom _ (num_nn _) (Int.le_of_eq (num_point a))

-- Adding a sampled witness to a sum increases maximum degree by at most one.
theorem sum_sample (f : (V → Prop) → V → Int) (h : Int)
    (bound : ∀ a, Span 0 h (fun U => f U a)) :
    Span 0 (1+h) (fun U => tot (pickList U) (f U)) := by
  simp only [tot_pick,wt,allsum]
  exact finite_span G.vs (fun a U => I (U a) * f U a)
    (fun a _ => times (span_inside a) (bound a))

theorem span2 (f : V → V → Int) :
    Span 0 2 (fun U => twice (pickList U) f) := by
  unfold twice
  exact sum_sample (fun U a => tot (pickList U) (f a)) 1
    (fun a => sum_sample (fun _ b => f a b) 0 (fun b => const_span _))

theorem span3 (f : V → V → V → Int) :
    Span 0 3 (fun U => thrice (pickList U) f) :=
  sum_sample (fun U a => twice (pickList U) (f a)) 2 (fun a => span2 (f a))

theorem span_cell (P : V → Prop) (q : Int) :
    Span 0 1 (fun U => cnt (pickList U) P - q) := by
  have E : (fun U => cnt (pickList U) P - q) =
      fun U => -q + wt U (fun x => I (P x)) := by
    funext U; rw [cnt,tot_pick]; omega
  rw [E]
  exact affine _ _

theorem span_sub {f : (V → Prop) → Int} (z : Int) (h : Span 0 1 f) :
    Span 0 1 (fun S => z - f S) := by
  have e : (fun S => z - f S) = (fun S => z + -1 * f S) := by
    funext; omega
  rw [e]; exact .add (span_const _ (by decide)) (.mul _ h)

def Linear (F : (V → Prop) → Z) := ∀ j, Span 0 1 (fun U => coord (F U) j)

theorem nil_lin : Linear (V := V) (fun _ => []) := fun _ => span_const 0 (by decide)

theorem cons_lin {f : (V → Prop) → Int} {L : (V → Prop) → Z}
    (a : Span 0 1 f) (b : Linear L) : Linear (fun U => f U :: L U) := by
  intro j
  cases j with
  | zero => exact a
  | succ j => exact b j

theorem mon_deg (l : List Nat) {F : (V → Prop) → Z} (ok : Linear F) :
    Span 0 (l.length : Int) (fun U => mon (F U) l) := by
  induction l with
  | nil => exact const_span _
  | cons a xs ih =>
    rw [List.length_cons,Int.natCast_succ,Int.add_comm]
    exact times (ok a) ih

theorem eval_deg {d : Nat} (p : Poly d) {F : (V → Prop) → Z} (ok : Linear F) :
    Span 0 (d : Int) (fun U => eval p (F U)) := by
  apply finite_span p.terms (fun t U => t.1 * mon (F U) t.2)
  intro t u
  exact .mul _ (extend (mon_deg _ ok) (by decide) (by have := p.degree t u; omega))

theorem gram_deg {Y : Type} (a : List (Atom Y)) (f : (V → Prop) → Nat → Int)
    (g : (V → Prop) → Y → Int) (n b : Int)
    (k : ∀ i, Span 0 n (fun U => f U i)) (l : ∀ i, Span 0 b (fun U => g U i)) :
    Span 0 (n+(b+b)) (fun U => gram a (f U) (g U)) := by
  apply finite_span a (fun t U => t.w * (f U t.ix * (g U t.form * g U t.form)))
  intro t _
  exact .mul _ (times (k _) (times (l _) (l _)))

end Flag
end EP
#print axioms EP.Flag.sum_sample
#print axioms EP.Flag.span3
#print axioms EP.Flag.eval_deg
#print axioms EP.Flag.gram_deg
