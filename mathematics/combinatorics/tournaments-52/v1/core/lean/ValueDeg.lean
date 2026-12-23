import DegreeSum
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}
variable {V : Type} [G : Game V]


theorem span1 (p : Cert) (r : Rel V) (x : V) :
    Span 0 6 (fun U => value1 p (pickList U) r x) :=
  .add (eval_deg p.p1 (F := fun U => [c1 (pickList U) r x])
          (cons_lin (span_cell _ 25) nil_lin))
       (gram_deg p.a1 (fun _ _ => 1) (fun U y => thrice (pickList U) (extra1 r x y))
          0 3 (fun _ => const_span _) (fun y => span3 (extra1 r x y)))

theorem f2_lin (m : Int) (r : Rel V) (x v : V) :
    Linear (fun U => f2 m (pickList U) r x v) := by
  unfold f2 c1 c2
  apply cons_lin (span_cell _ _)
  apply cons_lin (span_cell _ _)
  apply cons_lin (span_sub _ (span_cell _ _))
  apply cons_lin (span_sub _ (span_cell _ _))
  exact cons_lin (.add (span_const _ (by decide)) (span_cell _ _)) nil_lin

theorem span_t (p : Cert) (m : Int) (r : Rel V) (x v : V) :
    Span 0 5 (fun U => value2 p m (pickList U) r x v) := by
  refine .add (eval_deg p.p2 (F := fun U => z2 (pickList U) r x v) ?_)
    (gram_deg p.a2 (fun U => coord (f2 m (pickList U) r x v))
      (fun U y => twice (pickList U) (extra2 r x v y)) 1 2
      (f2_lin _ _ _ _) (fun y => span2 (extra2 r x v y)))
  unfold z2 c1 c2
  repeat' apply cons_lin (span_cell _ _)
  exact nil_lin

theorem span_th (p : Cert) (r : Rel V) (x v w : V) :
    Span 0 4 (fun U => value3 p (pickList U) r x v w) := by
  refine .add (eval_deg (p.p3 (decide (r x w))) (F := fun U => z3 (pickList U) r x v w) ?_)
    (gram_deg (p.a3 (decide (r x w))) (fun _ _ => 1)
      (fun U y => twice (pickList U) (extra3 r x v w y)) 0 2
      (fun _ => const_span _) (fun y => span2 (extra3 r x v w y)))
  unfold z3 c1 c2 c3
  repeat' apply cons_lin (span_cell _ _)
  exact nil_lin

theorem f4_lin (r : Rel V) (x v w z : V) :
    Linear (fun U => f4 (pickList U) r x v w z) := by
  unfold f4 c3 c4
  repeat' apply cons_lin (span_cell _ _)
  exact nil_lin

theorem z4_lin (r : Rel V) (x v w z : V) :
    Linear (fun U => z4 (pickList U) r x v w z) := by
  unfold z4 c1 c2
  repeat' apply cons_lin (span_cell _ _)
  exact nil_lin

theorem span_f (p : Cert) (r : Rel V) (x v w z : V) :
    Span 0 3 (fun U => value4 p (pickList U) r x v w z) :=
  gram_deg (p.a4 (arcs r x v w z)) (fun U => coord (f4 (pickList U) r x v w z))
    (fun U y => eval y (z4 (pickList U) r x v w z)) 1 1
    (f4_lin r x v w z) (fun y => eval_deg y (z4_lin r x v w z))

end Flag
end EP
#print axioms EP.Flag.span1
#print axioms EP.Flag.span_t
#print axioms EP.Flag.span_th
#print axioms EP.Flag.span_f
