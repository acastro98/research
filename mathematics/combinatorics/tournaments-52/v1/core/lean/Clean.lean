import ShortCycle
set_option autoImplicit false
namespace EP
theorem quiet_clean {V : Type} [G : Game V] {p : V} (h : Base V) (q : Quiet p) : Clean p :=
  Alternate.quiet_clean h q
end EP
#print axioms EP.quiet_clean
