import ReasonNarrow
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Audit.Mask
open EP.Flag EP.Direct EP.Audit.Mask.Instance
variable {D : Instance} {R : Task11} {B : Box11}
variable {i p m u : Nat} {k : Int} {v : Slot}

def Wider (W B : Box11) :=
  ∀ v, valid v → W.l v ≤ B.l v ∧ B.h v ≤ W.h v

-- A witness for a bound can use a previous box. This accommodates
-- in-place loops performing many cuts at the same old totals.
inductive Reason (R : Task11) (B : Box11) (f : Fact) : Prop
  | localStep (W : Box11) (old : Wider W B) (rule : LocalRule R W f)
  | lineStep (W : Box11) (old : Wider W B) (T : List Slot) (v : Slot) (k l h : Int)
      (row : RowRule R W T v k l h) (rule : ColumnRule W T v k l h f)
  | moneyStep (W : Box11) (old : Wider W B) (rule : MoneyRule R W f)

inductive Arithmetic (R : Task11) : Box11 → Prop
  | empty {B : Box11} (v : Slot) (validSlot : valid v) (bad : B.h v < B.l v) :
      Arithmetic R B
  | fail {B : Box11} (a b : Int) (why : Reason R B (.le a b)) (bad : b < a) :
      Arithmetic R B
  | fixed {B : Box11} (all : ∀ v, valid v → B.l v = B.h v)
      (r : Nat) (eq : r ∈ eqs)
      (bad : tot groups (fun k => tot (positions k)
            (fun v => entry R.d r v * B.l v)) ≠ R.rhs r) : Arithmetic R B
  | lower {B : Box11} (v : Slot) (a : Int) (why : Reason R B (.floor v a))
      (next : Arithmetic R (rightBox B v (a-1))) : Arithmetic R B
  | upper {B : Box11} (v : Slot) (a : Int) (why : Reason R B (.ceil v a))
      (next : Arithmetic R (leftBox B v a)) : Arithmetic R B
  | split {B : Box11} (v : Slot) (k : Int)
      (left : Arithmetic R (leftBox B v k)) (right : Arithmetic R (rightBox B v k)) :
      Arithmetic R B

theorem widen {W : Box11} {Y : Slot → Int} (b : Contains B Y) (w : Wider W B) :
    Contains W Y := by
  intro v hv
  have := b v hv
  have := w v hv
  omega

theorem reason_ok {f : Fact} {Y : Slot → Int} (r : Reason R B f)
    (s : R.feasible Y) (b : Contains B Y) : Fact.holds Y f := by
  obtain ⟨D,rfl,rfl⟩ := s
  cases r with
  | localStep W old rule => exact local_ok (widen b old) rule
  | lineStep W old T v k l h row rule => exact narrow_ok (widen b old) row rule
  | moneyStep W old rule => exact money_ok (widen b old) rule

theorem arithmetic_ok (q : Arithmetic R B) : Refuted R.feasible B := by
  induction q with
  | empty v h bad =>
    apply Refuted.impossible
    intro Y _ b
    have := b v h
    omega
  | fail a c why bad =>
    apply Refuted.impossible
    intro Y s b
    have : a ≤ c := reason_ok why s b
    omega
  | @fixed B all r eq bad =>
    apply Refuted.impossible
    intro Y s b
    obtain ⟨D,rfl,rfl⟩ := s
    apply bad
    apply D.terminal B.l _ r eq
    intro g hg v hv
    have val : valid v := ⟨g,hg,hv⟩
    have := all v val
    have := b v val
    omega
  | @lower B v a why _ ih =>
    refine Refuted.update ?_ ih
    intro Y s b u hu
    have bd : a ≤ Y v := reason_ok why s b
    have := b u hu
    by_cases h : u=v
    · subst u; simp only [rightBox,if_true];omega
    · simp [rightBox,h];exact this
  | @upper B v a why _ ih =>
    refine Refuted.update ?_ ih
    intro Y s b u hu
    have bd : Y v ≤ a := reason_ok why s b
    have := b u hu
    by_cases h : u=v
    · subst u; simp only [leftBox,if_true];omega
    · simp [leftBox,h];exact this
  | split v k _ _ left right => exact Refuted.split v k left right

end EP.Audit.Mask
end
#print axioms EP.Audit.Mask.arithmetic_ok
#print EP.Audit.Mask.Arithmetic
