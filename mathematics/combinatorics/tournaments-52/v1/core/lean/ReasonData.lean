import Bound53
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Audit.Mask
open EP.Flag EP.Direct EP.Audit.Mask.Instance
variable {D : Instance} {R : Task11} {B : Box11}
variable {i p m u : Nat} {k : Int} {v : Slot}

-- The following quantities use task parameters and current integer intervals only.
def rowId (u : Nat) : Slot := (weight u,u)
def inLevel (u : Nat) (k : Int) := u ∈ words ∧ weight u=k
def hitId (u : Nat) := u ∈ words ∧ 3 ≤ weight u ∧ weight u ≤ 6
def Box11.low (B : Box11) (u : Nat) := B.l (weight u-1,u)
def Box11.high (B : Box11) (u : Nat) := B.h (weight u-1,u)
def Box11.small (B : Box11) (d : Int) (u : Nat) :=
  if d ≤ weight u ∧ weight u ≤ 5 then max 0 (B.l (rowId u)) else 0

namespace Task11
variable (R : Task11)
def rem := R.d-3
def numOrd := 39-R.r-R.rem
def sixN := 39-R.r-R.c-R.a-R.b
def mass (k : Int) :=
  if k=0 then R.jSum else
  if k=1 then 15*R.sixN+10*R.b+6*R.a+3*(R.c-R.rem)-550 else
  if k=2 then 20*R.sixN+10*R.b+4*R.a+R.c-715 else R.mSum k
def cnum (u : Nat) := incidence cols (fun _ => 1) (wins R.s) u
def rhs (u : Nat) := (if weight u=1 then 25 else if weight u=2 then 12 else 5)-R.cnum u
def free (B : Box11) := 3*(R.c-R.rem)+2*R.a+R.b-budget (B.small R.d)
def cap (B : Box11) (p i : Nat) :=
  2+R.cnum p+10*B.h (0,i)-fee (B.small R.d) i+load (B.small R.d) p+R.rem
def tryMin (B : Box11) (u p : Nat) :=
  max (B.low p) ((max 0 (R.cnum p-3+load (B.small R.d) p+
    I (sub p u)*delta (weight u)-R.rem)+3)/4)
def tryCosts (B : Box11) (u i : Nat) :=
  let L := B.small R.d
  (∀ p ∈ words, inBand i top 2 p →
    R.tryMin B u p ≤ B.high p ∧
    4*R.tryMin B u p+fee L i+Instance.debit (weight u) ≤
      2+R.cnum p+10*B.h (0,i)+load L p+I (sub p u)*delta (weight u)+R.rem) ∧
  load L i+delta (weight u)+band i top 2 (R.tryMin B u) ≤ 5*B.h (0,i)
def countAt (k : Int) (f : Mass) (u : Nat) :=
  band 0 u k (fun z => (if k=1 then 25 else if k=2 then 12 else 5)-R.cnum z+f z)
def roomAt (B : Box11) (u : Nat) :=
  R.numOrd-(5-R.cnum u)+R.rem*B.h (3,u)-R.countAt 1 B.low u+R.countAt 2 B.high u
def cubeAt (B : Box11) (u : Nat) :=
  let y := complement u
  max 0 (4*R.numOrd+R.rem-3*R.countAt 1 B.low y+
    2*R.countAt 2 B.high y-R.countAt 3 B.low y)/4
def margin (B : Box11) (y : Mass) (P : Int → Int) :=
  tot groups (allowance R.d y B.l B.h P R.mass) - tot eqs (fun r => y r * R.rhs r)
end Task11

-- syntactic conclusions
inductive Fact
  | le (a b : Int)
  | floor (v : Slot) (a : Int)
  | ceil (v : Slot) (b : Int)

def Fact.holds (Y : Slot → Int) : Fact → Prop
  | .le a b => a ≤ b
  | .floor v a => a ≤ Y v
  | .ceil v b => Y v ≤ b

theorem validFirst (a : inLevel i 1) : valid (0,i) :=
  ⟨0,by decide,mem_pos.mpr ⟨rfl,mem_level.mpr a⟩⟩
theorem validNext (a : inLevel p 2) : valid (1,p) :=
  ⟨1,by decide,mem_pos.mpr ⟨rfl,mem_level.mpr a⟩⟩
theorem validThird (a : inLevel u 3) : valid (2,u) :=
  ⟨2,by decide,mem_pos.mpr ⟨rfl,mem_level.mpr a⟩⟩
theorem validHit (a : hitId m) : valid (rowId m) := by
  obtain ⟨w,l,h⟩ := a
  exact ⟨weight m,by simp [groups];omega,mem_pos.mpr ⟨rfl,mem_level.mpr
    ⟨w, by rw [width,if_neg (by omega)];rfl⟩⟩⟩

theorem hitValue (D : Instance) (a : hitId u) : D.values (rowId u) = D.M u := by
  obtain ⟨_,l,_⟩ := a
  simp only [values,rowId,if_neg (show weight u ≠ 0 by omega),
    if_neg (show weight u ≠ 1 by omega),if_neg (show weight u ≠ 2 by omega)]

theorem ordinaryBounds (b : Contains B D.values) :
    D.below (B.small D.d) := by
  intro u w
  unfold Box11.small
  split
  · next h =>
      have hit : hitId u := ⟨w, by have := D.mode;omega, by omega⟩
      have atU := b _ (validHit hit)
      rw [hitValue D hit] at atU
      rw [mu,Ipos h.1,Int.mul_one]
      have := D.lo w
      omega
  · have := D.mu_le w; omega

theorem taskRanges (b : Contains B D.values) : D.Ranges B.low B.high := by
  constructor
  · intro j w a
    unfold Box11.low
    rw [a]
    exact (b _ (validFirst ⟨w,a⟩)).1
  · intro j w a
    unfold Box11.high
    rw [a]
    exact (b _ (validNext ⟨w,a⟩)).2
  · intro j w a
    unfold Box11.low
    rw [a]
    exact (b _ (validThird ⟨w,a⟩)).1

theorem taskInside (b : Contains B D.values) : D.inside B.l B.h :=
  fun k hk v hv => b v ⟨k,hk,hv⟩
theorem massEq (D : Instance) : D.task.mass = D.mass := rfl
theorem marginEq (D : Instance) (B : Box11) (y : Mass) (P : Int → Int) :
    D.task.margin B y P = D.margin y B.l B.h P := rfl

end EP.Audit.Mask
end
#print axioms EP.Audit.Mask.ordinaryBounds
#print axioms EP.Audit.Mask.taskRanges
