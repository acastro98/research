import ReasonLines
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Audit.Mask
open EP.Flag EP.Direct EP.Audit.Mask.Instance
variable {D : Instance} {R : Task11} {B : Box11}
variable {i p m u : Nat} {k : Int} {v : Slot}

inductive ColumnRule (B : Box11) (T : List Slot) (v : Slot) (k low high : Int) :
    Fact → Prop
  | short (nz : k ≠ 0) : ColumnRule B T v k low high (.le low (tot T B.h))
  | lift (nz : k ≠ 0) :
      ColumnRule B T v k low high (.floor v ((max 0 (tot T B.l-high)+k-1)/k))
  | limit (nz : k ≠ 0) :
      ColumnRule B T v k low high (.ceil v ((tot T B.h-low)/k))
  | below : ColumnRule B T v k low high (.le (low+k*B.l v) (tot T B.h))
  | above : ColumnRule B T v k low high (.le (tot T B.l) (high+k*B.h v))
  | up (w : Slot) (hw : w ∈ T) :
      ColumnRule B T v k low high (.floor w (low+k*B.l v-(tot T B.h-B.h w)))
  | down (w : Slot) (hw : w ∈ T) :
      ColumnRule B T v k low high (.ceil w (high+k*B.h v-(tot T B.l-B.l w)))

theorem narrow_ok {T : List Slot} {low high : Int} {f : Fact} (b : Contains B D.values)
    (r : RowRule D.task B T v k low high) (q : ColumnRule B T v k low high f) :
    Fact.holds D.values f := by
  obtain ⟨step,ok,items,nn,a,c⟩ := row_ok b r
  have Bnd := fun t h => b t (items t h)
  have Up := line_update B.l B.h D.values T Bnd a c (b _ ok) step
  have Pivot := fun nz : k ≠ 0 =>
    line_pivot B.l B.h D.values T Bnd a c nn (step.resolve_left nz)
  cases q with
  | short nz => exact (Pivot nz).1
  | lift nz => exact (Pivot nz).2.1
  | limit nz => exact (Pivot nz).2.2
  | below => exact Up.2.1
  | above => exact Up.1
  | up w hw => exact (Up.2.2 _ hw).1
  | down w hw => exact (Up.2.2 _ hw).2

-- A price is any signed integer per family. No optimality hypothesis.
inductive MoneyRule (R : Task11) (B : Box11) : Fact → Prop
  | deficit (y : Mass) (P : Int → Int) : MoneyRule R B (.le 0 (R.margin B y P))
  | lift (y : Mass) (P : Int → Int) (g : Int) (hg : g ∈ groups) (v : Slot)
      (hv : v ∈ positions g)
      (test : (priced R.d y v-P g)*(B.h v-B.l v)>R.margin B y P) :
      MoneyRule R B (.floor v (B.h v-R.margin B y P/(priced R.d y v-P g)))
  | limit (y : Mass) (P : Int → Int) (g : Int) (hg : g ∈ groups) (v : Slot)
      (hv : v ∈ positions g)
      (test : (P g-priced R.d y v)*(B.h v-B.l v)>R.margin B y P) :
      MoneyRule R B (.ceil v (B.l v+R.margin B y P/(P g-priced R.d y v)))

theorem money_ok {f : Fact} (b : Contains B D.values)
    (r : MoneyRule D.task B f) : Fact.holds D.values f := by
  have ep := fun y P => D.endpoints y B.l B.h P P (taskInside b)
  cases r with
  | deficit y P => exact (ep y P).1
  | lift y P g hg v hv test => exact (((ep y P).2.2 g hg v hv).1 test).2
  | limit y P g hg v hv test => exact (((ep y P).2.2 g hg v hv).2 test).2

end EP.Audit.Mask
end
#print axioms EP.Audit.Mask.narrow_ok
#print axioms EP.Audit.Mask.money_ok
