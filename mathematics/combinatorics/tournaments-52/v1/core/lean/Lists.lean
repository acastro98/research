import Intervals
import Price
import FlagTerms
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


namespace Direct

variable {α : Type}

def pickList (P : V → Prop) : List V := G.vs.filter (fun i => decide (P i))
def cnt (L : List α) (P : α → Prop) := tot L (fun x => I (P x))

theorem mem_pick {P : V → Prop} {x : V} : x ∈ pickList P ↔ P x := by
  simp [pickList,G.complete x]
theorem unique_pick (P : V → Prop) : (pickList P).Nodup := G.nodup.filter _

theorem tot_filter (L : List α) (P : α → Prop) (f : α → Int) :
    tot (L.filter (fun i => decide (P i))) f = tot L (fun i => I (P i) * f i) := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : P a <;> simp [h,ih,I]

theorem tot_pick (P : V → Prop) (f : V → Int) :
    tot (pickList P) f = wt P f := tot_filter _ _ _

theorem cnt_pick (P Q : V → Prop) :
    cnt (pickList P) Q = num (fun i => P i ∧ Q i) := by
  rw [cnt,tot_pick,wt_I]

theorem size_pick (P : V → Prop) :
    ((pickList P).length : Int) = num P := by
  have E (L : List V) : tot L (fun _ => 1) = (L.length : Int) := by
    induction L with
    | nil => rfl
    | cons a l ih => simp only [tot_cons,ih,List.length_cons,Int.natCast_succ]; omega
  rw [← E,tot_pick,wt_const,Int.mul_one]

end Direct
end EP
#print axioms EP.Direct.mem_pick
#print axioms EP.Direct.cnt_pick
#print axioms EP.Direct.size_pick
