import Fractions
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

namespace Mask

-- Equation keys are eleven-bit masks, column keys are (family, mask).
abbrev Slot := Int × Nat
def groups : List Int := [0,1,2,3,4,5,6]
def level (k : Int) := words.filter (fun v => decide (weight v=k))
def eqs := level 1 ++ level 2 ++ level 3
def width (g : Int) := if g < 3 then g+1 else g
def positions (g : Int) := (level (width g)).map (Prod.mk g)

variable {a m : Nat} {k : Int}

theorem mem_level : m ∈ level k ↔ m ∈ words ∧ weight m=k := by
  simp [level]

theorem mem_eqs : m ∈ eqs ↔ m ∈ words ∧ (weight m=1 ∨ weight m=2 ∨ weight m=3) := by
  simp only [eqs,List.mem_append,mem_level]
  grind

theorem mem_pos {v : Slot} : v ∈ positions k ↔ v.1=k ∧ v.2 ∈ level (width k) := by
  cases v
  simp [positions,eq_comm]
  exact and_comm

theorem in_words {v : Slot} (h : v ∈ positions k) : v.2 ∈ words :=
  (mem_level.mp (mem_pos.mp h).2).1

theorem concat (L M : List α) (F : α → Int) :
    tot (L ++ M) F = tot L F + tot M F := by
  induction L with
  | nil => simp
  | cons a t ih => rw [List.cons_append,tot_cons,tot_cons,ih,Int.add_assoc]

theorem maps (L : List α) (f : α → β) (g : β → Int) :
    tot (L.map f) g = tot L (fun x => g (f x)) := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,tot_cons,ih]

theorem select (L : List α) (p : α → Prop) [DecidablePred p] (F : α → Int) :
    tot (L.filter (fun x => decide (p x))) F = tot L (fun x => I (p x) * F x) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    by_cases h : p a
    · simp [List.filter_cons,h,Ipos,ih]
    · simp [List.filter_cons,h,Ineg,ih]

theorem level_sum (k : Int) (F : Mass) :
    tot (level k) F = tot words (fun v => I (weight v=k)*F v) := by
  unfold level
  exact select words (fun v => weight v=k) F

theorem all_level (k : Int) (F : Mass) :
    tot (level k) F = band 0 top k F := by
  simp only [level_sum,band,inBand,empty,full,true_and]

theorem size_sum (M : Mass) (k : Int) :
    tot (level k) M = sizeCount M k := by
  rw [level_sum]
  unfold sizeCount sum
  apply tot_congr
  intro i _
  rw [Int.mul_comm]

theorem at_level (h : m ∈ words) (k : Int) (F : Mass) :
    tot (level k) (fun v => I (m=v)*F v) = I (weight m=k)*F m := by
  have nodup : (level k).Nodup := (show words.Nodup from List.nodup_range).filter _
  rw [single_tag (level k) nodup F m,mem_level,and_iff_right h]

theorem weighted (h : m ∈ words) (k : Int) (F : Mass) :
    tot (level k) (fun v => F v * (-I (v=m))) = -(I (weight m=k)*F m) := by
  have E : ∀ L : List Nat, tot L (fun v => F v * (-I (v=m))) =
        -tot L (fun v => I (m=v)*F v) := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [tot_cons,tot_cons,ih,eq_comm (a:=a) (b:=m),Int.mul_neg,Int.mul_comm (F a)]
      omega
  rw [E,at_level h]

theorem discount (m : Nat) (k : Int) (F : Mass) :
    tot (level k) (fun v => F v * I (sub v m)) = band 0 m k F := by
  rw [level_sum]
  unfold band
  apply tot_congr
  intro v _
  simp only [inBand,empty,true_and,Iand]
  rw [Int.mul_comm (F v),←Int.mul_assoc,Int.mul_comm (I (weight v=k))]

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.discount
