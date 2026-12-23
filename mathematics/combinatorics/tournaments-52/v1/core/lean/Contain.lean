import Choose
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Sample
variable {U A : V → Prop} {a : V}

def ways (n m : Int) : Nat → Int
  | 0 => if m = 0 then 1 else 0
  | k+1 => m * ways (n-1) (m-1) k + (n-m) * ways (n-1) m k

theorem incidence (h : included A U) :
    wt U (fun i => I (A i)) = num A := by
  rw [wt_I]; exact num_congr (fun i => ⟨fun z => z.2, fun z => ⟨h i z,z⟩⟩)

theorem weighted_event (U A : V → Prop) (h : included A U) (x y : Int) :
    wt U (fun i => I (A i) * x + (1-I (A i)) * y) =
      num A * x + (num U-num A)*y := by
  rw [wt_add,wt_rmul,wt_rmul,wt_sub,incidence h,wt_const,Int.mul_one]

theorem event_present (k : Nat) (U A : V → Prop) (h : included A U) :
    chooseSum U (event A) k = ways (num U) (num A) k := by
  induction k generalizing U A with
  | zero =>
    rw [chooseSum,empty_event,ways]; simp [I]
  | succ k ih =>
    rw [chooseSum,ways,← weighted_event U A h]
    apply wt_congr
    intro i hi
    rw [plus_event,ih _ _ (include_minus h i),minus_mem hi,minus_num A]
    by_cases q : A i <;> simp [Ipos,Ineg,q]

theorem event_absent (k : Nat) (U A : V → Prop) (h : ¬included A U) :
    chooseSum U (event A) k = 0 := by
  have E := choose_congr (event A) (fun _ => 0) k U
    (by intro S sub _
        apply Ineg
        exact fun f => h (fun i e => sub _ (f i e)))
  have m := choose_mul 0 (fun _ => 1) k U
  simp only [Int.zero_mul] at m
  exact E.trans m

theorem event_sum (k : Nat) (U A : V → Prop) :
    chooseSum U (event A) k = ways (num U) (num A) k * event A U := by
  by_cases q : included A U
  · rw [event_present k U A q,event,Ipos q,Int.mul_one]
  · rw [event_absent k U A q,event,Ineg q,Int.mul_zero]

theorem nested (A : V → Prop) (k : Nat) :
    chooseSum whole (fun U => chooseSum U (event A) k) 7 =
      ways 7 (num A) k * ways 52 (num A) 7 := by
  rw [choose_congr (fun U => chooseSum U (event A) k) (fun U => ways 7 (num A) k * event A U)
    7 whole (by intro S _ h; dsimp only; rw [event_sum,h]; rfl)]
  rw [choose_mul,event_present 7 whole A (fun _ _ => .intro),
      show num (whole (V := V)) = 52 by simp [whole,num,I,constSum]]

end Sample
end EP
#print axioms EP.Sample.event_sum
#print axioms EP.Sample.nested
