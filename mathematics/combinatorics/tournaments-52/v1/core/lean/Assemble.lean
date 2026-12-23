import Margins
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Direct

def joined (P Q M : Matrix) : Matrix := fun i j =>
  if i=0 then decide (j≥6)
  else if j=0 then decide (i≤5)
  else if i≤5 then (if j≤5 then P (i-1) (j-1) else M (i-1) (j-6))
  else if j≤5 then !(M (j-1) (i-6)) else Q (i-6) (j-6)
def loss (P : Matrix) (i : Nat) := amount 5 (fun j => P j i)
def shapes (P Q : Matrix) := fill (loss P) 5 (fun j => 4-loss Q j)
def completeSet (P Q : Matrix) := (shapes P Q).map (joined P Q)

theorem at0 (P Q M : Matrix) : joined P Q M 0 0 = false := by simp [joined]
theorem toP (P Q M : Matrix) {i : Nat} (a : i<5) :
    joined P Q M 0 (i+1) = false ∧ joined P Q M (i+1) 0 = true := by
  simp [joined,show ¬i+1≥6 by omega,show i+1≤5 by omega]
theorem toQ (P Q M : Matrix) (i : Nat) :
    joined P Q M 0 (i+6) = true ∧ joined P Q M (i+6) 0 = false := by
  simp [joined]
theorem inP (P Q M : Matrix) {i j : Nat} (a : i<5) (b : j<5) :
    joined P Q M (i+1) (j+1) = P i j := by
  simp [joined,show i+1≤5 by omega,show j+1≤5 by omega]
theorem inQ (P Q M : Matrix) (i j : Nat) :
    joined P Q M (i+6) (j+6) = Q i j := by
  simp [joined]
theorem fromP (P Q M : Matrix) {i : Nat} (a : i<5) (j : Nat) :
    joined P Q M (i+1) (j+6) = M i j ∧
    joined P Q M (j+6) (i+1) = !(M i j) := by
  simp [joined,show i+1≤5 by omega]

theorem cut11 (f : Nat → Bool) : amount 11 f =
    unit (f 0) + amount 5 (fun i => f (i+1)) + amount 5 (fun i => f (i+6)) := by
  simp only [amount, show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide,
    show List.range 5 = [0,1,2,3,4] by decide, tot_cons,tot_nil,Int.add_zero,Int.add_assoc]

theorem flip5 (f : Nat → Bool) :
    amount 5 (fun i => !(f i)) = 5-amount 5 f := by
  have K := const (List.range 5) 1
  simp only [List.length_range,Int.mul_one] at K
  unfold amount
  rw [←show tot (List.range 5) (fun _ => 1) = 5 from K,←tot_sub]
  apply tot_congr
  intro i _
  dsimp only
  cases f i <;> decide

theorem margins (P Q M : Matrix)
    (reg : ∀ i, i<11 → amount 11 (fun j => joined P Q M j i) = 5) :
    ∃ B ∈ shapes P Q, ∀ i, i<5 → ∀ j, j<5 → B i j = M i j := by
  apply enough
  · intro i a
    have H := reg (i+1) (by omega)
    rw [cut11,(toP P Q M a).1,amount_eq 5 _ (fun j => P j i)
      (fun j b => inP P Q M b a),amount_eq 5 _ (fun j => !(M i j))
      (fun j _ => (fromP P Q M a j).2),flip5] at H
    rw [show unit (false=true) = 0 by decide] at H
    unfold loss; omega
  · intro j b
    have H := reg (j+6) (by omega)
    rw [cut11,(toQ P Q M j).1,amount_eq 5 _ (fun i => M i j)
      (fun i a => (fromP P Q M a j).1),amount_eq 5 _ (fun i => Q i j)
      (fun i _ => inQ P Q M i j)] at H
    rw [show unit (true=true) = 1 by decide] at H
    unfold loss; omega

end Audit
end EP
#print axioms EP.Audit.margins
