import ReadBook
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Direct

def amount (n : Nat) (f : Nat → Bool) := tot (List.range n) (fun i => unit (f i))
def debit (f : Nat → Bool) (C : Nat → Int) (j : Nat) := C j-unit (f j)
def spare (n : Nat) (C : Nat → Int) :=
  (List.range 5).all fun j => decide (0 ≤ C j ∧ C j ≤ n)
def fill (R : Nat → Int) : Nat → (Nat → Int) → List Matrix
  | 0, _ => [fun _ _ => false]
  | n+1, C => (choices 5).flatMap fun f =>
      if amount 5 f == R n && spare n (debit f C) then
        (fill R n (debit f C)).map fun M => (fun i => if i=n then f else M i)
      else []

theorem total_append {α : Type} (L M : List α) (F : α → Int) :
    tot (L ++ M) F = tot L F + tot M F := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.cons_append,tot_cons,ih,Int.add_assoc]

theorem amount_succ (n : Nat) (f : Nat → Bool) :
    amount (n+1) f = amount n f + unit (f n) := by
  simp only [amount,List.range_succ,total_append,tot_cons,tot_nil,Int.add_zero]

theorem amount_bound (n : Nat) (f : Nat → Bool) :
    0 ≤ amount n f ∧ amount n f ≤ n := by
  induction n with
  | zero => simp [amount]
  | succ n ih =>
    rw [amount_succ]
    unfold unit
    split <;> omega
theorem amount_eq (n : Nat) (f g : Nat → Bool) (h : ∀ i, i<n → f i = g i) :
    amount n f = amount n g := by
  apply tot_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem enough (n : Nat) (R C : Nat → Int) (B : Matrix)
    (row : ∀ i, i<n → amount 5 (B i) = R i)
    (col : ∀ j, j<5 → amount n (fun i => B i j) = C j) :
    ∃ Q ∈ fill R n C, ∀ i, i<n → ∀ j, j<5 → Q i j = B i j := by
  induction n generalizing C with
  | zero => exact ⟨_,.head _,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨f,hf,eq⟩ := choices_all 5 (fun j => B n j)
    have E (j : Nat) (b : j<5) : f j = B n j := Bool.eq_iff_iff.mpr (eq j b)
    have D (j : Nat) (b : j<5) : amount n (fun i => B i j) = debit f C j := by
      rw [debit,E j b,←col j b,amount_succ]
      simp
    have H : spare n (debit f C) = true := by
      simp only [spare,List.all_eq_true,List.mem_range,decide_eq_true_eq]
      intro j a; rw [←D j a]; apply amount_bound
    obtain ⟨A,hA,U⟩ := ih (debit f C) (fun i a => row i (by omega)) D
    refine ⟨fun i => if i=n then f else A i,List.mem_flatMap.mpr ⟨f,hf,?_⟩,?_⟩
    · have r := (amount_eq _ _ _ E).trans (row n (by omega))
      simp only [r,beq_self_eq_true,H,Bool.true_and,if_true]
      exact List.mem_map.mpr ⟨A,hA,rfl⟩
    · intro i a j b
      by_cases q : i=n
      · subst i; simp [E j b]
      · simp [q,U i (by omega) j b]

end Audit
end EP
#print axioms EP.Audit.enough
