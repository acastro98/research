import ReadEleven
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

def cols := List.range 11
def words := List.range 2048

def pack : Nat → (Nat → Prop) → Nat
  | 0, _ => 0
  | n+1, p => (if p 0 then 1 else 0)+2*(pack n (fun i => p (i+1)))

def has (m i : Nat) := m.testBit i = true
def weight (m : Nat) := cnt cols (has m)

theorem bound (n : Nat) (p : Nat → Prop) : pack n p < 2 ^ n := by
  induction n generalizing p with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.pow_succ]
    have := ih (fun i => p (i+1))
    split <;> omega
theorem unpack (n : Nat) (p : Nat → Prop) (i : Nat) (hi : i<n) :
    has (pack n p) i ↔ p i := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [has,pack,Nat.testBit_zero,decide_eq_true_eq]
      split <;> simp_all <;> omega
    | succ i =>
      specialize ih (fun k => p (k+1)) i (by omega)
      have e : pack (n+1) p / 2 = pack n (fun k => p (k+1)) := by
        rw [pack];split <;> omega
      rw [has,Nat.testBit_succ,e]
      exact ih

theorem member (p : Nat → Prop) : pack 11 p ∈ words :=
  List.mem_range.mpr (show _ < 2^11 from bound _ _)
theorem correct (p : Nat → Prop) {i : Nat} (h : i ∈ cols) :
    has (pack 11 p) i ↔ p i := unpack _ p i (List.mem_range.mp h)

theorem union (a b k : Nat) : has (a ||| b) k ↔ has a k ∨ has b k := by
  simp [has,Nat.testBit_or]
theorem count_max (L : List α) (P : α → Prop) :
    cnt L P ≤ (L.length : Int) := by
  induction L with
  | nil => simp [cnt]
  | cons a t ih =>
    unfold cnt at *
    rw [tot_cons,List.length_cons,Int.natCast_succ]
    by_cases h : P a
    · rw [Ipos h];omega
    · rw [Ineg h];omega

theorem count_one (L : List α) : tot L (fun _ => 1) = (L.length : Int) := by
  induction L with
  | nil => simp
  | cons a t ih => rw [tot_cons,ih,List.length_cons,Int.natCast_succ];omega

def copiesOf (L : List α) (encode : α → Nat) (m : Nat) :=
  cnt L (fun w => encode w = m)
theorem sum_copies (L : List α) (tag : α → Nat) (all : ∀ w ∈ L, tag w ∈ words)
    (f : Nat → Int) :
    tot words (fun m => copiesOf L tag m * f m) = tot L (fun w => f (tag w)) := by
  simp only [copiesOf,cnt,← tot_rmul]
  rw [tot_swap]
  apply tot_congr
  intro i hi
  rw [single_tag words List.nodup_range f (tag i), Ipos (all _ hi),Int.one_mul]

theorem present {L : List α} {tag : α → Nat} {m : Nat}
    (b : 0 < copiesOf L tag m) : ∃ w ∈ L, tag w = m := by
  apply Classical.byContradiction
  intro a
  unfold copiesOf cnt at b
  rw [tot_congr L (g := fun _ => 0) (fun w h => Ineg (fun e => a ⟨w,h,e⟩)),tot_zero] at b
  omega

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.sum_copies
