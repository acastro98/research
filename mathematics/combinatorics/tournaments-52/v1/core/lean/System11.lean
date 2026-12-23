import Code11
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

-- All sums over rows inspect exactly 0,...,2047. The support K is a single
-- mask in the same range. Depth d is 3 or 4 in scheduled calls.
abbrev Mass := Nat → Int

def sum (M : Mass) (p : Nat → Prop) := tot words (fun m => M m * I (p m))
def sizeCount (M : Mass) (k : Int) := sum M (fun m => weight m = k)

def excess (M : Mass) (d : Int) (i : Nat) :=
  sum M (fun m => d ≤ weight m ∧ has m i) - 20
def paired (s : State) (i j : Nat) :=
  cnt cols (fun k => mat s k i ∧ mat s k j)
def joined3 (s : State) (i j k : Nat) :=
  cnt cols (fun l => (mat s l i ∧ mat s l j) ∧ mat s l k)
def extra (s : State) (M : Mass) (d : Int) (i j : Nat) :=
  sum M (fun m => d ≤ weight m ∧ has m i ∧ has m j) + paired s i j - 12
def slack (s : State) (M : Mass) (i j k : Nat) :=
  joined3 s i j k + sum M (fun m => (has m i ∧ has m j) ∧ has m k) - 5

structure System11 (s : State) (d r c a b : Int) (K : Nat) (M : Mass) : Prop where
  domain : ∀ m ∈ words, 0 ≤ M m ∧ M m ≤ 39
  count : tot words M = 39 - r
  three : sizeCount M 3 = c
  four : sizeCount M 4 = a
  five : sizeCount M 5 = b
  range : ∀ m ∈ words, 0 < M m → 3 ≤ weight m ∧ weight m ≤ 6
  legal : ∀ m ∈ words, 0 < M m → ∀ i ∈ cols, ∃ k ∈ cols, mat s k i ∧ ¬ has m k
  unions : ∀ m ∈ words, 0 < M m → ∀ n ∈ words, 0 < M n →
    ∃ k ∈ cols, ¬ has m k ∧ ¬ has n k
  support : ∀ i ∈ cols, 0 ≤ excess M d i ∧ (has K i ↔ 0 < excess M d i)
  pairs : ∀ i ∈ cols, ∀ j ∈ cols, i ≠ j →
    0 ≤ extra s M d i j ∧ (0 < extra s M d i j → has K i)
  triples : ∀ i ∈ cols, ∀ j ∈ cols, ∀ k ∈ cols, i ≠ j → k ≠ i → k ≠ j →
    0 ≤ slack s M i j k
  short : ∀ m ∈ words, 0 < M m → d ≤ weight m → weight m < 6 →
    ∀ i ∈ cols, has m i → has K i
  reduced : d = 4 → ∀ m ∈ words, 0 < M m → weight m = 3 →
    weight (K ||| m) ≤ if 14-6*r-3*c-2*a-b = 10 then 7 else 9

def noWeights (T : List State) : Prop :=
  ∀ s ∈ T.filter eligible, ∀ d r c a b h, scheduled d r c a b h →
  ∀ K ∈ words, weight K = h → ∀ M : Mass, ¬System11 s d r c a b K M

end Mask

end
end Audit
end EP
#print EP.Audit.Mask.noWeights
