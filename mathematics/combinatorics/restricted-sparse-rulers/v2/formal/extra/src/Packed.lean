import Foundation

/-! The 144-bit packed strict positivity test. Signed inputs are evaluated
at the base, then the bias is added to the whole integer. -/
namespace ER01.Packed

def H : ℕ := 2^143
def B : ℕ := 2^144

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => H + B * mask n

def bias : ℕ → ℤ
  | 0 => 0
  | n+1 => (H:ℤ)-1 + (B:ℤ) * bias n

def eval : List ℤ → ℤ
  | [] => 0
  | z::zs => z + (B:ℤ)*eval zs

def digits : List ℤ → ℕ
  | [] => 0
  | z::zs => (z + (H:ℤ) - 1).toNat + B * digits zs

def bounded (v : List ℤ) := ∀ z ∈ v, -(H:ℤ) < z ∧ z < H

lemma bias_total (v : List ℤ) (hv : bounded v) :
    (digits v:ℤ) = eval v + bias v.length := by
  induction v with
  | nil => simp [digits,eval,bias]
  | cons z zs ih =>
    have h := hv z (by simp)
    have t : bounded zs := fun k hk => hv k (by simp [hk])
    rw [digits,List.length_cons,bias,eval,Int.natCast_add,Int.natCast_mul,
        Int.toNat_of_nonneg (by omega),ih t]
    ring

lemma low_digit {x : ℕ} (h : x < B) (y : ℕ) :
    (x+B*y).testBit 143 = x.testBit 143 := by
  have E := Nat.testBit_mod_two_pow (x+B*y) 144 143
  change ((x+B*y)%B).testBit 143 = (true && (x+B*y).testBit 143) at E
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Bool.true_and] at E
  exact E.symm

lemma high_bits {x : ℕ} (h : x < B) (y i : ℕ) :
    (x+B*y).testBit (144+i) = y.testBit i := by
  rw [← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow]
  change ((x+B*y)/B).testBit i = _
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt h,zero_add]

lemma detect (v : List ℤ) (hv : bounded v)
    (ok : ∀ i, (mask v.length).testBit i = true → (digits v).testBit i = true) :
    ∀ z ∈ v, 0 < z := by
  induction v with
  | nil => simp
  | cons z zs ih =>
    have h := hv z (by simp)
    have t : bounded zs := fun k hk => hv k (by simp [hk])
    have b : B = H+H := by decide
    have hint : ((z + (H:ℤ) - 1).toNat : ℤ) = z + (H:ℤ) - 1 :=
      Int.toNat_of_nonneg (by omega)
    have d : (z + (H:ℤ) - 1).toNat < B := by omega
    have small : H < B := by decide
    rw [List.length_cons,mask,digits] at ok
    have p : 0 < z := by
      have g := ok 143 (by rw [low_digit small]; decide)
      rw [low_digit d] at g
      by_contra! hz
      have l : (z + (H:ℤ) - 1).toNat < 2^143 := by change _ < H; omega
      rw [Nat.testBit_to_div_mod,Nat.div_eq_of_lt l] at g
      exact (by decide : decide ((0:ℕ)%2 = 1) ≠ true) g
    have q := ih t (by
      intro i hi
      have r := ok (144+i) (by rwa [high_bits small])
      rwa [high_bits d] at r)
    simpa using And.intro p q

theorem packed_positive (v : List ℤ) (hv : bounded v)
    (ok : mask v.length &&& (eval v + bias v.length).toNat = mask v.length) :
    ∀ z ∈ v, 0 < z := by
  rw [← bias_total v hv,Int.toNat_natCast] at ok
  apply detect v hv
  intro i hi
  have h := congrArg (fun x : ℕ => x.testBit i) ok
  simpa only [Nat.testBit_and, hi, Bool.true_and] using h

end ER01.Packed
#print axioms ER01.Packed.bias_total
#print axioms ER01.Packed.packed_positive
