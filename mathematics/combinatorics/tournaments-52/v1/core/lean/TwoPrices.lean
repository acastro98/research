import Column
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

namespace Instance
variable (D : Instance) {m z i j k p u : Nat}

def inside (L U : Slot → Int) :=
  ∀ k ∈ groups, ∀ v ∈ positions k, L v ≤ D.values v ∧ D.values v ≤ U v

def margin (y : Mass) (L U : Slot → Int) (P : Int → Int) :=
  tot groups (allowance D.d y L U P D.mass) - tot eqs (fun r => y r * D.rhs r)

theorem endpoints (y : Mass) (L U : Slot → Int) (P Q : Int → Int) (ok : D.inside L U) :
    let a := D.margin y L U P
    let b := D.margin y L U Q
    0 ≤ a ∧ 0 ≤ b ∧ ∀ k ∈ groups, ∀ v ∈ positions k,
      let x := priced D.d y v - P k
      let z := Q k - priced D.d y v
      (x*(U v-L v) > a → 0 < x ∧ U v - a/x ≤ D.values v) ∧
      (z*(U v-L v) > b → 0 < z ∧ D.values v ≤ L v + b/z) := by
  dsimp only
  have E := fun B => D.exactPrice y L U B (fun k hk v hv => (ok k hk v hv).1)
                                         (fun k hk v hv => (ok k hk v hv).2)
  have pa : 0 ≤ D.margin y L U P := (E P).1
  have pb : 0 ≤ D.margin y L U Q := (E Q).1
  refine ⟨pa,pb,?_⟩
  intro k hk v hv
  have h := ok k hk v hv
  have ge : 0 ≤ U v-L v := by omega
  have pos (x g : Int) (r : 0 ≤ g) (f : x*(U v-L v)>g) : 0 < x := by
    apply Classical.byContradiction
    intro w
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by omega) ge
    omega
  constructor
  · intro test
    have p := pos _ _ pa test
    exact ⟨p,Price.lower p ((E P).2 k hk v hv)⟩
  · intro test
    have p := pos _ _ pb test
    have neg : priced D.d y v-Q k < 0 := by omega
    refine ⟨p,?_⟩
    rw [←Int.neg_sub]
    exact Price.upper neg ((E Q).2 k hk v hv)

theorem endpoint_sign (x l h : Int) (e : l ≤ h) :
    Price.box x l h = x * (if x < 0 then l else h) := by
  unfold Price.box
  by_cases q : x < 0
  · rw [if_pos q,Int.max_eq_left (Int.mul_le_mul_of_nonpos_left (by omega) e)]
  · rw [if_neg q,Int.max_eq_right (Int.mul_le_mul_of_nonneg_left e (by omega))]

theorem vacant (L U : Slot → Int) (P : Int → Int) (y : Mass) (k : Int)
    (m : D.mass k = 0) (a : ∀ v ∈ positions k, L v = 0 ∧ U v = 0) :
    allowance D.d y L U P D.mass k = 0 := by
  unfold allowance Price.cap
  rw [m,Int.mul_zero,Int.zero_add]
  rw [tot_congr (positions k) (g:=fun _ => 0) (by
    intro v hv
    simp [Price.box,(a v hv).1,(a v hv).2]),tot_zero]

theorem terminal (Y : Slot → Int) (exactValue : ∀ k ∈ groups, ∀ v ∈ positions k,
    Y v = D.values v) (r : Nat) (a : r ∈ eqs) :
    tot groups (fun k => tot (positions k) (fun v => entry D.d r v * Y v)) = D.rhs r := by
  rw [←D.equation r a]
  apply tot_congr
  intro k hk
  apply tot_congr
  intro v hv
  rw [exactValue k hk v hv]

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.endpoints
