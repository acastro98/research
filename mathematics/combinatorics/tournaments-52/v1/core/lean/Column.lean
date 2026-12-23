import DataRows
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

def dot (d : Int) (y : Mass) (v : Slot) := tot eqs (fun r => y r * entry d r v)
def priced (d : Int) (y : Mass) (v : Slot) :=
  if v.1 < 3 then -y v.2 else
  if d ≤ v.1 then band 0 v.2 1 y + band 0 v.2 2 y + band 0 v.2 3 y
  else band 0 v.2 3 y

theorem slack_column {v : Slot} {d : Int} (y : Mass)
    (h : v.2 ∈ eqs) (a : v.1 < 3) : dot d y v = priced d y v := by
  obtain ⟨hm,u⟩ := mem_eqs.mp h
  simp only [dot,priced,entry,a,if_true,eqs,concat,weighted hm]
  rcases u with e|e|e <;> simp [e,I]

theorem hit_column {v : Slot} {d : Int} (y : Mass)
    (a : ¬v.1 < 3) : dot d y v = priced d y v := by
  simp only [dot,priced,entry,a,if_false,eqs,concat]
  by_cases q : d ≤ v.1
  · simp only [q,true_or,if_true,discount]
  have F (k : Int) :
      tot (level k) (fun r => y r * if d≤v.1 ∨ weight r=3 then I (sub r v.2) else 0) =
      tot (level k) (fun r => y r * if k=3 then I (sub r v.2) else 0) := by
    apply tot_congr
    intro m hm
    simp only [q,false_or,(mem_level.mp hm).2]
  rw [F 1,F 2,F 3]
  simp [q,tot_zero,discount]

theorem same_column {k d : Int} {v : Slot} (y : Mass)
    (h : k ∈ groups) (e : v ∈ positions k) : dot d y v = priced d y v := by
  by_cases a : v.1 < 3
  · apply slack_column y _ a
    obtain ⟨q,g⟩ := mem_pos.mp e
    obtain ⟨m,l⟩ := mem_level.mp g
    apply mem_eqs.mpr
    refine ⟨m,?_⟩
    rw [width] at l
    simp [groups] at h
    have := show k < 3 by omega
    rw [if_pos this] at l
    omega
  · exact hit_column y a

def allowance (d : Int) (y : Mass) (L U : Slot → Int) (P : Int → Int)
    (mass : Int → Int) (k : Int) :=
  Price.cap (positions k) (priced d y) L U (mass k) (P k)

theorem weighted_eq (y : Mass) :
    tot eqs (fun r => y r * D.rhs r) =
      tot groups (fun k => tot (positions k) (fun v => priced D.d y v * D.values v)) := by
  rw [Price.reweight eqs groups positions (entry D.d) D.rhs y D.values D.equation]
  apply tot_congr
  intro k hk
  apply tot_congr
  intro v hv
  rw [←same_column (d:=D.d) y hk hv]
  rfl

theorem exactPrice (y : Mass) (L U : Slot → Int) (P : Int → Int)
    (lo : ∀ k ∈ groups, ∀ v ∈ positions k, L v ≤ D.values v)
    (hi : ∀ k ∈ groups, ∀ v ∈ positions k, D.values v ≤ U v) :
    let margin := tot groups (allowance D.d y L U P D.mass) - tot eqs (fun r => y r * D.rhs r)
    0 ≤ margin ∧ ∀ k ∈ groups, ∀ v ∈ positions k,
      let a := priced D.d y v - P k
      Price.box a (L v) (U v) - a*D.values v ≤ margin := by
  dsimp only
  rw [D.weighted_eq y]
  let w := priced D.d y
  let value := fun k => tot (positions k) (fun v => w v * D.values v)
  have bound (k : Int) (hk : k ∈ groups) :
      value k ≤ allowance D.d y L U P D.mass k ∧
        ∀ v ∈ positions k, Price.box (w v-P k) (L v) (U v) - (w v-P k)*D.values v ≤
          allowance D.d y L U P D.mass k - value k := by
    have H : ∀ v ∈ positions k, (w v - P k)*D.values v ≤ Price.box (w v-P k) (L v) (U v) :=
      fun v hv => Price.boxBound _ (lo k hk v hv) (hi k hk v hv)
    have E : tot (positions k) (fun v => (w v-P k)*D.values v) =
        value k - P k*D.mass k := by
      simp only [Int.sub_mul,tot_sub,tot_mul,D.row_mass k hk,value]
    have Q := tot_mono _ H
    rw [E] at Q
    unfold allowance Price.cap
    change value k ≤ P k * D.mass k + tot (positions k) (fun v => Price.box (w v - P k) (L v) (U v)) ∧ _
    constructor
    · omega
    · intro v hv
      have B := single_loss _ H hv
      rw [E] at B
      change _ ≤ P k*D.mass k + tot (positions k) (fun v => Price.box (w v-P k) (L v) (U v)) - value k
      omega
  have B := fun k hk => (bound k hk).1
  exact ⟨Int.sub_nonneg.mpr (tot_mono groups B),
    fun k hk v hv => Int.le_trans ((bound k hk).2 v hv) (single_loss groups B hk)⟩

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.exactPrice
