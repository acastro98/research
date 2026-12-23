import RowCode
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

variable {q : Grid α}

theorem balance (p : q.Pattern) :
    q.sumLoss 3 = 14-6*q.blank-3*q.shape 3-2*q.shape 4-q.shape 5 := by
  have E (i : α) : q.loss 3 i = cnt q.rows (fun w => q.hit w i)-20 := by
    unfold Grid.loss Grid.rate cnt
    congr 1
    apply tot_congr
    intro w h
    dsimp only
    rw [and_iff_right (p.lengths w h).1]
  have F : tot q.rows (q.len) = (6: Int)*q.rows.length - 3*q.shape 3-2*q.shape 4-q.shape 5 := by
    rw [← count_one q.rows]
    unfold Grid.shape cnt
    rw [← tot_mul,← tot_mul,← tot_mul,← tot_sub,← tot_sub,← tot_sub]
    apply tot_congr
    intro w h
    have := p.lengths w h
    by_cases h3 : q.len w = 3
    · simp [I,h3]
    by_cases h4 : q.len w = 4
    · simp [I,h4]
    by_cases h5 : q.len w = 5
    · simp [I,h5]
    simp only [Ineg h3,Ineg h4,Ineg h5]
    omega
  have C : tot q.pts (fun _ => 20) = 220 := by
    have e := tot_mul q.pts 20 (fun _ => 1)
    simp only [Int.mul_one,count_one,p.size] at e
    exact e
  unfold Grid.sumLoss
  rw [tot_congr q.pts (g := fun i => cnt q.rows (fun w => q.hit w i)-20) (fun i _ => E i),tot_sub,C]
  unfold cnt
  rw [tot_swap]
  unfold Grid.len cnt at F
  rw [F]
  unfold Grid.blank
  omega

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.balance
