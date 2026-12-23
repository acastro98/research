import Contain
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Sample
variable {U A : V → Prop} {a : V}


def weight : Int → Nat → Int
  | 1, 1 => 14416043040000
  | 1, 2 => -7352181950400
  | 1, 3 => 2500742160000
  | 1, 4 => -638210238750
  | 1, 5 => 130357836000
  | 1, 6 => -22198617000
  | 1, 7 => 3241702800
  | 2, 2 => -288320860800
  | 2, 3 => 98068320000
  | 2, 4 => -25027852500
  | 2, 5 => 5112072000
  | 2, 6 => -870534000
  | 2, 7 => 127125600
  | 3, 3 => 5884099200
  | 3, 4 => -1501671150
  | 3, 5 => 306724320
  | 3, 6 => -52232040
  | 3, 7 => 7627536
  | 4, 4 => -122585400
  | 4, 5 => 25038720
  | 4, 6 => -4263840
  | 4, 7 => 622656
  | _, _ => 0
def scaleRow : Int → Int
  | 1 => 82344437844480000
  | 2 => 3229193640960000
  | 3 => 193751618457600
  | 4 => 15816458649600
  | _ => 0
def ranks : List Nat := [0,1,2,3,4,5,6,7]

def factor (r n : Int) := tot ranks (fun k => weight r k * (ways 7 n k * ways 52 n 7))

set_option maxHeartbeats 2000000
theorem constants_1 (n : Int) (lo : 1 ≤ n) (hi : n ≤ 7) :
    factor 1 n = scaleRow 1 := by
  have E : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem constants_2 (n : Int) (lo : 2 ≤ n) (hi : n ≤ 7) :
    factor 2 n = scaleRow 2 := by
  have E : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem constants_3 (n : Int) (lo : 3 ≤ n) (hi : n ≤ 7) :
    factor 3 n = scaleRow 3 := by
  have E : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl <;> decide

theorem constants_4 (n : Int) (lo : 4 ≤ n) (hi : n ≤ 7) :
    factor 4 n = scaleRow 4 := by
  have E : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases E with rfl|rfl|rfl|rfl <;> decide

theorem scale (r n : Int) (lr : 1 ≤ r) (ur : r ≤ 4) (lo : r ≤ n) (hi : n ≤ 7) :
    factor r n = scaleRow r ∧ 0 < scaleRow r := by
  have h : r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨constants_1 n lo hi,by decide⟩
  · exact ⟨constants_2 n lo hi,by decide⟩
  · exact ⟨constants_3 n lo hi,by decide⟩
  · exact ⟨constants_4 n lo hi,by decide⟩

end Sample
end EP
#print axioms EP.Sample.scale
