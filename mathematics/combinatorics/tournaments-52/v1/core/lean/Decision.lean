import SevenCheck
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}
variable {V : Type} [G : Game V]


theorem exclude {m : Int} {lab : V → Prop} (s : S4 V) (r : Assigned m lab) (t : test m) :
    False := by
  obtain ⟨p,h,cert⟩ := t
  refine sevens (fun U => F1 p G.beats (pickList U)) (fun U => F2 p m G.beats (pickList U))
    (fun U => F3 p G.beats (pickList U)) (fun U => F4 p G.beats (pickList U))
    (rooted1 p) (rooted2 p m) (rooted3 p) (rooted4 p) ?_ ?_ ?_ ?_ ?_
  · dsimp only; rw [whole_list]; exact one_nn r h
  · dsimp only; rw [whole_list]; exact two_nn r h
  · dsimp only; rw [whole_list]; exact three_nn s r h
  · dsimp only; rw [whole_list]; exact four_nn s p
  · intro H sz
    rw [lift_seven, lift_seven, lift_seven, lift_seven]
    exact cert V (pickList H) G.beats (unique_pick _)
      (by have := size_pick H; omega) (fun _ _ _ _ a => rev a) (fun _ _ _ _ ne => G.total ne)

end Flag

-- The three external statements refer only to an eleven-point orientation
-- with at most 39 rows, bounded integer signs, and seven-player orientations.
theorem reduction52 {V : Type} [G : Game V]
    (rows : Direct.finiteTests) (cap : Flag.test 4) (special : Flag.test 26) : ¬S4 V := by
  intro s
  rcases cases52 s with a|a|a
  · exact Direct.from_tests rows s a
  · exact Flag.exclude s (Flag.from_small a) cap
  · obtain ⟨_,r⟩ := Flag.from_large a
    exact Flag.exclude s r special

end EP
#check EP.reduction52
#print EP.Flag.test
#print EP.Flag.SevenCheck
#print axioms EP.Flag.exclude
#print axioms EP.reduction52
