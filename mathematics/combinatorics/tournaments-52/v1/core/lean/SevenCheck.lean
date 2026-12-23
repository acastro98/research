import Signs
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}
variable {V : Type} [G : Game V]


-- A sum over k different positions from the supplied list. Only the
-- initial seven points and the arcs between those points enter the test.
def trim (L : List α) (H : α → Prop) := L.filter (fun x => decide (H x))

def chooseOn (L : List α) (F : (α → Prop) → Int) : Nat → Int
  | 0 => F empty
  | k+1 => tot L (fun a => chooseOn (trim L (fun x => x ≠ a)) (fun U => F (plus U a)) k)

def onSeven (l : Int) (L : List α) (F : List α → Int) :=
  tot ranks (fun k => Sample.weight l k * chooseOn L (fun U => F (trim L U)) k)

def SevenCheck (m : Int) (p : Cert) : Prop :=
  ∀ (A : Type) (L : List A) (r : Rel A), L.Nodup → L.length = 7 →
    (∀ a ∈ L, ∀ b ∈ L, r a b → ¬r b a) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → r a b ∨ r b a) →
    onSeven 1 L (F1 p r) + onSeven 2 L (F2 p m r) +
    onSeven 3 L (F3 p r) + onSeven 4 L (F4 p r) < 0

def test (m : Int) : Prop := ∃ p : Cert, Scalar m p ∧ SevenCheck m p

theorem trim_pick (P Q : V → Prop) :
    trim (pickList P) Q = pickList (fun x => P x ∧ Q x) := by
  unfold pickList trim
  rw [List.filter_filter]
  congr 1
  funext x
  simp [Bool.and_comm]

theorem matching_choose (H : V → Prop) (F : (V → Prop) → Int) (n : Nat) :
    chooseOn (pickList H) F n = chooseSum H F n := by
  induction n generalizing H F with
  | zero => rfl
  | succ n ih =>
    rw [chooseOn, chooseSum,tot_pick]
    apply wt_congr
    intro x _
    rw [trim_pick]
    exact ih _ _

theorem lift_seven (l : Int) (F : List V → Int) (H : V → Prop) :
    averaged l (fun U => F (pickList U)) H = onSeven l (pickList H) F := by
  apply tot_congr
  intro k _
  rw [matching_choose]
  apply congrArg (_ * ·)
  apply choose_congr
  intro U sub _
  rw [trim_pick, show (fun x => H x ∧ U x) = U by
       funext x; exact propext ⟨And.right,fun a => ⟨sub x a,a⟩⟩]

theorem whole_list : pickList (whole (V := V)) = G.vs := by
  simp [pickList,whole]

end Flag
end EP
#print axioms EP.Flag.matching_choose
#print axioms EP.Flag.lift_seven
#print axioms EP.Flag.whole_list
