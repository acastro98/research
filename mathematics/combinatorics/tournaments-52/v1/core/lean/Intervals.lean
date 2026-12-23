import Allowance
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

-- Arbitrary integer intervals over a finite list, as in constrain and totals.
theorem constrain {A : Type} (vars : List A) (l u value : A → Int)
    {low high : Int} (lo : ∀ i ∈ vars, l i ≤ value i)
    (hi : ∀ i ∈ vars, value i ≤ u i)
    (loSum : low ≤ tot vars value) (hiSum : tot vars value ≤ high) :
    let a := max low (tot vars l)
    let b := min high (tot vars u)
    a ≤ b ∧ ∀ i ∈ vars,
    max (l i) (u i - (tot vars u - a)) ≤ value i ∧
    value i ≤ min (u i) (l i + (b - tot vars l)) := by
  have H := tot_mono vars lo
  have K := tot_mono vars hi
  dsimp only
  constructor
  · omega
  · intro i t
    have := single_loss vars lo t
    have := single_loss vars hi t
    have := lo i t
    have := hi i t
    omega

def up (a b : Int) := if 0 < a then (a+b-1)/b else 0
theorem point_interval {e x a f cost lo hi l u : Int}
    (nn : 0 ≤ e) (eq : x = 5*e - cost) (ob : a ≤ cost) (rm : cost ≤ a+f)
    (l1 : l ≤ x) (u1 : x ≤ u) (l2 : lo ≤ e) (u2 : e ≤ hi) :
    up (l+a) 5 ≤ e ∧ e ≤ (u+a+f)/5 ∧
    5*lo-a-f ≤ x ∧ x ≤ 5*hi-a := by
  unfold up; split <;> omega

theorem pair_interval {x s a f cost lo hi l u k d ex : Int}
    (nn : 0 ≤ x) (eq : s = k + 4*x - cost + ex)
    (ob : a ≤ cost) (rm : cost ≤ a+f) (dex : 0 ≤ ex ∧ ex ≤ d)
    (l1 : l ≤ s) (u1 : s ≤ u) (l2 : lo ≤ x) (u2 : x ≤ hi) :
    up (l-(k-a)-d) 4 ≤ x ∧ x ≤ (u-(k-a)+f)/4 ∧
    k-a+4*lo-f ≤ s ∧ s ≤ k-a+4*hi+d := by
  unfold up; split <;> omega

theorem try_add {x s a b l u c cost d ex t charge e : Int}
    (nn : 0 ≤ x) (ns : 0 ≤ s) (eq : s = 3-c+4*x-cost+ex)
    (ob : a+b ≤ cost) (dex : ex ≤ d) (lo : l ≤ x) (hi : x ≤ u)
    (cap : 4*x ≤ 2+c+10*e-t+a+d+b-charge) :
    let z := max l (up (a+b+9-(12-c)-d) 4)
    z ≤ x ∧ z ≤ u ∧ 4*z ≤ 2+c+10*e-t+a+d+b-charge := by
  dsimp only
  unfold up; split <;> omega

theorem try_cost {A : Type} (vars : List A) (z x : A → Int)
    {a b e cost hi : Int} (lo : ∀ i ∈ vars, z i ≤ x i)
    (ob : a+b ≤ cost) (eq : tot vars x = 5*e - cost) (ed : e ≤ hi) :
    a + b + tot vars z ≤ 5*hi := by
  have := tot_mono vars lo; omega

theorem disjoint_integer {m n lb ub f l s : Int}
    (eq : m = n-lb+ub-f-s) (side : l ≤ s)
    (m0 : 0 ≤ m) : s ≤ n-lb+ub-f ∧ m ≤ n-lb+ub-f-l := by
  omega

theorem poly_integer {m n a b c d : Int}
    (h : 24*m ≤ 24*n - 18*a + 12*b - 6*c + 6*d) :
    m ≤ max 0 ((4*n-3*a+2*b-c+d)/4) := by
  omega

end Local
end EP
#print axioms EP.Local.constrain
#print axioms EP.Local.point_interval
#print axioms EP.Local.pair_interval
#print axioms EP.Local.try_add
#print axioms EP.Local.try_cost
#print axioms EP.Local.disjoint_integer
#print axioms EP.Local.poly_integer
