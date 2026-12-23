import ScheduleMap
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}


-- Coefficients already incorporate all integer normalization factors.
structure Poly (d : Nat) where
  terms : List (Int × List Nat)
  degree : ∀ t ∈ terms, t.2.length ≤ d

abbrev Z := List Int
def coord (z : Z) (k : Nat) : Int := z[k]?.getD 0
def mon (z : Z) : List Nat → Int
  | [] => 1
  | j :: l => coord z j * mon z l
def eval {d : Nat} (p : Poly d) (z : Z) :=
  tot p.terms (fun t => t.1 * mon z t.2)

structure Atom (Y : Type) where
  w : Nat
  ix : Nat
  form : Y

def gram {Y : Type} (a : List (Atom Y)) (f : Nat → Int) (g : Y → Int) :=
  tot a (fun t => t.w * (f t.ix * (g t.form * g t.form)))

theorem gram_nn {Y : Type} (a : List (Atom Y)) {f : Nat → Int} (g : Y → Int)
    (nn : ∀ j, 0 ≤ f j) : 0 ≤ gram a f g := by
  apply tot_nonneg
  intro t _
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · simpa only [Int.neg_mul_neg] using Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  exact Int.mul_nonneg (by omega) (Int.mul_nonneg (nn _) (sq _))

structure Cert where
  p1 : Poly 6
  p2 : Poly 5
  p3 : Bool → Poly 4
  a1 : List (Atom (Int → Int))
  a2 : List (Atom (Int → Int))
  a3 : Bool → List (Atom (Int → Int))
  a4 : Int → List (Atom (Poly 1))

-- A marked player is the distinguished player, when there is one.
def player (m : Int) (mark : Prop) (a : Int) :=
  0 ≤ a ∧ a ≤ m ∧ ((m = 4 ∧ ¬mark) ∨
    (m = 26 ∧ (mark → 1 ≤ a) ∧ (¬mark → a ≤ 1)))
def edge (A B : Prop) (a b x : Int) :=
  0 ≤ x ∧ law2 (25+a) (24+b) (12+x) ∧
  (a = 0 → ¬ B → x = 0) ∧ (b = 0 → ¬ A → x = 0) ∧
  (A → b = 1 ∧ ¬ B) ∧ (B → a = 0 ∧ ¬ A)

-- The ordered triple has arcs 0 to 1 and 1 to 2. A positive tag means 0 to 2.
def valid3 (tr : Bool) (A B C : Prop) (a b c x y z u : Int) :=
  edge A B a b x ∧ edge B C b c z ∧ 0 ≤ u ∧
  if tr then edge A C a c y ∧
    law3 49 (25+a) (24+b) (23+c) (12+x) (12+y) (11+z) (5+u)
  else edge C A c a y ∧
    law3 49 (24+a) (24+b) (24+c) (12+x) (12+y) (12+z) (5+u)

structure Scalar (m : Int) (p : Cert) : Prop where
  one : ∀ (A : Prop) a, player m A a → 0 ≤ eval p.p1 [a]
  two : ∀ (A B : Prop) a b x, player m A a → player m B b →
    edge A B a b x → 0 ≤ eval p.p2 [a,b,x]
  three : ∀ tr (A B C : Prop) a b c x y z u,
    player m A a → player m B b → player m C c → valid3 tr A B C a b c x y z u →
    0 ≤ eval (p.p3 tr) [a,b,c,x,y,z,u]

end Flag
end EP
#print axioms EP.Flag.gram_nn
