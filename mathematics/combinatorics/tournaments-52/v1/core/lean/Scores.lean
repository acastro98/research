import Algebra
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}


abbrev Rel (α : Type) := α → α → Prop
def diff3 (a b c : α) := a ≠ b ∧ a ≠ c ∧ b ≠ c
def diff4 (a b c d : α) := diff3 a b c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d
def arcs (r : Rel α) (a b c d : α) :=
  I (r a b) + 2*I (r a c) + 4*I (r a d) + 8*I (r b c) + 16*I (r b d) + 32*I (r c d)
def bits (r : Rel α) (a b v : α) := I (r v a) + 2*I (r v b)
def bits3 (r : Rel α) (a b c v : α) := bits r a b v + 4*I (r v c)
def extra1 (r : Rel α) (a : α) (y : Int → Int) (x v w : α) :=
  I (diff4 a x v w) * y (arcs r a x v w)
def extra2 (r : Rel α) (a b : α) (y : Int → Int) (x v : α) :=
  I (r x v ∧ x ≠ a ∧ v ≠ a ∧ x ≠ b ∧ v ≠ b) * y (4*bits r a b x + bits r a b v)
def extra3 (r : Rel α) (a b c : α) (y : Int → Int) (x v : α) :=
  I (r x v ∧ x ≠ a ∧ v ≠ a ∧ x ≠ b ∧ v ≠ b ∧ x ≠ c ∧ v ≠ c) *
    y (8*bits3 r a b c x + bits3 r a b c v)

def twice (L : List α) (f : α → α → Int) :=
  tot L (fun x => tot L (f x))
def thrice (L : List α) (f : α → α → α → Int) :=
  tot L (fun x => twice L (f x))
def four (L : List α) (f : α → α → α → α → Int) :=
  tot L (fun x => thrice L (f x))

def c1 (L : List α) (r : Rel α) (a : α) := cnt L (fun x => r x a) - 25
def c2 (L : List α) (r : Rel α) (a b : α) := cnt L (fun x => r x a ∧ r x b) - 12
def c3 (L : List α) (r : Rel α) (a b c : α) :=
  cnt L (fun x => (r x a ∧ r x b) ∧ r x c) - 5
def c4 (L : List α) (r : Rel α) (a b c d : α) :=
  cnt L (fun x => (r x a ∧ r x b) ∧ r x c ∧ r x d) - 1

def z2 (L : List α) (r : Rel α) (a b : α) : Z := [c1 L r a,c1 L r b,c2 L r a b]
def f2 (m : Int) (L : List α) (r : Rel α) (a b : α) : Z :=
  [c1 L r a,c1 L r b,m-c1 L r a,m-c1 L r b,1+c2 L r a b]
def z3 (L : List α) (r : Rel α) (a b c : α) : Z :=
  [c1 L r a,c1 L r b,c1 L r c,c2 L r a b,c2 L r a c,c2 L r b c,c3 L r a b c]
def f4 (L : List α) (r : Rel α) (a b c d : α) : Z :=
  [c3 L r a b c,c3 L r a b d,c3 L r a c d,c3 L r b c d,c4 L r a b c d]
def z4 (L : List α) (r : Rel α) (a b c d : α) : Z :=
  c1 L r a :: c1 L r b :: c1 L r c :: c1 L r d ::
  c2 L r a b :: c2 L r a c :: c2 L r a d :: c2 L r b c :: c2 L r b d :: c2 L r c d ::
  f4 L r a b c d

def value1 (p : Cert) (L : List α) (r : Rel α) (a : α) :=
  eval p.p1 [c1 L r a] + gram p.a1 (fun _ => 1) (fun y => thrice L (extra1 r a y))
def value2 (p : Cert) (m : Int) (L : List α) (r : Rel α) (a b : α) :=
  eval p.p2 (z2 L r a b) + gram p.a2 (coord (f2 m L r a b))
    (fun y => twice L (extra2 r a b y))
def value3 (p : Cert) (L : List α) (r : Rel α) (a b c : α) :=
  eval (p.p3 (decide (r a c))) (z3 L r a b c) +
    gram (p.a3 (decide (r a c))) (fun _ => 1) (fun y => twice L (extra3 r a b c y))
def value4 (p : Cert) (L : List α) (r : Rel α) (a b c d : α) :=
  gram (p.a4 (arcs r a b c d)) (coord (f4 L r a b c d)) (fun y => eval y (z4 L r a b c d))

def F1 (p : Cert) (r : Rel α) (L : List α) := tot L (value1 p L r)
def F2 (p : Cert) (m : Int) (r : Rel α) (L : List α) :=
  twice L (fun a b => I (r a b) * value2 p m L r a b)
def F3 (p : Cert) (r : Rel α) (L : List α) :=
  thrice L (fun a b c => I (r a b ∧ r b c ∧ a ≠ c) * value3 p L r a b c)
def F4 (p : Cert) (r : Rel α) (L : List α) :=
  four L (fun a b c d => I (diff4 a b c d) * value4 p L r a b c d)

end Flag
end EP
