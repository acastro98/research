import ReadWitness
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

abbrev Matrix := Nat → Nat → Bool
abbrev rel (r : Matrix) : Rel Nat := fun a b => r a b = true
def unit (h : Prop) [Decidable h] : Int := if h then 1 else 0
def guardTerm (h : Prop) [Decidable h] (f : Unit → Int) : Int := if h then f () else 0
def pop (L : List Nat) (P : Nat → Prop) [DecidablePred P] : Int :=
  tot L (fun i => unit (P i))

def ar (r : Matrix) (a b c d : Nat) : Int :=
  unit (r a b) + 2*unit (r a c) + 4*unit (r a d) +
  8*unit (r b c) + 16*unit (r b d) + 32*unit (r c d)
def key2 (r : Matrix) (a b x : Nat) := unit (r x a) + 2*unit (r x b)
def key3 (r : Matrix) (a b c x : Nat) := key2 r a b x + 4*unit (r x c)
def v1 (r : Matrix) (L : List Nat) (a : Nat) :=
  pop L (fun i => r i a = true) - 25
def v2 (r : Matrix) (L : List Nat) (a b : Nat) :=
  pop L (fun i => r i a = true ∧ r i b = true) - 12
def v3 (r : Matrix) (L : List Nat) (a b c : Nat) :=
  pop L (fun i => (r i a = true ∧ r i b = true) ∧ r i c = true) - 5
def v4 (r : Matrix) (L : List Nat) (a b c d : Nat) :=
  pop L (fun i => (r i a = true ∧ r i b = true) ∧ r i c = true ∧ r i d = true) - 1

def A1 (p : Cert) (r : Matrix) (L : List Nat) (a : Nat) :=
  eval p.p1 [v1 r L a] + gram p.a1 (fun _ => 1) (fun y =>
    thrice L fun x i j => @guardTerm (diff4 a x i j)
      (by unfold diff4 diff3; infer_instance) (fun _ => y (ar r a x i j)))

def A2 (m : Int) (p : Cert) (r : Matrix) (L : List Nat) (a b : Nat) :=
  let v := v1 r L a
  let w := v1 r L b
  let q := v2 r L a b
  eval p.p2 [v,w,q] + gram p.a2 (coord [v,w,m-v,m-w,1+q]) (fun y =>
    twice L fun x i => guardTerm (r x i ∧ x ≠ a ∧ i ≠ a ∧ x ≠ b ∧ i ≠ b)
      (fun _ => y (4*key2 r a b x + key2 r a b i)))

def A3 (p : Cert) (r : Matrix) (L : List Nat) (a b c : Nat) :=
  eval (p.p3 (r a c)) [v1 r L a,v1 r L b,v1 r L c,v2 r L a b,v2 r L a c,
    v2 r L b c,v3 r L a b c] +
  gram (p.a3 (r a c)) (fun _ => 1) (fun y => twice L fun x i =>
    guardTerm (r x i ∧ x ≠ a ∧ i ≠ a ∧ x ≠ b ∧ i ≠ b ∧ x ≠ c ∧ i ≠ c)
      (fun _ => y (8*key3 r a b c x + key3 r a b c i)))

def A4 (p : Cert) (r : Matrix) (L : List Nat) (a b c d : Nat) :=
  let f := [v3 r L a b c,v3 r L a b d,v3 r L a c d,v3 r L b c d,v4 r L a b c d]
  let z := v1 r L a :: v1 r L b :: v1 r L c :: v1 r L d ::
    v2 r L a b :: v2 r L a c :: v2 r L a d :: v2 r L b c :: v2 r L b d :: v2 r L c d :: f
  gram (p.a4 (ar r a b c d)) (coord f) (fun y => eval y z)

def calc1 (p : Cert) (r : Matrix) (L : List Nat) :=
  tot L (A1 p r L)
def calc2 (m : Int) (p : Cert) (r : Matrix) (L : List Nat) :=
  twice L fun a b => guardTerm (r a b) (fun _ => A2 m p r L a b)
def calc3 (p : Cert) (r : Matrix) (L : List Nat) :=
  thrice L fun a b c => guardTerm (r a b ∧ r b c ∧ a ≠ c) (fun _ => A3 p r L a b c)
def calc4 (p : Cert) (r : Matrix) (L : List Nat) :=
  four L fun a b c d => @guardTerm (diff4 a b c d)
    (by unfold diff4 diff3; infer_instance) (fun _ => A4 p r L a b c d)

theorem unit_eq (h : Prop) [Decidable h] : unit h = I h := by
  by_cases a : h <;> simp [unit,I,a]
theorem guard_eq (h : Prop) [Decidable h] (f : Unit → Int) :
    guardTerm h f = I h * f () := by
  by_cases a : h <;> simp [guardTerm,I,a]
theorem pop_eq (L : List Nat) (P : Nat → Prop) [DecidablePred P] :
    pop L P = Direct.cnt L P := by
  simp only [pop,Direct.cnt,unit_eq]

theorem decide_arc (r : Matrix) (a b : Nat) [h : Decidable (rel r a b)] :
    @decide (rel r a b) h = r a b := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]

theorem calc1_eq (p : Cert) (r : Matrix) (L : List Nat) :
    calc1 p r L = F1 p (rel r) L := by
  apply tot_congr
  intro a _
  simp only [A1,value1,extra1,v1,c1,ar,arcs,pop_eq,unit_eq,guard_eq,rel]
  rfl

theorem calc2_eq (m : Int) (p : Cert) (r : Matrix) (L : List Nat) :
    calc2 m p r L = F2 p m (rel r) L := by
  simp only [calc2,A2,F2,value2,extra2,z2,f2,v1,c1,v2,c2,bits,key2,pop_eq,unit_eq,guard_eq,rel]
  rfl

theorem calc3_eq (p : Cert) (r : Matrix) (L : List Nat) :
    calc3 p r L = F3 p (rel r) L := by
  simp only [calc3,A3,F3,value3,extra3,z3,v1,c1,v2,c2,v3,c3,bits3,bits,key3,key2,
    pop_eq,unit_eq,guard_eq,decide_arc]
  rfl

theorem calc4_eq (p : Cert) (r : Matrix) (L : List Nat) :
    calc4 p r L = F4 p (rel r) L := by
  simp only [calc4,A4,F4,value4,z4,f4,v1,c1,v2,c2,v3,c3,v4,c4,ar,arcs,pop_eq,
    unit_eq,guard_eq,rel]

end Audit
end EP
#print axioms EP.Audit.calc1_eq
#print axioms EP.Audit.calc2_eq
#print axioms EP.Audit.calc3_eq
#print axioms EP.Audit.calc4_eq
