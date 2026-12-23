import Combine
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

structure Move where
  target : Nat
  rename : Array Nat
  deriving Inhabited

structure State where
  arrows : Array (Array Bool)
  value : Int
  up : Array Move
  down : Array Move
  deriving Inhabited

abbrev Book := Nat → List State

def mat (s : State) : Matrix := fun a b => (s.arrows[a]?.getD #[])[b]?.getD false
def image (m : Move) (a : Nat) := m.rename[a]?.getD 0
def same (L : List Nat) (r : Matrix) (M : List Nat) (s : Matrix) (f : Nat → Nat) :=
  (L.all fun i => M.contains (f i)) &&
  (M.all fun j => L.any fun i => f i == j) &&
  (L.all fun i => L.all fun j => decide (f i = f j → i = j)) &&
  (L.all fun i => L.all fun j => r i j == s (f i) (f j))

def hasMove (L : List Nat) (r : Matrix) (n : Nat) (T : List State) (m : Move) :=
  match T[m.target]? with
  | none => false
  | some s => same L r (List.range n) (mat s) (image m)
def refVal (T : List State) (m : Move) := (T[m.target]?.getD default).value

def choices : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | n+1 => (choices n).flatMap (fun f =>
     [fun i => if i=n then false else f i,fun i => if i=n then true else f i])
def indexBits (n : Nat) (f : Nat → Bool) : Nat :=
  (List.range n).foldr (fun i a => (if f i then 1 else 0)+2*a) 0
def addPoint (n : Nat) (r : Matrix) (f : Nat → Bool) : Matrix :=
  fun i j => if i=n then (if j=n then false else f j)
    else (if j=n then !(f i) else r i j)
def away (n i : Nat) := (List.range n).filter (fun j => j != i)
def upAt (s : State) (n : Nat) (f : Nat → Bool) := s.up[indexBits n f]?.getD default
def downAt (s : State) (i : Nat) := s.down[i]?.getD default

def upCheck (B : Book) (n : Nat) :=
  (B n).all fun s => (choices n).all fun f =>
    hasMove (List.range (n+1)) (addPoint n (mat s) f) (n+1) (B (n+1)) (upAt s n f)
def downCheck (B : Book) (n : Nat) :=
  (B n).all fun s => (List.range n).all fun i =>
    hasMove (away n i) (mat s) (n-1) (B (n-1)) (downAt s i)

def calcTop (n : Nat) (m : Int) (p : Cert) (r : Matrix) :=
  let L := List.range n
  leading n * (Sample.weight 1 n * calc1 p r L + Sample.weight 2 n * calc2 m p r L +
    Sample.weight 3 n * calc3 p r L + Sample.weight 4 n * calc4 p r L)

def valueCheck (m : Int) (p : Cert) (B : Book) (n : Nat) :=
  (B n).all fun s =>
    s.value == (if n=0 then 0 else
      tot (List.range n) (fun i => refVal (B (n-1)) (downAt s i)) + calcTop n m p (mat s))

def certified (m : Int) (p : Cert) (B : Book) :=
  (!(B 0).isEmpty) && ((List.range 7).all (upCheck B)) &&
  ((List.range 8).all (downCheck B)) && ((List.range 8).all (valueCheck m p B)) &&
  ((B 7).all fun s => decide (s.value < 0))

theorem same_iso {L M : List Nat} {r s : Matrix} {f : Nat → Nat} (h : same L r M s f) :
    Iso L (rel r) M (rel s) f := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  refine ⟨a,b,c,?_⟩
  intro i hi j hj
  unfold rel
  rw [d i hi j hj]

theorem sound_move {L : List Nat} {r : Matrix} {n : Nat} {T : List State} {m : Move}
    (h : hasMove L r n T m) :
    ∃ t ∈ T, Iso L (rel r) (List.range n) (rel (mat t)) (image m) ∧ refVal T m = t.value := by
  unfold hasMove at h
  cases a : T[m.target]? with
  | none => simp [a] at h
  | some t =>
    rw [a] at h
    exact ⟨t,List.mem_of_getElem? a,same_iso h,by simp [refVal,a]⟩

theorem calcTop_ok (n : Nat) (m : Int) (p : Cert) (r : Matrix) :
    calcTop n m p r = top n m p (List.range n) (rel r) := by
  simp only [calcTop,top,calc1_eq,calc2_eq,calc3_eq,calc4_eq]

end Audit
end EP
#print axioms EP.Audit.sound_move
#print axioms EP.Audit.calcTop_ok
