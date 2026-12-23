import Weights
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Sample
variable {U A : V → Prop} {a : V}

def plus (S : V → Prop) (i k : V) := S k ∨ k = i
def minus (S : V → Prop) (i k : V) := S k ∧ k ≠ i
def included (P S : V → Prop) := ∀ i, P i → S i
def event (P S : V → Prop) := I (included P S)
def whole (_ : V) := True
def empty (_ : V) := False

theorem minus_num (S : V → Prop) (i : V) :
    num (minus S i) = num S - I (S i) := by
  have E := split_num S (fun k => k = i)
  rw [← wt_I,wt_point] at E
  change I (S i) + num (minus S i) = _ at E; omega

theorem minus_mem (ha : U a) : num (minus U a) = num U - 1 := by
  rw [minus_num,Ipos ha]

omit G in
theorem include_minus (h : included A U) (i : V) :
    included (minus A i) (minus U i) :=
  fun k t => ⟨h k t.1,t.2⟩

omit G in
theorem plus_event (P : V → Prop) (i : V) :
    (fun S => event P (plus S i)) = event (minus P i) := by
  funext S
  have h : included P (plus S i) ↔ included (minus P i) S := by
    constructor
    · intro a k t; exact (a k t.1).resolve_right t.2
    · intro a k t
      by_cases m : k = i
      · exact Or.inr m
      · exact Or.inl (a k ⟨t,m⟩)
  unfold event; rw [h]

theorem empty_event (P : V → Prop) :
    event P empty = I (num P = 0) := by
  have h : included P empty ↔ num P = 0 := by
    constructor
    · intro a; exact num_zero (fun k t => a k t)
    · intro e k t; have := num_ge t; unfold empty; omega
  unfold event; rw [h]

-- Every k-set contributes with multiplicity k!.
def chooseSum (U : V → Prop) (F : (V → Prop) → Int) : Nat → Int
  | 0 => F empty
  | k+1 => wt U (fun i => chooseSum (minus U i) (fun S => F (plus S i)) k)

theorem choose_mono (F H : (V → Prop) → Int) (k : Nat) (U : V → Prop)
    (test : ∀ S, included S U → num S = k → F S ≤ H S) :
    chooseSum U F k ≤ chooseSum U H k := by
  induction k generalizing F H U with
  | zero =>
    have E : num (empty (V := V)) = 0 := num_zero (fun _ x => x)
    exact test empty (fun _ h => False.elim h) E
  | succ k ih =>
    rw [chooseSum,chooseSum]
    apply wt_le
    intro i hi
    apply ih
    intro S sub sz
    apply test
    · intro j h
      rcases h with q|q
      · exact (sub j q).1
      · subst j; exact hi
    · have off : ¬S i := fun t => (sub i t).2 rfl
      unfold plus; rw [one_more off]; omega

theorem choose_congr (F H : (V → Prop) → Int) (k : Nat) (U : V → Prop)
    (test : ∀ S, included S U → num S = k → F S = H S) :
    chooseSum U F k = chooseSum U H k :=
  Int.le_antisymm (choose_mono F H k U (fun s a t => Int.le_of_eq (test s a t)))
    (choose_mono H F k U (fun s a t => Int.le_of_eq (test s a t).symm))

theorem choose_add (F H : (V → Prop) → Int) (k : Nat) (U : V → Prop) :
    chooseSum U (fun S => F S + H S) k = chooseSum U F k + chooseSum U H k := by
  induction k generalizing F H U with
  | zero => rfl
  | succ k ih => simp only [chooseSum,ih,wt_add]

theorem choose_mul (z : Int) (F : (V → Prop) → Int) (k : Nat) (U : V → Prop) :
    chooseSum U (fun S => z * F S) k = z * chooseSum U F k := by
  induction k generalizing F U with
  | zero => rfl
  | succ k ih => simp only [chooseSum,ih,wt_mul]

theorem choose_list {B : Type} (xs : List B) (F : B → (V → Prop) → Int)
    (k : Nat) (U : V → Prop) :
    chooseSum U (fun S => tot xs (fun j => F j S)) k =
    tot xs (fun j => chooseSum U (F j) k) := by
  induction xs with
  | nil =>
    simp only [tot_nil]
    have m := choose_mul 0 (fun _ => 1) k U
    simp only [Int.zero_mul] at m
    exact m
  | cons x xs ih =>
    simp only [tot_cons,choose_add,ih]

theorem choose_neg (F : (V → Prop) → Int) (k : Nat) (U : V → Prop)
    (enough : k ≤ num U) (test : ∀ S, included S U → num S = k → F S < 0) :
    chooseSum U F k < 0 := by
  induction k generalizing F U with
  | zero =>
    have E : num (empty (V := V)) = 0 := num_zero (fun _ x => x)
    exact test empty (fun _ h => False.elim h) E
  | succ k ih =>
    rw [chooseSum]
    have h : ∀ i, U i → chooseSum (minus U i) (fun S => F (plus S i)) k ≤ -1 := by
      intro i hi
      apply Int.le_of_lt_add_one
      apply ih
      · rw [minus_mem hi]; omega
      intro S sub sz
      apply test
      · intro j h
        rcases h with q|q
        · exact (sub j q).1
        · subst j; exact hi
      · have off : ¬S i := fun t => (sub i t).2 rfl
        unfold plus; rw [one_more off]; omega
    have := wt_upper h; omega

end Sample
end EP
#print axioms EP.Sample.choose_congr
#print axioms EP.Sample.choose_list
#print axioms EP.Sample.choose_neg
