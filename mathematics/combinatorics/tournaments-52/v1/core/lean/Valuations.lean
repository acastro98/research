import Factors
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Sample
variable {U A : V → Prop} {a : V}

inductive Span (l h : Int) : ((V → Prop) → Int) → Prop
  | zero : Span l h (fun _ => 0)
  | atom (P : V → Prop) (lo : l ≤ num P) (hi : num P ≤ h) : Span l h (event P)
  | add {F H} (a : Span l h F) (b : Span l h H) : Span l h (fun S => F S + H S)
  | mul (z : Int) {F} (a : Span l h F) : Span l h (fun S => z * F S)

variable {l h m q : Int} {F H : (V → Prop) → Int}

theorem extend (a : Span l h F) (lo : m ≤ l) (hi : h ≤ q) : Span m q F := by
  induction a with
  | zero => exact .zero
  | atom P pl ph => exact .atom P (by omega) (by omega)
  | add _ _ u v => exact .add u v
  | mul z _ u => exact .mul z u

theorem finite_span {B : Type} (xs : List B) (f : B → (V → Prop) → Int)
    (ok : ∀ i ∈ xs, Span l h (f i)) : Span l h (fun S => tot xs (fun i => f i S)) := by
  induction xs with
  | nil => exact .zero
  | cons x xs ih =>
    exact .add (ok _ (.head _)) (ih (fun i h => ok i (.tail _ h)))

omit G in
theorem event_mul (P Q : V → Prop) :
    (fun S => event P S * event Q S) = event (fun i => P i ∨ Q i) := by
  funext S
  have E : included (fun i => P i ∨ Q i) S ↔ included P S ∧ included Q S := by
    constructor
    · exact fun a => ⟨fun i p => a i (.inl p),fun i q => a i (.inr q)⟩
    · exact fun a i pq => pq.elim (a.1 i) (a.2 i)
  unfold event; rw [E,Iand]

theorem times_right (p : V → Prop) (lo : l ≤ num p) (hi : num p ≤ h)
    (b : Span m q H) : Span l (h+q) (fun S => event p S * H S) := by
  induction b with
  | zero => simp only [Int.mul_zero]; exact .zero
  | atom P _lim cap =>
    rw [event_mul]
    have L := num_le (P := p) (Q := fun i => p i ∨ P i) (fun _ x => .inl x)
    have U := num_union p P
    have := num_nn (fun i => p i ∧ P i)
    exact .atom _ (by omega) (by omega)
  | add _ _ u v =>
    simp only [Int.mul_add]
    exact .add u v
  | mul z _ u =>
    simp only [Int.mul_left_comm (event p _) z]
    exact .mul z u

theorem times (a : Span l h F) (b : Span m q H) :
    Span l (h+q) (fun S => F S * H S) := by
  induction a with
  | zero => simp only [Int.zero_mul]; exact .zero
  | atom P lo hi => exact times_right P lo hi b
  | add _ _ u v =>
    simp only [Int.add_mul]
    exact .add u v
  | mul z _ u =>
    simp only [Int.mul_assoc]
    exact .mul z u

theorem rooted {R : V → Prop} (len : num R = l) (w : Span 0 (7-l) F) :
    Span l 7 (fun S => event R S * F S) := by
  have H := times (.atom R (by omega) (by omega) : Span l l (event R)) w
  exact extend H (Int.le_refl _) (by omega)

theorem const_span (z : Int) : Span 0 0 (V := V) (fun _ => z) := by
  have E : num (empty (V := V)) = 0 := num_zero (fun _ a => a)
  have f : (fun _ : V → Prop => z) = (fun S => z * event empty S) := by
    funext S
    rw [event,Ipos (show included empty S from fun _ x => False.elim x),Int.mul_one]
  rw [f]; exact .mul z (.atom empty (by omega) (by omega))

end Sample
end EP
#print axioms EP.Sample.times
#print axioms EP.Sample.rooted
#print axioms EP.Sample.const_span
