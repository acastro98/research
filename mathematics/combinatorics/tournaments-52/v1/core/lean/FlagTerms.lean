import Sevens
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Sample
variable {U A : V → Prop} {a : V}

def prod (xs : List ((V → Prop) → Int)) (S : V → Prop) :=
  xs.foldr (fun F a => F S * a) 1

theorem prod_degree (xs : List ((V → Prop) → Int)) (h : ∀ F ∈ xs, Span 0 1 F) :
    Span 0 ((xs.length : Int)) (prod xs) := by
  induction xs with
  | nil => exact const_span 1
  | cons F L ih =>
    have p := times (h _ (.head _)) (ih (fun g t => h g (.tail _ t)))
    change Span 0 (((F :: L).length : Int)) (fun S => F S * prod L S)
    exact extend p (by decide) (by simp only [List.length_cons]; omega)

theorem scalar_term (R : V → Prop) (xs : List ((V → Prop) → Int)) (c : Int)
    (h : ∀ F ∈ xs, Span 0 1 F) (cap : (xs.length : Int) ≤ 7-num R) :
    Span (num R) 7 (fun S => c*(event R S * prod xs S)) :=
  .mul _ (rooted rfl (extend (prod_degree xs h) (by decide) cap))

theorem square_term (R : V → Prop) (z : Int) (factor flag : (V → Prop) → Int)
    (a b : Int) (g : Span 0 a factor) (y : Span 0 b flag) (size : num R+a+2*b ≤ 7) :
    Span (num R) 7 (fun S => z*(event R S * (factor S * (flag S * flag S)))) := by
  exact .mul _ (rooted rfl (extend (times g (times y y)) (by decide) (by omega)))

theorem features {B : Type} (xs : List B) (sets : B → V → Prop) (c : B → Int)
    (b : Int) (bound : ∀ j ∈ xs, num (sets j) ≤ b) :
    Span 0 b (fun S => tot xs (fun j => c j * event (sets j) S)) := by
  apply finite_span xs (fun j S => c j * event (sets j) S)
  intro j hj
  exact .mul _ (.atom _ (num_nn _) (bound _ hj))

theorem affine (f : V → Int) (offset : Int) :
    Span 0 1 (fun S => offset + wt S f) := by
  have E : (fun S => wt S f) =
      fun S => tot G.vs (fun j => f j * event (fun i => i = j) S) := by
    funext S
    apply tot_congr
    intro j _
    have q : included (fun i => i = j) S ↔ S j :=
      ⟨fun h => h _ rfl, fun h i a => a.symm ▸ h⟩
    unfold event; rw [q,Int.mul_comm]
  apply Span.add (extend (const_span _) (by decide) (by decide))
  rw [E]
  exact features _ _ _ _ (by intro j _; rw [num_point]; decide)

theorem square_shape (r a b : Int)
    (shape : (r=1 ∧ a=0 ∧ b=3) ∨ (r=2 ∧ a=1 ∧ b=2) ∨
       (r=3 ∧ a=0 ∧ b=2) ∨ (r=4 ∧ a=1 ∧ b=1)) :
    r+a+2*b ≤ 7 := by omega

end Sample
end EP
#print axioms EP.Sample.scalar_term
#print axioms EP.Sample.square_term
#print axioms EP.Sample.features
#print axioms EP.Sample.affine
#print axioms EP.Sample.square_shape
