import Valuations
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Sample
variable {U A : V → Prop} {a : V}

def averaged (r : Int) (F : (V → Prop) → Int) (H : V → Prop) :=
  tot ranks (fun k => weight r k * chooseSum H F k)

theorem score_id (r : Int) (F : (V → Prop) → Int) :
    chooseSum whole (averaged r F) 7 =
    tot ranks (fun k => weight r k * chooseSum whole (fun U => chooseSum U F k) 7) := by
  unfold averaged
  rw [choose_list ranks (fun k U => weight r k * chooseSum U F k)]
  apply tot_congr
  intro k _
  exact choose_mul _ _ _ _

theorem score_event (r : Int) (A : V → Prop) :
    chooseSum whole (averaged r (event A)) 7 = factor r (num A) := by
  rw [score_id]
  unfold factor
  exact tot_congr _ (fun k _ => congrArg (weight r k * ·) (nested A k))

theorem lift_sum (r : Int) (l : 1 ≤ r) (h : r ≤ 4)
    {F : (V → Prop) → Int} (a : Span r 7 F) :
    chooseSum whole (averaged r F) 7 = scaleRow r * F whole := by
  induction a with
  | zero =>
    have zero (k : Nat) (P : V → Prop) : chooseSum P (fun _ => 0) k = 0 := by
      have := choose_mul 0 (fun _ => 1) k P
      simpa only [Int.zero_mul] using this
    rw [score_id]; simp only [zero,Int.mul_zero,tot_zero]
  | atom P lo hi =>
    rw [score_event,(scale r _ l h lo hi).1,event,
        Ipos (show included P whole from fun _ _ => .intro),Int.mul_one]
  | add _ _ u v =>
    rw [score_id] at u v ⊢
    simp only [choose_add,Int.mul_add,tot_add,u,v]
  | mul z _ u =>
    rw [score_id] at u ⊢
    simp only [choose_mul,Int.mul_left_comm (weight _ _) z,tot_mul,u]
    grind

theorem positive_lift (r : Int) (l : 1 ≤ r) (h : r ≤ 4)
    {F : (V → Prop) → Int} (a : Span r 7 F) (nn : 0 ≤ F whole) :
    0 ≤ chooseSum whole (averaged r F) 7 := by
  rw [lift_sum r l h a]
  have pos := (scale r r l h (Int.le_refl _) (by omega)).2
  exact Int.mul_nonneg (by omega) nn

-- No hypothesis about the values at any sizes other than 52 and 7.
theorem sevens (F₁ F₂ F₃ F₄ : (V → Prop) → Int)
    (a : Span 1 7 F₁) (b : Span 2 7 F₂) (c : Span 3 7 F₃) (d : Span 4 7 F₄)
    (i : 0 ≤ F₁ whole) (j : 0 ≤ F₂ whole) (k : 0 ≤ F₃ whole) (l : 0 ≤ F₄ whole)
    (all : ∀ H, num H = 7 →
      averaged 1 F₁ H + averaged 2 F₂ H + averaged 3 F₃ H + averaged 4 F₄ H < 0) : False := by
  have pos1 := positive_lift 1 (by decide) (by decide) a i
  have pos2 := positive_lift 2 (by decide) (by decide) b j
  have pos3 := positive_lift 3 (by decide) (by decide) c k
  have pos4 := positive_lift 4 (by decide) (by decide) d l
  have big : num (whole (V := V)) = 52 := by simp [whole,num,I,constSum]
  have neg := choose_neg (fun H => averaged 1 F₁ H + averaged 2 F₂ H +
      averaged 3 F₃ H + averaged 4 F₄ H)
      7 whole (by rw [big]; decide) (fun H _ s => all H s)
  simp only [choose_add] at neg
  omega

end Sample
end EP
#print axioms EP.Sample.lift_sum
#print axioms EP.Sample.sevens
