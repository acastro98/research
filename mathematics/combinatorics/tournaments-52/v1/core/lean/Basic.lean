import Init
set_option autoImplicit false
namespace EP
variable {α β : Type}

def tot (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | a :: ys => f a + tot ys f

@[simp] theorem tot_nil (f : α → Int) : tot [] f = 0 := rfl
@[simp] theorem tot_cons (a : α) (xs : List α) (f : α → Int) :
    tot (a :: xs) f = f a + tot xs f := rfl

theorem tot_congr (xs : List α) {f g : α → Int}
    (h : ∀ i ∈ xs, f i = g i) : tot xs f = tot xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [tot_cons, tot_cons, h a (.head _), ih (fun i hi => h i (.tail _ hi))]

theorem tot_mono (xs : List α) {f g : α → Int}
    (h : ∀ i ∈ xs, f i ≤ g i) : tot xs f ≤ tot xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    exact Int.add_le_add (h a (.head _)) (ih (fun i hi => h i (.tail _ hi)))

theorem tot_zero (xs : List α) : tot xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih]

theorem tot_nonneg (xs : List α) {f : α → Int}
    (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ tot xs f := by
  rw [← tot_zero xs]
  exact tot_mono xs h

theorem tot_add (xs : List α) (f g : α → Int) :
    tot xs (fun i => f i + g i) = tot xs f + tot xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [tot_cons, tot_cons, tot_cons, ih]; omega

theorem tot_sub (xs : List α) (f g : α → Int) :
    tot xs (fun i => f i - g i) = tot xs f - tot xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [tot_cons, tot_cons, tot_cons, ih]; omega

theorem tot_mul (xs : List α) (k : Int) (f : α → Int) :
    tot xs (fun i => k * f i) = k * tot xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [tot_cons, tot_cons, ih, Int.mul_add]

theorem tot_rmul (xs : List α) (k : Int) (f : α → Int) :
    tot xs (fun i => f i * k) = tot xs f * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [tot_cons, tot_cons, ih, Int.add_mul]

theorem tot_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    tot xs (fun a => tot ys (f a)) = tot ys (fun b => tot xs (fun a => f a b)) := by
  induction xs with
  | nil => exact (tot_zero ys).symm
  | cons a xs ih =>
    simp only [tot_cons, ih, tot_add]

theorem one_le_sum (xs : List α) {f : α → Int}
    (h : ∀ i ∈ xs, 0 ≤ f i) {a : α} (ha : a ∈ xs) : f a ≤ tot xs f := by
  induction xs with
  | nil => cases ha
  | cons b xs ih =>
    have h' := fun i hi => h i (List.Mem.tail b (as := xs) hi)
    cases ha with
    | head => exact Int.le_add_of_nonneg_right (tot_nonneg xs h')
    | tail _ ha =>
      have := h b (.head _)
      have := ih h' ha
      rw [tot_cons]; omega

theorem single_loss (xs : List α) {f g : α → Int} (h : ∀ i ∈ xs, f i ≤ g i)
    {a : α} (ha : a ∈ xs) : g a - f a ≤ tot xs g - tot xs f := by
  rw [← tot_sub]
  exact one_le_sum xs (f := fun i => g i - f i)
    (fun i hi => Int.sub_nonneg.mpr (h i hi)) ha

end EP
#print axioms EP.tot_swap
#print axioms EP.single_loss
