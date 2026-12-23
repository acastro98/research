import Basic
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

class Game (V : Type) where
  vs : List V
  complete : ∀ i, i ∈ vs
  nodup : vs.Nodup
  size : vs.length = 52
  beats : V → V → Prop
  reverse : ∀ {i j}, beats i j → ¬ beats j i
  total : ∀ {i j}, i ≠ j → beats i j ∨ beats j i

infix:55 " ▷ " => Game.beats

def I (p : Prop) : Int := if p then 1 else 0
theorem Ipos {p : Prop} (hp : p) : I p = 1 := if_pos hp
theorem Ineg {p : Prop} (hp : ¬p) : I p = 0 := if_neg hp
theorem Imono {p q : Prop} (h : p → q) : I p ≤ I q := by unfold I; grind
theorem I01 (p : Prop) : I p = 0 ∨ I p = 1 := by unfold I; grind
theorem Inonneg (p : Prop) : 0 ≤ I p := by unfold I; grind
theorem Imax (p : Prop) : I p ≤ 1 := by unfold I; grind
theorem Iand (p q : Prop) : I (p ∧ q) = I p * I q := by by_cases hp : p <;> simp [I, hp]
theorem Inot (p : Prop) : I (¬p) = 1 - I p := by unfold I; grind

variable {V : Type} [G : Game V]

theorem loop (i : V) : ¬ i ▷ i := fun h => G.reverse h h
theorem rev {i j : V} (h : i ▷ j) : ¬ j ▷ i := G.reverse h
theorem diff {i j : V} (h : i ▷ j) : i ≠ j := by
  intro hij; subst j; exact loop _ h

theorem game (i j : V) : i = j ∨ i ▷ j ∨ j ▷ i := by
  by_cases h : i = j
  · exact .inl h
  · exact .inr (G.total h)

def allsum (f : V → Int) : Int := tot G.vs f
def num (P : V → Prop) : Int := allsum (fun i => I (P i))
def wt (P : V → Prop) (f : V → Int) : Int := allsum (fun i => I (P i) * f i)

theorem congrSum {f g : V → Int} (h : ∀ i, f i = g i) : allsum f = allsum g :=
  tot_congr _ (fun i _ => h i)
theorem monoSum {f g : V → Int} (h : ∀ i, f i ≤ g i) : allsum f ≤ allsum g :=
  tot_mono _ (fun i _ => h i)
theorem sumNonneg {f : V → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ allsum f :=
  tot_nonneg _ (fun i _ => h i)
theorem leSum {f : V → Int} (h : ∀ i, 0 ≤ f i) (i : V) : f i ≤ allsum f :=
  one_le_sum _ (fun j _ => h j) (G.complete i)
theorem addSum (f g : V → Int) : allsum (fun i => f i + g i) = allsum f + allsum g :=
  tot_add _ f g
theorem subSum (f g : V → Int) : allsum (fun i => f i - g i) = allsum f - allsum g :=
  tot_sub _ f g
theorem mulSum (k : Int) (f : V → Int) : allsum (fun i => k * f i) = k * allsum f :=
  tot_mul _ _ _
theorem rmulSum (k : Int) (f : V → Int) : allsum (fun i => f i * k) = allsum f * k :=
  tot_rmul _ _ _
theorem swapSum (f : V → V → Int) :
    allsum (fun i => allsum (f i)) = allsum (fun j => allsum (fun i => f i j)) :=
  tot_swap _ _ f
theorem constSum (k : Int) : allsum (fun _ : V => k) = 52 * k := by
  have aux (xs : List V) : tot xs (fun _ => k) = (xs.length : Int) * k := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [tot_cons, ih, List.length_cons, Int.natCast_succ,
        Int.add_mul, Int.one_mul]; omega
  unfold allsum
  rw [aux, G.size]
  rfl

theorem pointSum (p : V) (f : V → Int) :
    allsum (fun i => I (i = p) * f i) = f p := by
  have aux (xs : List V) (hx : xs.Nodup) :
      tot xs (fun i => I (i = p) * f i) = I (p ∈ xs) * f p := by
    induction xs with
    | nil => simp [I]
    | cons a xs ih =>
      rw [List.nodup_cons] at hx
      rw [tot_cons, ih hx.2, List.mem_cons]
      unfold I
      grind
  unfold allsum
  rw [aux _ G.nodup, Ipos (G.complete p), Int.one_mul]

theorem num_congr {P Q : V → Prop} (h : ∀ i, P i ↔ Q i) : num P = num Q :=
  congrSum (fun i => congrArg I (propext (h i)))
theorem num_le {P Q : V → Prop} (h : ∀ i, P i → Q i) : num P ≤ num Q :=
  monoSum (fun i => Imono (h i))
theorem num_nn (P : V → Prop) : 0 ≤ num P := sumNonneg (fun _ => Inonneg _)
theorem num_ge {P : V → Prop} {p : V} (h : P p) : 1 ≤ num P := by
  have := leSum (f := fun i => I (P i)) (fun _ => Inonneg _) p
  rwa [Ipos h] at this
theorem num_point (p : V) : num (fun i => i = p) = 1 := by
  simpa only [Int.mul_one, num] using pointSum p (fun _ => 1)
theorem num_unique {P : V → Prop} (h : ∀ i j, P i → P j → i = j) : num P ≤ 1 := by
  by_cases a : ∃ i, P i
  · obtain ⟨i, hi⟩ := a
    rw [← num_point i]
    exact num_le (fun j hj => h j i hj hi)
  · have H : num P = 0 := by
      unfold num
      rw [show (fun i => I (P i)) = (fun _ => 0) by
        funext i; exact Ineg (fun hi => a ⟨i,hi⟩)]
      exact tot_zero _
    omega
theorem num_zero {P : V → Prop} (h : ∀ i, ¬ P i) : num P = 0 := by
  unfold num
  rw [show (fun i => I (P i)) = (fun _ => 0) by funext i; exact Ineg (h i)]
  exact tot_zero _
theorem pick {P : V → Prop} (h : 0 < num P) : ∃ i, P i := by
  apply byContradiction
  intro ha
  have := num_zero (P := P) (fun i hi => ha ⟨i, hi⟩)
  omega
theorem pick_out {P Q : V → Prop} (h : num Q < num P) : ∃ i, P i ∧ ¬ Q i := by
  apply byContradiction
  intro ha
  have := num_le (P := P) (Q := Q) (fun i hi => by
    apply byContradiction
    intro no
    exact ha ⟨i, hi, no⟩)
  omega
theorem split_num (P Q : V → Prop) :
    num (fun i => P i ∧ Q i) + num (fun i => P i ∧ ¬ Q i) = num P := by
  unfold num
  rw [← addSum]
  apply congrSum
  intro i
  unfold I
  grind
theorem compl_num (P : V → Prop) : num (fun i => ¬ P i) = 52 - num P := by
  unfold num
  simp only [Inot, subSum, constSum, Int.mul_one]
theorem num_union (P Q : V → Prop) :
    num (fun i => P i ∨ Q i) + num (fun i => P i ∧ Q i) = num P + num Q := by
  unfold num
  rw [← addSum, ← addSum]
  apply congrSum
  intro i; unfold I; grind

theorem wt_congr {P : V → Prop} {f g : V → Int} (h : ∀ i, P i → f i = g i) :
    wt P f = wt P g := by
  apply congrSum
  intro i
  by_cases hi : P i
  · rw [h i hi]
  · simp [Ineg hi]
theorem wt_le {P : V → Prop} {f g : V → Int} (h : ∀ i, P i → f i ≤ g i) :
    wt P f ≤ wt P g := by
  apply monoSum
  intro i
  by_cases hi : P i
  · simpa only [Ipos hi, Int.one_mul] using h i hi
  · simp [Ineg hi]

theorem wt_nn {P : V → Prop} {f : V → Int} (h : ∀ i, P i → 0 ≤ f i) :
    0 ≤ wt P f := by
  apply sumNonneg
  intro i
  by_cases hi : P i
  · simpa only [Ipos hi, Int.one_mul] using h i hi
  · simp [Ineg hi]

theorem wt_const (P : V → Prop) (k : Int) : wt P (fun _ => k) = num P * k :=
  rmulSum _ _
theorem wt_I (P Q : V → Prop) : wt P (fun i => I (Q i)) = num (fun i => P i ∧ Q i) := by
  unfold wt num
  simp only [Iand]
theorem wt_add (P : V → Prop) (f g : V → Int) :
    wt P (fun i => f i + g i) = wt P f + wt P g := by
  simp only [wt, Int.mul_add, addSum]
theorem wt_sub (P : V → Prop) (f g : V → Int) :
    wt P (fun i => f i - g i) = wt P f - wt P g := by
  simp only [wt, Int.mul_sub, subSum]
theorem wt_point (P : V → Prop) (p : V) : wt P (fun i => I (i = p)) = I (P p) := by
  unfold wt
  rw [show (fun i => I (P i) * I (i = p)) = (fun i => I (i = p) * I (P i)) by
    funext; exact Int.mul_comm _ _]
  exact pointSum p _
theorem leWt {P : V → Prop} {f : V → Int} (h : ∀ i, P i → 0 ≤ f i)
    {p : V} (hp : P p) : f p ≤ wt P f := by
  have H (i : V) : 0 ≤ I (P i) * f i := by
    by_cases hi : P i
    · simpa only [Ipos hi, Int.one_mul] using h i hi
    · simp [Ineg hi]
  have hs := leSum H p
  rwa [Ipos hp, Int.one_mul] at hs

end EP
#print axioms EP.pointSum
#print axioms EP.num_union
#print axioms EP.leWt
