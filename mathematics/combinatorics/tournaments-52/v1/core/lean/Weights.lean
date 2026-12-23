import Count
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


theorem wt_mul (P : V → Prop) (k : Int) (f : V → Int) :
    wt P (fun i => k * f i) = k * wt P f := by
  unfold wt
  rw [← mulSum]
  apply congrSum
  intro i
  grind

theorem wt_rmul (P : V → Prop) (k : Int) (f : V → Int) :
    wt P (fun i => f i * k) = wt P f * k := by
  simp only [wt, ← Int.mul_assoc, rmulSum]

theorem wt_swap (P Q : V → Prop) (f : V → V → Int) :
    wt P (fun i => wt Q (f i)) = wt Q (fun j => wt P (fun i => f i j)) := by
  unfold wt
  simp only [← mulSum]
  rw [swapSum]
  apply congrSum
  intro i
  apply congrSum
  intro j
  grind

theorem interWt (P Q : V → Prop) (f : V → Int) :
    wt (fun i => P i ∧ Q i) f = wt P (fun i => I (Q i) * f i) := by
  unfold wt
  simp only [Iand, Int.mul_assoc]

theorem splitWt (P Q : V → Prop) (f : V → Int) :
    wt (fun i => P i ∧ Q i) f + wt (fun i => P i ∧ ¬ Q i) f = wt P f := by
  rw [interWt, interWt, ← wt_add]
  apply wt_congr
  intro i _
  rw [Inot]; grind

theorem unionWt (P Q : V → Prop) (f : V → Int) :
    wt (fun i => P i ∨ Q i) f + wt (fun i => P i ∧ Q i) f = wt P f + wt Q f := by
  unfold wt
  rw [← addSum, ← addSum]
  apply congrSum
  intro i
  have H : I (P i ∨ Q i) + I (P i ∧ Q i) = I (P i) + I (Q i) := by unfold I; grind
  rw [← Int.add_mul, ← Int.add_mul, H]

theorem wt_mono {P Q : V → Prop} {f : V → Int} (sub : ∀ i, P i → Q i)
    (nn : ∀ i, Q i → 0 ≤ f i) : wt P f ≤ wt Q f := by
  apply monoSum
  intro i
  by_cases h : Q i
  · exact Int.mul_le_mul_of_nonneg_right (Imono (sub i)) (nn i h)
  · have hp : ¬ P i := fun hi => h (sub i hi)
    simp [Ineg h, Ineg hp]

theorem wt_mono_all {P : V → Prop} {f : V → Int} (h : ∀ i, 0 ≤ f i) :
    wt P f ≤ allsum f := by
  apply monoSum
  intro i
  by_cases hp : P i
  · simp [Ipos hp]
  · simpa only [Ineg hp, Int.zero_mul] using h i

theorem wt_eq {P Q : V → Prop} {f : V → Int} (sub : ∀ i, P i ↔ Q i) :
    wt P f = wt Q f := by rw [show P = Q by funext i; exact propext (sub i)]

theorem wt_lower {P : V → Prop} {f : V → Int} {k : Int}
    (h : ∀ i, P i → k ≤ f i) : num P * k ≤ wt P f := by
  rw [← wt_const]
  exact wt_le h

theorem wt_upper {P : V → Prop} {f : V → Int} {k : Int}
    (h : ∀ i, P i → f i ≤ k) : wt P f ≤ num P * k := by
  rw [← wt_const]
  exact wt_le h

theorem point_lower {P : V → Prop} {f : V → Int} {k : Int}
    (h : ∀ i, P i → k ≤ f i) (sum : wt P f ≤ num P * k)
    {p : V} (hp : P p) : f p = k := by
  have H := leWt (f := fun i => f i - k) (fun i hi => Int.sub_nonneg.mpr (h i hi)) hp
  dsimp only at H
  rw [wt_sub, wt_const] at H
  have := h p hp
  omega

theorem wt_single {P : V → Prop} {f : V → Int} {p : V} (hp : P p)
    (h : ∀ i, P i → i ≠ p → f i = 0) : wt P f = f p := by
  calc
    _ = wt P (fun i => I (i = p) * f p) := by
          apply wt_congr
          intro i hi
          by_cases eq : i = p
          · rw [Ipos eq, eq, Int.one_mul]
          · rw [Ineg eq, Int.zero_mul, h i hi eq]
    _ = _ := by rw [wt_rmul, wt_point, Ipos hp, Int.one_mul]

theorem num_le_one {P : V → Prop} (h : num P ≤ 1) {i j : V}
    (hi : P i) (hj : P j) : i = j := by
  apply byContradiction
  intro n
  have e := split_num P (fun p => p = i)
  have := num_ge (P := fun p => P p ∧ p = i) ⟨hi, rfl⟩
  have := num_ge (P := fun p => P p ∧ ¬ p = i) ⟨hj, Ne.symm n⟩
  omega

theorem num_le_two {P : V → Prop} (h : num P ≤ 2) {i j k : V}
    (hi : P i) (hj : P j) (hk : P k) (n : i ≠ j) : k = i ∨ k = j := by
  have e := split_num P (fun p => p = i)
  have := num_ge (P := fun p => P p ∧ p = i) ⟨hi, rfl⟩
  by_cases eq : k = i
  · exact .inl eq
  · exact .inr (num_le_one (P := fun p => P p ∧ ¬ p = i) (by omega)
       ⟨hk,eq⟩ ⟨hj,Ne.symm n⟩)

theorem one_more {P : V → Prop} {i : V} (hi : ¬ P i) :
    num (fun j => P j ∨ j = i) = num P + 1 := by
  have h := num_union P (fun j => j = i)
  rw [num_point, num_zero (P := fun j => P j ∧ j = i) (by
    intro j h
    exact hi (h.2 ▸ h.1)), Int.add_zero] at h
  exact h

theorem wins_sum (P Q : V → Prop) :
    wt P (fun i => num (fun j => Q j ∧ j ▷ i)) +
    wt Q (fun j => num (fun i => P i ∧ i ▷ j)) =
    num P * num Q - num (fun i => P i ∧ Q i) := by
  simp only [← wt_I]
  rw [wt_swap Q P, ← wt_add]
  calc
    _ = wt P (fun i => num Q - I (Q i)) := by
        apply wt_congr
        intro i _
        rw [← wt_add]
        calc
          _ = wt Q (fun j => 1 - I (j = i)) := by
            apply wt_congr
            intro j _
            rcases game j i with e|w|w
            · subst j; simp [I,loop]
            · rw [Ipos w, Ineg (rev w), Ineg (diff w)]
              omega
            · rw [Ipos w, Ineg (rev w), Ineg (Ne.symm (diff w))]
              omega
          _ = _ := by rw [wt_sub, wt_const, wt_point, Int.mul_one]
    _ = _ := by rw [wt_sub, wt_const]

theorem inter (P Q : V → Prop) :
    num (fun i => P i ∧ Q i) = num (fun i => Q i ∧ P i) :=
  num_congr fun _ => And.comm

end EP
#print axioms EP.wins_sum
#print axioms EP.point_lower
