import Four
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def Out (p i : V) := p ▷ i
def Victims (p q i : V) := p ▷ i ∧ q ▷ i

theorem flipR (i j : V) : R i j = R j i := by
  funext k; exact propext And.comm
theorem Tight.symm {i j : V} (t : Tight i j) : Tight j i :=
  ⟨Ne.symm t.1, by rw [flipR]; exact t.2⟩
theorem inD {i j k : V} (h : R i j k) : D i k := h.1
theorem inD' {i j k : V} (h : R i j k) : D j k := h.2
theorem selfL (i j : V) : ¬ R i j i := fun h => loop i h.1
theorem selfR (i j : V) : ¬ R i j j := fun h => loop j h.2
theorem irref (i : V) : ¬ D i i := loop i

theorem degree (i : V) : num (D i) = 25 + e i := by unfold e; omega

theorem out_degree (i : V) : num (Out i) = 26 - e i := by
  have H : num (D i) + num (Out i) + num (fun j => j = i) = 52 := by
    rw [← full_num (V := V)]
    unfold num D Out
    rw [← addSum, ← addSum]
    apply congrSum
    intro j
    rcases game i j with u|u|u
    · subst j; simp [I,loop]
    · simp [I,u,rev u,Ne.symm (diff u)]
    · simp [I,u,rev u,diff u]
  rw [degree, num_point] at H
  omega

theorem excess_sum : allsum (e (V := V)) = 26 := by
  let P := fun _ : V => True
  have h := internal P
  rw [show num P = 52 from full_num] at h
  have eq : wt P (inn P) = 52*25 + allsum (e (V := V)) := by
    calc
      _ = wt P (fun i => 25 + e i) := by
        apply wt_congr
        intro i _
        rw [← degree]
        exact num_congr (fun _ => ⟨fun h => h.2, fun q => ⟨.intro,q⟩⟩)
      _ = _ := by simp only [wt,P,Ipos True.intro, Int.one_mul, addSum, constSum]
  omega

theorem xdiag (i : V) : x i i = 0 := by
  have h : R i i = D i := by funext; exact propext and_self_iff
  unfold x
  rw [h,degree,Ipos rfl, Int.one_mul]
  omega
theorem xoff {i j : V} (h : i ≠ j) : x i j = num (R i j) - 12 := by
  unfold x; rw [Ineg (Ne.symm h), Int.zero_mul, Int.sub_zero]
theorem xflip (i j : V) : x i j = x j i := by
  by_cases h : i = j
  · rw [h]
  · rw [xoff h, xoff (Ne.symm h), flipR]
theorem tightX {i j : V} (h : Tight i j) : x i j = -1 := by
  rw [xoff h.1, h.2]; omega
theorem xbound (s : S4 V) (i j : V) : -1 ≤ x i j := by
  by_cases h : i = j
  · rw [h,xdiag]; omega
  · rw [xoff h]; have := pair_min s i j; omega
theorem negTight (s : S4 V) {i j : V} (h : x i j < 0) : Tight i j := by
  have ne : i ≠ j := by intro eq; rw [eq,xdiag] at h; omega
  rw [xoff ne] at h
  have := pair_min s i j
  exact ⟨ne,by omega⟩
theorem nonnegX (s : S4 V) {i j : V} (h : ¬ Tight i j) : 0 ≤ x i j := by
  apply byContradiction
  intro hn
  exact h (negTight s (by omega))

theorem common_out {i j : V} (h : i ≠ j) :
    num (Victims i j) = 13 + x i j - e i - e j := by
  let d := if i ▷ j then j else i
  have H : 52 + num (R i j) =
      num (D i) + num (D j) + num (Victims i j) + 1 := by
    rw [← full_num (V := V), ← num_point d]
    unfold num D R Victims
    rw [← addSum, ← addSum, ← addSum, ← addSum]
    apply congrSum
    intro k
    rcases G.total h with w|w
    all_goals
      have := rev w
      have := game i k
      have := game j k
      have := loop i
      have := loop j
      have r₁ := @rev V G i k
      have r₂ := @rev V G j k
      unfold I d
      grind
  rw [degree, degree] at H
  rw [xoff h]
  omega

end EP
#print axioms EP.common_out
