import Orthogonal
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}

def law2 (d e r : Int) := r ≤ d ∧ r ≤ e ∧ d+e-r ≤ 50

theorem pair_cells (a : i ▷ j) :
    law2 (25+e i) (24+e j) (12+x i j) := by
  have ra := num_le (P := R i j) (Q := D i) (fun _ z => z.1)
  have rb := num_le (P := fun k => R i j k ∨ k = i) (Q := D j) (by
    intro k h
    rcases h with z|rfl
    · exact z.2
    · exact a)
  rw [one_more (selfL i j),degree] at rb
  rw [degree] at ra
  have z := num_nn (Victims i j)
  rw [common_out (diff a)] at z
  have := xoff (diff a)
  unfold law2; omega

def law3 (n a b c x y z k : Int) : Prop :=
  k ≤ x ∧ k ≤ y ∧ k ≤ z ∧ x+y-k ≤ a ∧ x+z-k ≤ b ∧ y+z-k ≤ c ∧
  a+b+c-x-y-z+k ≤ n

def offThree (i j u : V) (P : V → Prop) := num P - I (P i) - I (P j) - I (P u)
def outside (i j u k : V) := k ≠ i ∧ k ≠ j ∧ k ≠ u

theorem le_ext (ij : i ≠ j) (iu : i ≠ u) (ju : j ≠ u) (P : V → Prop) :
    offThree i j u P = wt (outside i j u) (fun k => I (P k)) := by
  have atone (v : V) : I (P v) = wt P (fun k => I (k = v)) := (wt_point P v).symm
  unfold offThree
  rw [atone i,atone j,atone u,wt_I (outside i j u), inter, ← wt_I]
  have con : num P = wt P (fun _ => 1) := by rw [wt_const,Int.mul_one]
  rw [con, ← wt_sub, ← wt_sub, ← wt_sub]
  apply wt_congr
  intro k _
  unfold outside I; grind

theorem ext_size (ij : i ≠ j) (iu : i ≠ u) (ju : j ≠ u) :
    num (outside i j u) = 49 := by
  have eq := le_ext ij iu ju (fun _ => True)
  simp only [offThree,full_num,Ipos True.intro,wt_const,Int.mul_one] at eq
  omega

theorem region (W A B C : V → Prop) :
    law3 (num W) (wt W (fun k => I (A k))) (wt W (fun k => I (B k)))
      (wt W (fun k => I (C k))) (wt W (fun k => I (A k ∧ B k)))
      (wt W (fun k => I (A k ∧ C k))) (wt W (fun k => I (B k ∧ C k)))
      (wt W (fun k => I ((A k ∧ B k) ∧ C k))) := by
  have con : num W = wt W (fun _ => 1) := by rw [wt_const,Int.mul_one]
  rw [con]
  unfold law3
  repeat' apply And.intro
  all_goals
    try simp only [← wt_sub,← wt_add]
    apply wt_le
    intro k _
    unfold I
    grind

theorem triple_cells (s : S4 V) (ij : i ≠ j) (iu : i ≠ u) (ju : j ≠ u) :
    5 ≤ num (T i j u) ∧ law3 49
      (offThree i j u (D i)) (offThree i j u (D j)) (offThree i j u (D u))
      (offThree i j u (R i j)) (offThree i j u (R i u)) (offThree i j u (R j u))
      (num (T i j u)) := by
  refine ⟨triple_min s _ _ _,?_⟩
  have all : offThree i j u (T i j u) = num (T i j u) := by
    unfold offThree
    rw [Ineg (show ¬T i j u i from fun h => selfL _ _ h.1),
      Ineg (show ¬T i j u j from fun h => selfR _ _ h.1),
      Ineg (show ¬T i j u u from fun h => loop u h.2)]
    omega
  rw [← all, ← ext_size ij iu ju]
  simp only [le_ext ij iu ju]
  exact region _ (D i) (D j) (D u)

end EP
#print axioms EP.pair_cells
#print axioms EP.triple_cells
