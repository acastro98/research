import Supports
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def profile (r c a b g : Int) :=
  let f := 39-r-c-a-b
  let j := 14-6*r-3*c-2*a-b
  0 ≤ r ∧ r ≤ 2 ∧ 0 ≤ c ∧ c ≤ 4 ∧ 0 ≤ a ∧ a ≤ 7 ∧ 0 ≤ b ∧ b ≤ 14 ∧
  0 ≤ f ∧ 0 ≤ j ∧ 0 ≤ 15*f+10*b+6*a+3*c-550 ∧ 0 ≤ 20*f+10*b+4*a+c-715 ∧
  1 ≤ g ∧ g ≤ j ∧ g ≤ 11 ∧ (0 < b → 5 ≤ g) ∧ (0 < a → 4 ≤ g) ∧
  (0 < c → 3 ≤ g) ∧ (j ≤ 9 ∨ j + g ≤ 17)

def blank (i j : V) := 39 - num (live i j 3)

theorem index3 (s : S4 V) (h : Tight i j) :
    let r := blank i j
    let c := shape i j 3
    let a := shape i j 4
    let b := shape i j 5
    let f := shape i j 6
    f = 39-r-c-a-b ∧ jSum i j 3 = 14-6*r-3*c-2*a-b ∧
    xSum2 i j 3 = 2*(15*f+10*b+6*a+3*c-550) ∧
    sSum6 i j = 6*(20*f+10*b+4*a+c-715) := by
  have ad : admissible i j 3 := .inl rfl
  have n := n_sum s h ad
  have t := masses s h ad
  simp only [same_number i j (show (3 : Int) ≤ 3 by decide),
    same_number i j (show (3 : Int) ≤ 4 by decide),
    same_number i j (show (3 : Int) ≤ 5 by decide),
    same_number i j (show (3 : Int) ≤ 6 by decide)] at n t
  dsimp only [blank]; omega

theorem fits (s : S4 V) (h : Tight i j) {t : Int} (a : 3 ≤ t) (b : t < 6)
    (n : 0 < shape i j t) : t ≤ gSum i j 3 := by
  exact short_fit s h (.inl rfl) (by rwa [same_number i j a]) b

theorem listed (s : S4 V) (h : Tight i j) (bad : J i j ≤ 9 ∨ J i j + g i j ≤ 17) :
    profile (blank i j) (shape i j 3) (shape i j 4) (shape i j 5) (gSum i j 3) := by
  have ad : admissible i j 3 := .inl rfl
  have exc := scores_le i j 3
  have nn := nonneg_masses s h ad
  have gr := g_range s h ad
  have f3 := fits s h (t := 3) (by decide) (by decide)
  have f4 := fits s h (t := 4) (by decide) (by decide)
  have f5 := fits s h (t := 5) (by decide) (by decide)
  have nt : ∀ t, 0 ≤ shape i j t := fun _ => num_nn _
  have := nt 3
  have := nt 4
  have := nt 5
  have := nt 6
  have r : 0 ≤ blank i j := by
    have le := num_le (P := live i j 3) (Q := side i j) (fun _ a => a.1)
    rw [side_count h] at le; unfold blank; omega
  have q := index3 s h
  dsimp only at q
  have sup : 1 ≤ gSum i j 3 := by
    apply byContradiction
    intro no
    have c0 : shape i j 3 = 0 := by omega
    have a0 : shape i j 4 = 0 := by omega
    have b0 : shape i j 5 = 0 := by omega
    omega
  unfold profile; dsimp only
  omega

theorem index4 (s : S4 V) (h : Tight i j) (hc : shape i j 3 = 1)
    (hj : jSum i j 3 = 9 ∨ jSum i j 3 = 10)
    (hb : J i j ≤ 9 ∨ J i j + g i j ≤ 17) :
    let r := blank i j
    let a := shape i j 4
    let b := shape i j 5
    let g3 := gSum i j 3
    let g4 := gSum i j 4
    r = 0 ∧ (a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 2 ∨ a = 0 ∧ b = 1) ∧
    g3-3 ≤ g4 ∧ (0 < b → 5 ≤ g4) ∧ (0 < a → 4 ≤ g4) ∧
    g4 ≤ g3 ∧ g4 ≤ 8-2*a-b ∧
    (jSum i j 3 = 10 → g3 ≤ 7) ∧ (jSum i j 3 = 9 → g3 ≤ 9) := by
  have ad : admissible i j 4 := .inr ⟨rfl,hc⟩
  have listed3 := listed s h hb
  have idx := index3 s h
  obtain ⟨q,t⟩ := pick (P := exception i j 4) (by rw [except_count ad]; decide)
  have shift := support_shift s h t hc
  have gr := g_range s h ad
  have a4 := short_fit s h ad (t := 4)
  have a5 := short_fit s h ad (t := 5)
  rw [same_number i j (show (4 : Int) ≤ 4 by decide)] at a4
  rw [same_number i j (show (4 : Int) ≤ 5 by decide)] at a5
  unfold profile at listed3
  dsimp only at listed3 idx ⊢
  omega

end Local
end EP
#print axioms EP.Local.index3
#print axioms EP.Local.listed
#print axioms EP.Local.index4
