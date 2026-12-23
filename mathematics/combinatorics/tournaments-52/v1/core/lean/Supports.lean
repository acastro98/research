import Totals
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def pos (i j : V) (d : Int) (u : V) := R i j u ∧ 0 < er i j d u
def gSum (i j : V) (d : Int) := num (pos i j d)

theorem nonneg_masses (s : S4 V) (h : Tight i j) (ad : admissible i j d) :
    0 ≤ jSum i j d ∧ 0 ≤ xSum2 i j d ∧ 0 ≤ sSum6 i j := by
  refine ⟨wt_nn (fun _ a => er_nn s h a ad),?_,?_⟩
  · exact wt_nn (fun _ a => wt_nn (fun _ b => xr_nn s h ad a b))
  · exact wt_nn (fun _ _ => wt_nn (fun _ _ => S_nn s i j _ _))

theorem er_le (i j u : V) (d : Int) : er i j d u ≤ e u :=
  Int.sub_le_self _ (num_nn _)

theorem scores_le (i j : V) (d : Int) :
    jSum i j d ≤ J i j ∧ gSum i j d ≤ g i j := by
  refine ⟨wt_le (fun u _ => er_le i j u d),?_⟩
  apply num_le
  intro u a
  exact ⟨a.1,Int.lt_of_lt_of_le a.2 (er_le i j u d)⟩

theorem g_range (s : S4 V) (h : Tight i j) (ad : admissible i j d) :
    0 ≤ gSum i j d ∧ gSum i j d ≤ 11 ∧ gSum i j d ≤ jSum i j d ∧
    (0 < jSum i j d → 0 < gSum i j d) := by
  refine ⟨num_nn _,?_,?_,?_⟩
  · rw [← h.2]; apply num_le; exact fun _ a => a.1
  · have eq : gSum i j d = wt (R i j) (fun u => I (0 < er i j d u)) := (wt_I _ _).symm
    rw [eq]
    apply wt_le
    intro u a
    have := er_nn s h a ad
    unfold I
    split <;> omega
  · intro jpos
    apply byContradiction
    intro no
    have bd : jSum i j d ≤ num (R i j) * 0 := by
      apply wt_upper
      intro u a
      apply byContradiction
      intro n
      exact no (num_ge (P := pos i j d) (p := u) ⟨a,by omega⟩)
    rw [Int.mul_zero] at bd; omega

theorem short_fit (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    {t : Int} (nt : 0 < number i j d t) (q : t < 6) : t ≤ gSum i j d := by
  obtain ⟨w,a,l⟩ := pick (P := fun w => live i j d w ∧ len i j w = t) nt
  rw [← l] at q ⊢
  exact num_le (P := raw i j w) (Q := pos i j d) (fun _ b => ⟨b.1,er_small s h ad a b q⟩)

theorem three_gone (i j : V) : number i j 4 3 = 0 := by
  apply num_zero
  intro w t
  have := t.1.2
  have := t.2
  omega

theorem same_number (i j : V) {t : Int} (a : d ≤ t) :
    number i j d t = shape i j t := by
  apply num_congr
  intro w
  unfold live
  grind

theorem raised_one (a : exception i j 4 w) (hw : shape i j 3 = 1) (u : V) :
    er i j 3 u = er i j 4 u + I (w ▷ u) := by
  have only (k : V) (q : side i j k) (t : len i j k = 3) : k = w :=
    num_le_one (P := fun b => side i j b ∧ len i j b = 3)
      (by change shape i j 3 ≤ 1; omega) ⟨q,t⟩ ⟨a.1.1,a.2⟩
  have E : erased i j 4 (D u) = erased i j 3 (D u) +
      wt (D u) (fun k => I (k = w)) := by
    unfold erased num wt
    rw [← addSum]
    apply congrSum
    intro k
    by_cases eq : k = w
    · subst k
      have := a.1.1
      have := a.2
      unfold gone I; grind
    · have deny : ¬(side i j k ∧ len i j k = 3) := fun r => eq (only k r.1 r.2)
      unfold gone I; grind
  rw [wt_point] at E
  unfold er D at *
  omega

theorem support_union (s : S4 V) (h : Tight i j) (a : exception i j 4 w)
    (hw : shape i j 3 = 1) :
    pos i j 3 = (fun u => pos i j 4 u ∨ raw i j w u) := by
  funext u; apply propext
  by_cases r : R i j u
  · have nn := er_nn s h r (d := 4) (.inr ⟨rfl,hw⟩)
    unfold pos raw
    rw [raised_one a hw u]
    unfold I; grind
  · simp [pos, raw, r]

theorem support_shift (s : S4 V) (h : Tight i j) (a : exception i j 4 w)
    (hw : shape i j 3 = 1) :
    gSum i j 4 ≤ gSum i j 3 ∧ gSum i j 3 ≤ gSum i j 4 + 3 ∧
    jSum i j 3 = jSum i j 4 + 3 := by
  have n : num (raw i j w) = 3 := a.2
  have eq := num_union (pos i j 4) (raw i j w)
  rw [← support_union s h a hw,n] at eq
  have cut := num_nn (fun u => pos i j 4 u ∧ raw i j w u)
  have bd := num_le (P := fun u => pos i j 4 u ∧ raw i j w u) (Q := raw i j w) (fun _ t => t.2)
  unfold gSum
  refine ⟨by omega,by omega,?_⟩
  unfold jSum
  rw [show er i j 3 = _ from funext (raised_one a hw),wt_add,wt_I]
  exact congrArg (_ + ·) n

end Local
end EP
#print axioms EP.Local.nonneg_masses
#print axioms EP.Local.g_range
#print axioms EP.Local.short_fit
#print axioms EP.Local.support_union
#print axioms EP.Local.support_shift
