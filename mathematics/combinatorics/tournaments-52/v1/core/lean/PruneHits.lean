import Hits
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def live (i j : V) (d : Int) (w : V) := side i j w ∧ d ≤ len i j w
def gone (i j : V) (d : Int) (w : V) := side i j w ∧ len i j w < d
def kept (i j : V) (d : Int) (P : V → Prop) := num (fun w => live i j d w ∧ P w)
def erased (i j : V) (d : Int) (P : V → Prop) := num (fun w => gone i j d w ∧ P w)
def er (i j : V) (d : Int) (u : V) := e u - erased i j d (D u)
def xr (i j : V) (d : Int) (u v : V) := x u v - erased i j d (R u v) +
  I (v = u) * erased i j d (D u)
def admissible (i j : V) (d : Int) := d = 3 ∨ (d = 4 ∧ shape i j 3 = 1)
def exception (i j : V) (d : Int) (w : V) := gone i j d w ∧ len i j w = 3

theorem kept_erased (i j : V) (d : Int) (P : V → Prop) :
    kept i j d P + erased i j d P = cnt i j P := by
  unfold kept erased cnt num
  rw [← addSum]
  apply congrSum
  intro w
  unfold I live gone
  grind

theorem de_one (s : S4 V) (h : Tight i j) (a : R i j u) (d : Int) :
    kept i j d (D u) = 20 + er i j d u := by
  have E := kept_erased i j d (D u)
  rw [one_raw s h a] at E
  unfold er
  omega

theorem de_two (a : R i j u) (ne : u ≠ v) (d : Int) :
    kept i j d (R u v) = 12 - inside i j u v + xr i j d u v := by
  have E := kept_erased i j d (R u v)
  rw [two_raw a ne] at E
  rw [xr, Ineg (Ne.symm ne),Int.zero_mul]
  omega

theorem three_at_least (a : R i j u) (b : R i j v) (c : R i j z)
    (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v) (hw : T u v z w) :
    3 ≤ len i j w := by
  have ra : raw i j w u := ⟨a,hw.1.1⟩
  have rb : raw i j w v := ⟨b,hw.1.2⟩
  have rc : raw i j w z := ⟨c,hw.2⟩
  apply byContradiction
  intro n
  exact (num_le_two (show num (raw i j w) ≤ 2 from Int.le_of_lt_add_one (by exact Int.lt_of_not_ge n))
    ra rb rc uv).elim zu zv

theorem de_three (ad : admissible i j d) (a : R i j u) (b : R i j v) (c : R i j z)
    (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v) :
    kept i j d (T u v z) + num (fun w => exception i j d w ∧ T u v z w) =
        5 - c3 i j u v z + σ u v z := by
  have E := kept_erased i j d (T u v z)
  rw [three_raw a uv zu zv] at E
  have mx : d ≤ 4 := by unfold admissible at ad; omega
  rw [← E]
  apply congrArg (_ + ·)
  apply num_congr
  intro k
  constructor
  · exact fun r => ⟨r.1.1,r.2⟩
  · intro r
    have := three_at_least a b c uv zu zv r.2
    have lt := r.1.2
    exact ⟨⟨r.1,by omega⟩,r.2⟩

theorem except_count (ad : admissible i j d) :
    num (exception i j d) = d-3 := by
  rcases ad with rfl|⟨rfl,a⟩
  · rw [num_zero (P := exception i j 3) (by
      intro k h; have := h.1.2; have := h.2; omega)]
    omega
  · have eq : num (exception i j 4) = shape i j 3 := by
      apply num_congr
      intro k
      unfold exception gone
      grind
    omega

theorem xr_diag (i j : V) (d : Int) (u : V) : xr i j d u u = 0 := by
  have eq : R u u = D u := by funext; exact propext and_self_iff
  rw [xr,xdiag,eq,Ipos rfl,Int.one_mul]
  omega

theorem xr_nn (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    (a : R i j u) (b : R i j v) : 0 ≤ xr i j d u v := by
  by_cases ne : u = v
  · rw [ne,xr_diag]; omega
  have mx : d ≤ 4 := by unfold admissible at ad; omega
  have cut : 4 * erased i j d (R u v) ≤ shared i j u v + num (exception i j d) := by
    unfold erased shared num wt
    rw [← mulSum, ← addSum]
    apply monoSum
    intro w
    have nn := delta_nn s h w
    by_cases q : gone i j d w ∧ R u v w
    · have eq := (side_d s h q.1.1).2.2
      have l := q.1.2
      rw [Ipos q,Ipos q.2,Int.one_mul]
      by_cases t : len i j w = 3
      · rw [Ipos (show exception i j d w from ⟨q.1,t⟩)]; omega
      · have := Inonneg (exception i j d w); omega
    · rw [Ineg q,Int.mul_zero]
      exact Int.add_nonneg (Int.mul_nonneg (Inonneg _) nn) (Inonneg _)
  rw [except_count ad] at cut
  have S0 := S_nn s i j u v
  rw [S_eq h a b ne] at S0
  have c1 : 1 ≤ inside i j u v := common_in_R s i j u v
  rw [xr,Ineg (Ne.symm ne),Int.zero_mul]
  omega

end Local
end EP
#print axioms EP.Local.de_one
#print axioms EP.Local.de_two
#print axioms EP.Local.de_three
#print axioms EP.Local.except_count
#print axioms EP.Local.xr_nn
