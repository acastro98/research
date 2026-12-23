import Cases
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def side (i j k : V) := ¬ R i j k ∧ k ≠ i ∧ k ≠ j
def raw (i j w u : V) := R i j u ∧ w ▷ u
def len (i j w : V) := won (R i j) w
def cnt (i j : V) (P : V → Prop) := num (fun w => side i j w ∧ P w)
def shape (i j : V) (d : Int) := cnt i j (fun w => len i j w = d)
def c3 (i j u v z : V) := num (fun w => R i j w ∧ T u v z w)

theorem side_count (h : Tight i j) : num (side i j) = 39 := by
  have H (k : V) :
      I (side i j k) + I (R i j k) + I (k = i) + I (k = j) = 1 := by
    have := h.1
    have := selfL i j
    have := selfR i j
    unfold I side; grind
  have eq := congrSum H
  rw [addSum,addSum,addSum,constSum,
    show allsum (fun k => I (k = i)) = 1 from num_point i,
    show allsum (fun k => I (k = j)) = 1 from num_point j] at eq
  change num (side i j) + num (R i j) + 1 + 1 = _ at eq
  rw [h.2] at eq; omega

theorem side_d (s : S4 V) (h : Tight i j) {w : V} (a : side i j w) :
    0 ≤ len i j w ∧ len i j w ≤ 6 ∧ δ i j w = 6 - len i j w := by
  have n : 0 ≤ len i j w := num_nn _
  have E := win_expand h w
  rw [Ineg a.1,Ineg a.2.1,Ineg a.2.2] at E
  have := delta_nn s h w
  unfold len at *; omega

theorem delta_out (s : S4 V) (h : Tight i j) (n : ¬side i j w) : δ i j w = 0 := by
  by_cases a : R i j w
  · exact delta_zero s h a
  by_cases eq : w = i
  · subst w; unfold δ; rw [innL h,Ipos rfl,Ineg h.1]; omega
  have e : w = j := by unfold side at n; grind
  subst w
  unfold δ; rw [innR h,Ipos rfl,Ineg eq]; omega

theorem side_delta (s : S4 V) (h : Tight i j) (f : V → Int) :
    allsum (fun w => δ i j w * f w) =
    wt (side i j) (fun w => (6 - len i j w) * f w) := by
  apply congrSum
  intro w
  by_cases a : side i j w
  · rw [Ipos a,Int.one_mul,(side_d s h a).2.2]
  · rw [Ineg a,delta_out s h a,Int.zero_mul,Int.zero_mul]

theorem total_load (s : S4 V) (h : Tight i j) :
    wt (side i j) (fun w => 6 - len i j w) = 14 - J i j := by
  have eq := side_delta s h (fun _ => 1)
  simp only [Int.mul_one] at eq
  exact eq.symm.trans (delta_total h)

theorem no_cover (s : S4 V) (i j u v : V) :
    ∃ k : V, R i j k ∧ k ▷ u ∧ k ▷ v :=
  pick (P := fun k => R i j k ∧ R u v k) (common_in_R s i j u v)

theorem owner (s : S4 V) (i j w u : V) :
    ∃ k, R i j k ∧ k ▷ u ∧ ¬raw i j w k := by
  obtain ⟨k,h,a,b⟩ := no_cover s i j u w
  exact ⟨k,h,a,fun x => rev b x.2⟩

theorem avoid_union (s : S4 V) (i j w u : V) :
    ∃ k, R i j k ∧ ¬raw i j w k ∧ ¬raw i j u k := by
  obtain ⟨k,h,a,b⟩ := no_cover s i j w u
  exact ⟨k,h,fun x => rev a x.2,fun x => rev b x.2⟩

theorem decompose (P : V → Prop) (hi : ¬P i) (hj : ¬P j) :
    cnt i j P + num (fun w => R i j w ∧ P w) = num P := by
  unfold cnt num
  rw [← addSum]
  apply congrSum
  intro w
  unfold side I
  grind

theorem one_raw (s : S4 V) (h : Tight i j) (a : R i j u) :
    cnt i j (D u) = 20 + e u := by
  have eq := decompose (D u) (rev a.1) (rev a.2)
  change cnt i j (D u) + inn (R i j) u = _ at eq
  rw [degree,tight_reg s h a] at eq
  omega

theorem two_raw (a : R i j u) (nu : u ≠ v) :
    cnt i j (R u v) = 12 - inside i j u v + x u v := by
  have eq := decompose (R u v) (i := i) (j := j) (fun b => rev a.1 b.1) (fun b => rev a.2 b.1)
  rw [xoff nu]; unfold inside; omega

theorem three_raw (a : R i j u) (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v) :
    cnt i j (T u v z) = 5 - c3 i j u v z + σ u v z := by
  have eq := decompose (T u v z) (i := i) (j := j) (fun b => rev a.1 b.1.1) (fun b => rev a.2 b.1.1)
  rw [σ, if_neg (by grind)]; unfold c3; omega

end Local
end EP
#print axioms EP.Local.side_count
#print axioms EP.Local.total_load
#print axioms EP.Local.owner
#print axioms EP.Local.avoid_union
#print axioms EP.Local.one_raw
#print axioms EP.Local.two_raw
#print axioms EP.Local.three_raw
