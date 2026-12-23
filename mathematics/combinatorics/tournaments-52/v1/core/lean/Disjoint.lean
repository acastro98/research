import OverlapBound
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def copies (i j : V) (d : Int) (u : V) :=
  num (fun w => live i j d w ∧ raw i j w = raw i j u)

theorem copy_bound (i j : V) (d : Int) (u : V) (Y : V → Prop)
    (a : ∀ k, Y k → comp i j u k) : copies i j d u ≤ blanks (live i j d) Y := by
  apply num_le
  intro w hw
  refine ⟨hw.1,?_⟩
  apply num_zero
  intro k hk
  have H := a k hk.1
  have G : raw i j w k := ⟨H.1,hk.2⟩
  rw [hw.2] at G
  exact H.2 G.2

theorem cube3 {k : Int} (a : 0 ≤ k) (b : k ≤ 3) : k * (k-1) * (k-2) ≤ 6 := by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases H with rfl|rfl|rfl|rfl <;> decide

theorem exc_moment (ad : admissible i j d) {Y : V → Prop} (sub : ∀ k, Y k → R i j k) :
    moment3 (exception i j d) Y ≤ 6*(d-3) := by
  unfold moment3
  rw [sum3,← except_count ad,Int.mul_comm 6]
  apply wt_upper
  intro w a
  apply cube3 (num_nn _)
  have le : dots Y w ≤ len i j w :=
    num_le (P := fun k => Y k ∧ w ▷ k) (Q := raw i j w) (fun k z => ⟨sub k z.1,z.2⟩)
  rw [a.2] at le
  exact le

theorem poly_reduced (s : S4 V) (h : Tight i j) (ad : admissible i j d)
    (six : len i j u = 6) :
    let Y := comp i j u
    let W := live i j d
    24 * copies i j d u ≤ 24 * num W - 18 * moment1 W Y +
        6 * moment2 W Y - (moment3 W Y + moment3 (exception i j d) Y) + 6*(d-3) := by
  have L := copy_bound i j d u (comp i j u) (fun _ x => x)
  have G := comp_bound s h six (live i j d)
  have U := exc_moment ad (Y := comp i j u) (fun _ b => b.1)
  dsimp only at G ⊢
  omega

theorem triple_reduced (i j : V) (d : Int) (u : V) (Y : V → Prop)
    (a : ∀ k, Y k → comp i j u k) (sz : num Y = 3) :
    let W := live i j d
    6 * copies i j d u ≤ 6 * num W - 6 * moment1 W Y +
        3 * moment2 W Y - moment3 W Y := by
  dsimp only
  rw [← misses _ _ sz]
  exact Int.mul_le_mul_of_nonneg_left (copy_bound i j d u Y a) (by decide)

theorem er_cap (s : S4 V) (h : Tight i j) (ad : admissible i j d) (hu : pos i j d u) :
    er i j d u ≤ jSum i j d - gSum i j d + 1 := by
  have E := leWt (P := R i j) (f := fun k => er i j d k - I (0 < er i j d k))
    (by intro k a
        have := er_nn s h a ad
        dsimp only; unfold I; split <;> omega) hu.1
  dsimp only at E
  rw [wt_sub,wt_I,Ipos hu.2] at E
  change er i j d u - 1 ≤ jSum i j d - gSum i j d at E
  omega

theorem xr_cap (s : S4 V) (h : Tight i j) (hu : R i j u) (hv : R i j v) (d : Int) :
    xr i j d u v ≤ 39 := by
  by_cases ne : u = v
  · rw [ne,xr_diag]; decide
  have le : kept i j d (R u v) ≤ num (side i j) :=
    num_le (fun _ a => a.1.1)
  rw [de_two hu ne,side_count h] at le
  have := inside_le s h hu hv ne
  omega

theorem sig_cap (s : S4 V) (h : Tight i j) (hu : R i j u) (hv : R i j v) (z : V) :
    σ u v z ≤ 39 := by
  by_cases uv : u = v
  · simp [σ,uv]
  by_cases zu : z = u
  · simp [σ,zu]
  by_cases zv : z = v
  · simp [σ,zv]
  have le : cnt i j (T u v z) ≤ num (side i j) :=
    num_le (P := fun w => side i j w ∧ T u v z w) (fun _ a => a.1)
  rw [three_raw hu uv zu zv,side_count h] at le
  have cap : c3 i j u v z ≤ inside i j u v :=
    num_le (P := fun w => R i j w ∧ T u v z w)
      (Q := fun w => R i j w ∧ R u v w) (fun _ a => ⟨a.1,a.2.1⟩)
  have := inside_le s h hu hv uv
  omega

end Local
end EP
#print axioms EP.Local.poly_reduced
#print axioms EP.Local.triple_reduced
#print axioms EP.Local.er_cap
#print axioms EP.Local.xr_cap
#print axioms EP.Local.sig_cap
