import Blocks
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Alternate
variable {V : Type} [G : Game V] {p u v : V}

-- A tail spends one of its twelve wins on u. Other members have at most eleven.
theorem at_most_eleven (m : Small p) (a : absent p u) (hv : rest p u v) : occ p v ≤ 11 := by
  have n : ¬ front p u := fun h => (Int.ne_of_gt a.1.2) h.2
  have paid : occ p v + I (front p v) ≤ won (D p) v := by
    have e : wt (fun i => i = u) (fun _ => I (front p v)) = I (front p v) := by
      rw [wt_const,num_point,Int.one_mul]
    rw [←e]
    unfold occ wt won num
    rw [←addSum]
    apply monoSum
    intro i
    have c : front p i → R i p v → (D p i ∧ v ▷ i) := fun h t => ⟨h.1,t.1⟩
    have d : i = u → front p v → (D p i ∧ v ▷ i) := by
      rintro rfl w; exact ⟨a.1.1,a.2 v w⟩
    rw [← Iand, ← Iand]
    unfold I
    grind
  have W := won_identity (D p) v
  rw [Ipos hv.1,m.size] at W
  have K := k_nn m.s p v
  by_cases z : k p v = 0
  · rw [Ipos (show front p v from ⟨hv.1,z⟩)] at paid
    unfold k at z
    omega
  · unfold k at z K
    have := Inonneg (front p v)
    omega

theorem consecutive (t : Int) : 0 ≤ t*(t-1) := by
  by_cases a : t ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos a (by omega)
  exact Int.mul_nonneg (by omega) (by omega)

theorem elementary (a b : Int) (small : a ≤ 11) (pos : 0 ≤ b) :
    4*(a*b+a*(b+I (0<b))) ≤ 90*b + 3*(a*a-13*a+42) := by
  by_cases h : 0 < b
  · rw [Ipos h]
    have x : 0 ≤ (a-8)*(a-9) := by simpa [Int.sub_sub] using consecutive (a-8)
    have y : 0 ≤ (90-8*a)*(b-1) := Int.mul_nonneg (by omega) (by omega)
    have eq : 90*b+3*(a*a-13*a+42)-4*(a*b+a*(b+1)) =
        3*((a-8)*(a-9))+(90-8*a)*(b-1) := by grind
    omega
  · rw [Ineg h,show b=0 by omega]
    have x : 0 ≤ (a-6)*(a-7) := by simpa [Int.sub_sub] using consecutive (a-6)
    have eq : (a-6)*(a-7) = a*a-13*a+42 := by grind
    simp only [Int.add_zero,Int.mul_zero];omega

theorem no_small (m : Small p) : False := by
  obtain ⟨u,a⟩ := absent_exists m
  have bound := front_bounds m a
  obtain ⟨sz,fw⟩ := rest_info m a
  have localBound : ∀ v, rest p u v →
      4*(occ p v*e v+occ p v*weight v) ≤
      90*e v+3*((occ p v*occ p v)-13*occ p v+42) :=
    fun v hv => elementary _ _ (at_most_eleven m a hv) (rest_nn m a hv)
  have total := wt_le localBound
  rw [wt_mul,wt_add,wt_add,wt_mul,wt_mul,wt_add,wt_sub,wt_mul,wt_const,
    sz,occ_total a,occ_squares m a] at total
  have demand := occ_lower m a
  have opt : num (front p)=14 ∨ num (front p)=15 ∨ num (front p)=16 := by omega
  rcases opt with q|q|q <;> rw [q] at total fw demand <;> omega

theorem minimum_from_H (s : S4 V) (hs : H V) (i : V) : 25 ≤ num (D i) := by
  have h := at_least_24 s hs i
  apply byContradiction
  intro small
  exact no_small (p := i) ⟨s,hs,by omega⟩

end EP.Alternate
#print axioms EP.Alternate.at_most_eleven
#print axioms EP.Alternate.elementary
#print axioms EP.Alternate.minimum_from_H
