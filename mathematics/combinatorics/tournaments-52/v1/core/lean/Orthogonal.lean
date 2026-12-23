import NoTight
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}

theorem sign_pair (d : i ≠ j) :
    allsum (fun k => sign i k * sign j k) = 4*x i j - 2*e i - 2*e j := by
  simp only [fun k => signMul i j k d, addSum,subSum,mulSum,constSum]
  rw [show allsum (fun k => I (k = i)) = 1 from num_point i,
      show allsum (fun k => I (k = j)) = 1 from num_point j]
  change 2*num (R i j) + 2*num (Victims i j) - 52*1 + 1 + 1 = _
  rw [common_out d, xoff d]; omega

theorem dot_col (n : NullRows V) (h : High i) :
    allsum (fun k => sign i k * col k) = num (Quiet (V := V)) * (-2 * e i) := by
  have step (k : V) :
      sign i k * col k = wt Quiet (fun j => sign i k * sign j k) := by
    unfold col; rw [wt_mul]
  rw [congrSum step,swap_mixed Quiet (fun j k => sign i k * sign j k)]
  rw [← wt_const (Quiet (V := V)) (-2*e i)]
  apply wt_congr
  intro j q
  have ne : i ≠ j := by
    intro eq
    subst i; exact lo_not q.1 h
  rw [sign_pair ne, xflip, n _ _ q.1, show e j = 0 from q.1]
  omega

theorem five_sq (a b : Int) :
    (5*a+b)*(5*a+b) = 25*(a*a)+10*(a*b)+(b*b) := by grind

theorem col_bound (b : Base V) (r : NullRows V) (hi : High i) :
    0 ≤ 1275 + 10 * (num (Quiet (V := V)) * (-2 * e i)) + num (Quiet (V := V))*51 := by
  have pos := sumNonneg (V := V) (fun k => square_nonneg (5*sign i k+col k))
  simp only [five_sq,addSum,mulSum] at pos
  rw [dot_col r hi,norm_all b] at pos
  simp only [signSq,subSum,constSum] at pos
  rw [show allsum (fun k => I (k = i)) = 1 from num_point i] at pos
  omega

theorem sep_small (b : Base V) (n : Separated V) (r : NullRows V) : smallLaw V := by
  refine ⟨fun i => ⟨b.mn i,?_⟩,r⟩
  apply byContradiction
  intro over
  have h : High i := by unfold High; omega
  have t := sep_size b n
  have := bonus_one b i
  have wt := col_bound b r h
  have lim := Int.mul_le_mul_of_nonneg_left (show -2 * e i ≤ -10 by omega)
    (num_nn (Quiet (V := V)))
  omega

theorem support_split (s : S4 V) (n : Separated V) :
    (∀ i j : V, 0 ≤ x i j) ∧ (smallLaw V ∨ largeLaw V) := by
  have b := sep_base s n
  refine ⟨fun i j => nonnegX s (n i j),?_⟩
  exact (sep_first b n).imp_left (sep_small b n)

end EP
#check EP.support_split
#print axioms EP.support_split
