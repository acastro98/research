import Clean
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def Q (u : V) := ∀ p : V, Quiet p → p ▷ u
def sign (u v : V) := I (u ▷ v) - I (v ▷ u)
def col (u : V) := wt Quiet (fun p => sign p u)

variable {i j p u y : V}

theorem quiet_nn (h : Base V) (q : Quiet p) (u : V) : 0 ≤ x p u :=
  nonnegX h.s ((quiet_clean h q).2 u)

theorem clean_X (h : Base V) (q : Quiet p) (P : V → Prop) : 0 ≤ X p P :=
  wt_nn (fun u _ => quiet_nn h q u)

theorem equal_quiet (h : Base V) (q : Quiet p) (r : Quiet y) :
    x p y = 0 ∧ X p (D y) = 0 := by
  by_cases ne : p = y
  · subst y; exact ⟨xdiag _,low_in q.1⟩
  have := count_x p y ne q.1 r.1
  have := clean_X h q (D y)
  have := clean_X h r (D p)
  have := quiet_nn h q y
  omega

theorem positive_Q (h : Base V) (q : Quiet p) (xu : 0 < x p u) : Q u := by
  intro y r
  rcases game y u with e|w|w
  · subst u; have := (equal_quiet h q r).1; omega
  · exact w
  · have z : x p u ≤ X p (D y) :=
      leWt (P := D y) (f := x p) (fun v _ => quiet_nn h q v) w
    have := (equal_quiet h q r).2
    omega

theorem Q_not_quiet (q : Q u) : ¬Quiet u := fun h => loop u (q u h)
theorem Q_com (qu : Q i) (qv : Q j) : num (Quiet (V := V)) ≤ num (R i j) :=
  num_le (fun p a => ⟨qu p a,qv p a⟩)

theorem signSq (i u : V) : sign i u * sign i u = 1 - I (u = i) := by
  rcases game i u with ne|w|w
  · subst u; simp [sign,I]
  · simp [sign,I,w,rev w,Ne.symm (diff w)]
  · simp [sign,I,w,rev w,diff w]

theorem signMul (i j k : V) (ne : i ≠ j) :
    sign i k * sign j k =
    2*I (R i j k) + 2*I (Victims i j k) - 1 + I (k = i) + I (k = j) := by
  by_cases a : k = i
  · subst k
    simp [sign,I,Victims,R,loop,ne]
  by_cases b : k = j
  · subst k
    simp [sign,I,Victims,R,loop,Ne.symm ne]
  rcases G.total a with m|m <;> rcases G.total b with n|n <;>
    simp [sign,I,Victims,R,a,b,m,n,rev m,rev n] <;> omega

theorem orthogonal (h : Base V) (q : Quiet i) (r : Quiet j) :
    allsum (fun k => sign i k * sign j k) = I (j = i) * 51 := by
  by_cases ne : i = j
  · subst j
    simp only [signSq,subSum,constSum,Ipos rfl,Ipos True.intro,Int.one_mul]
    rw [show allsum (fun k => I (k = i)) = 1 from num_point i]
    omega
  · have eq := (equal_quiet h q r).1
    have ra := common_out ne
    rw [eq,show e i = 0 from q.1,show e j = 0 from r.1] at ra
    rw [xoff ne] at eq
    simp only [fun k => signMul i j k ne, addSum,subSum,mulSum,constSum]
    rw [Ineg (Ne.symm ne),Int.zero_mul,
      show allsum (fun k => I (k = i)) = 1 from num_point i,
      show allsum (fun k => I (k = j)) = 1 from num_point j]
    change 2*num (R i j) + 2*num (Victims i j) - 52*1 + 1 + 1 = 0
    omega

theorem swap_mixed (P : V → Prop) (f : V → V → Int) :
    allsum (fun k => wt P (fun i => f i k)) =
    wt P (fun i => allsum (f i)) := by
  unfold wt
  rw [swapSum]
  simp only [mulSum]

theorem norm_all (h : Base V) :
    allsum (fun k : V => col k * col k) = num (Quiet (V := V)) * 51 := by
  let row := fun i k : V => sign i k * col k
  have id (k : V) : col k * col k = wt Quiet (fun i => row i k) := by
    unfold row
    rw [wt_rmul]; rfl
  have unit (i : V) (hi : Quiet i) : allsum (row i) = 51 := by
    have sub (k : V) : row i k = wt Quiet (fun j => sign i k * sign j k) := by
      unfold row
      rw [wt_mul]; rfl
    rw [show row i = _ from funext sub, swap_mixed Quiet (fun j k => sign i k * sign j k)]
    rw [wt_congr (P := Quiet) (f := fun j => allsum (fun k => sign i k * sign j k))
      (g := fun j => I (j = i) * 51) (fun _ hj => orthogonal h hi hj),
      wt_rmul, wt_point,Ipos hi,Int.one_mul]
  rw [congrSum id, swap_mixed Quiet row, wt_congr unit,wt_const]

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have a : 0 ≤ -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg a a

theorem Q_bound (h : Base V) : num (Q (V := V)) ≤ 2 := by
  let c := num (Quiet (V := V))
  have pos : 18 ≤ c := by
    have := quiet_min h
    have := bonus_nn h
    unfold c; omega
  have weight (u : V) (qu : Q u) : col u * col u = c * c := by
    have one : col u = c := by
      unfold col
      rw [wt_congr (P := Quiet) (f := fun p => sign p u) (g := fun _ => 1)
        (by intro p hp; exact (by simp [sign,I,qu p hp,rev (qu p hp)])),
        wt_const,Int.mul_one]
    rw [one]
  have bounded := wt_mono_all (P := Q) (f := fun k : V => col k * col k)
    (fun k => square_nonneg _)
  rw [wt_congr (P := Q) (f := fun k : V => col k * col k) weight, wt_const,
    norm_all h, ← Int.mul_assoc, Int.mul_comm (num (Quiet (V := V))) 51] at bounded
  have val : num (Q (V := V)) * c ≤ 51 := Int.le_of_mul_le_mul_right bounded (by change 0 < c; omega)
  apply byContradiction
  intro over
  have := Int.mul_le_mul_of_nonneg_right (a := 3) (b := num (Q (V := V))) (by omega)
    (show 0 ≤ c by omega)
  omega

end EP
#print axioms EP.positive_Q
#print axioms EP.Q_bound
