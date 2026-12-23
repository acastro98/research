import Basic
set_option autoImplicit false
namespace EP.Price

-- V is the type of variables, F that of families, R that of equations.
variable {V F R : Type}

def box (w l u : Int) := max (w*l) (w*u)

theorem boxBound {x l u : Int} (w : Int) (lo : l ≤ x) (hi : x ≤ u) :
    w*x ≤ box w l u := by
  by_cases h : w ≤ 0
  · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left h lo) (Int.le_max_left _ _)
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hi (by omega)) (Int.le_max_right _ _)

def cap (v : List V) (w l u : V → Int) (m p : Int) :=
  p*m + tot v (fun i => box (w i - p) (l i) (u i))

theorem budget (v : List V) (w l u x : V → Int) (m p : Int)
    (lo : ∀ i, l i ≤ x i) (hi : ∀ i, x i ≤ u i) (mass : tot v x = m) :
    tot v (fun i => w i * x i) ≤ cap v w l u m p ∧
    ∀ i ∈ v, box (w i - p) (l i) (u i) - (w i - p)*x i ≤
      cap v w l u m p - tot v (fun i => w i*x i) := by
  have bound : ∀ i ∈ v, (w i - p) * x i ≤ box (w i - p) (l i) (u i) :=
    fun i _ => boxBound _ (lo i) (hi i)
  have reduce : tot v (fun i => (w i - p) * x i) =
      tot v (fun i => w i*x i) - p*m := by
    simp only [Int.sub_mul, tot_sub, tot_mul, mass]
  have ok := tot_mono v bound
  rw [reduce] at ok
  unfold cap
  constructor
  · omega
  · intro i h
    have H := single_loss v bound h
    rw [reduce] at H
    omega

-- Use a list of lists for the matrix columns so the hypotheses are only the
-- original equations, coordinate intervals and family masses.
theorem reweight (rows : List R) (families : List F) (vars : F → List V)
    (A : R → V → Int) (b c : R → Int) (x : V → Int)
    (eq : ∀ r ∈ rows,
        tot families (fun h => tot (vars h) (fun i => A r i * x i)) = b r) :
    tot rows (fun r => c r * b r) =
    tot families (fun h => tot (vars h) (fun i =>
      tot rows (fun r => c r * A r i) * x i)) := by
  calc
    _ = tot rows (fun r => tot families (fun h =>
          tot (vars h) (fun i => (c r * A r i) * x i))) := by
        apply tot_congr
        intro r hr
        simp only [Int.mul_assoc, tot_mul, eq r hr]
    _ = _ := by
        rw [tot_swap]
        apply tot_congr
        intro h _
        rw [tot_swap, ← show (fun i => tot rows (fun r => c r * A r i * x i)) =
          (fun i => tot rows (fun r => c r * A r i) * x i) by
            funext i; exact tot_rmul rows (x i) _]

def limit (families : List F) (vars : F → List V) (w l u : V → Int) (m p : F → Int) :=
  tot families (fun h => cap (vars h) w l u (m h) (p h))

theorem full (rows : List R) (families : List F) (vars : F → List V)
    (A : R → V → Int) (b c : R → Int) (m p : F → Int) (l u x : V → Int)
    (lo : ∀ i, l i ≤ x i) (hi : ∀ i, x i ≤ u i)
    (mass : ∀ h ∈ families, tot (vars h) x = m h)
    (eq : ∀ r ∈ rows,
        tot families (fun h => tot (vars h) (fun i => A r i * x i)) = b r) :
    let w := fun i => tot rows (fun r => c r * A r i)
    let slack := limit families vars w l u m p - tot rows (fun r => c r * b r)
    0 ≤ slack ∧ ∀ h ∈ families, ∀ i ∈ vars h,
      box (w i - p h) (l i) (u i) - (w i - p h)*x i ≤ slack := by
  dsimp only
  rw [reweight rows families vars A b c x eq]
  let w := fun i => tot rows (fun r => c r * A r i)
  have ok := fun h hh => budget (vars h) w l u x (m h) (p h) lo hi (mass h hh)
  have H := fun h hh => (ok h hh).1
  unfold limit
  exact ⟨Int.sub_nonneg.mpr (tot_mono families H),
    fun h hh i hi' => Int.le_trans ((ok h hh).2 i hi') (single_loss families H hh)⟩

theorem lower {w l u x slack : Int} (hw : 0 < w)
    (loss : box w l u - w*x ≤ slack) : u - slack/w ≤ x := by
  have hu : w*u ≤ box w l u := Int.le_max_right _ _
  have H : u - x ≤ slack / w := by
    apply Int.le_ediv_of_mul_le hw
    rw [Int.mul_comm, Int.mul_sub]
    omega
  omega

theorem upper {w l u x slack : Int} (hw : w < 0)
    (loss : box w l u - w*x ≤ slack) : x ≤ l + slack/(-w) := by
  have hl : w*l ≤ box w l u := Int.le_max_left _ _
  have H : x - l ≤ slack / (-w) := by
    apply Int.le_ediv_of_mul_le (by omega)
    rw [Int.mul_comm, Int.neg_mul, Int.mul_sub]
    omega
  omega

theorem branch (x k : Int) (l : x ≤ k → False) (r : x ≥ k+1 → False) : False := by
  by_cases hk : x ≤ k
  · exact l hk
  · exact r (by omega)

end EP.Price
#print axioms EP.Price.full
#print axioms EP.Price.lower
#print axioms EP.Price.upper
#print axioms EP.Price.branch
