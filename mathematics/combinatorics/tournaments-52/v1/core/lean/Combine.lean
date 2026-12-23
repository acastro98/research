import Delete
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

def beta (n k : Nat) : Int :=
  if n < k then 0 else fac (n-k)*5040 / fac (7-k)
def leading (n : Nat) := beta n n * fac n

theorem beta_step (n k : Nat) (lo : 0 < n) (hi : n ≤ 7) (h : k ∈ ranks) :
    beta n k = beta (n-1) k * ((n : Int)-k) + if k=n then beta n n else 0 := by
  have K : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by
    simpa [ranks] using h
  have N : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases K with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases N with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem beta_max {k : Nat} (h : k ∈ ranks) : beta 7 k = 5040 := by
  simp [ranks] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def credit (n : Nat) (j : Int) (L : List α) (F : List α → Int) :=
  tot ranks (fun k => beta n k * (Sample.weight j k * localSum L F k))

theorem credit_max (L : List α) (j : Int) (F : List α → Int) :
    credit 7 j L F = 5040*onSeven j L F := by
  rw [credit,onSeven,←tot_mul]
  apply tot_congr
  intro k hk
  rw [beta_max hk]
  rfl

theorem one_rank (n : Nat) (a : n ≤ 7) :
    tot ranks (fun k => I (k=n)) = 1 := by
  apply atom_one (by decide)
  simp [ranks]; omega

theorem credit_step (j : Int) (L : List α) (F : List α → Int) (n : Nat)
    (lo : 0<n) (hi : n≤7) (size : L.length=n) (d : L.Nodup) :
    credit n j L F = tot L (fun v => credit (n-1) j (dropV L v) F) +
      leading n * (Sample.weight j n * F L) := by
  unfold credit
  rw [tot_swap L, show leading n * (Sample.weight j n * F L) =
      tot ranks (fun k => I (k=n) * (leading n * (Sample.weight j n * F L))) by
        rw [tot_rmul,one_rank n hi,Int.one_mul],←tot_add]
  apply tot_congr
  intro k hk
  dsimp only
  rw [tot_mul,tot_mul,local_delete L d,size,beta_step n k lo hi hk,Int.add_mul]
  congr 1
  · simp only [Int.mul_assoc]
    rw [Int.mul_left_comm ((n:Int)-k)]
  · by_cases eq : k=n
    · subst k
      have h := local_diag L d F
      rw [size] at h
      rw [h,Ipos rfl,Int.one_mul,if_pos rfl,leading]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (Sample.weight j n)]
    · simp [eq,I]

def score (n : Nat) (m : Int) (p : Cert) (L : List α) (r : Rel α) :=
  credit n 1 L (F1 p r) + credit n 2 L (F2 p m r) +
  credit n 3 L (F3 p r) + credit n 4 L (F4 p r)

def top (n : Nat) (m : Int) (p : Cert) (L : List α) (r : Rel α) :=
  leading n * (Sample.weight 1 n * F1 p r L + Sample.weight 2 n * F2 p m r L +
    Sample.weight 3 n * F3 p r L + Sample.weight 4 n * F4 p r L)

theorem score_max (m : Int) (p : Cert) (L : List α) (r : Rel α)
    (lt : score 7 m p L r < 0) :
    onSeven 1 L (F1 p r) + onSeven 2 L (F2 p m r) +
      onSeven 3 L (F3 p r) + onSeven 4 L (F4 p r) < 0 := by
  simp only [score,credit_max] at lt
  omega

theorem credit_nil (j : Int) (w : Sample.weight j 0 = 0) (L : List α) (F : List α → Int) :
    credit 0 j L F = 0 := by
  rw [credit,←tot_zero ranks]
  apply tot_congr
  intro k _
  by_cases e : k=0
  · subst k
    rw [w,Int.zero_mul,Int.mul_zero]
  · simp [beta,Nat.pos_of_ne_zero e]

theorem score_zero (m : Int) (p : Cert) (L : List α) (r : Rel α) :
    score 0 m p L r = 0 := by
  simp only [score,credit_nil 1 (by decide),credit_nil 2 (by decide),
    credit_nil 3 (by decide),credit_nil 4 (by decide),Int.add_zero]

theorem score_step {n : Nat} (m : Int) (p : Cert) (L : List α) (r : Rel α)
    (lo : 0<n) (hi : n≤7) (size : L.length=n) (d : L.Nodup) :
    score n m p L r = tot L (fun v => score (n-1) m p (dropV L v) r) + top n m p L r := by
  simp only [score,top,tot_add,Int.mul_add]
  rw [credit_step 1 L _ n lo hi size d,credit_step 2 L _ n lo hi size d,
      credit_step 3 L _ n lo hi size d,credit_step 4 L _ n lo hi size d]
  omega

theorem across (n : Nat) (m : Int) (p : Cert) {L : List α} {M : List β} {r : Rel α}
    {s : Rel β} {f : α → β} (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup)
    (size : L.length=n) (len : M.length=n) (hi : n≤7) :
    score n m p L r = score n m p M s := by
  induction n generalizing L M with
  | zero => rw [score_zero,score_zero]
  | succ n ih =>
    rw [score_step m p L r (by omega) hi size D,score_step m p M s (by omega) hi len E]
    congr 1
    · apply h.total D E
      intro i A
      exact ih (h.cut A) (dup_drop D i) (dup_drop E (f i))
        (by have := size_drop D A; omega) (by have := size_drop E (h.mem i A); omega) (by omega)
    · unfold top
      rw [h.fst D E,h.snd D E,h.third D E,h.fourth D E]

end
end Audit
end EP
#print axioms EP.Audit.credit_step
#print axioms EP.Audit.score_max
#print axioms EP.Audit.across
