import Weights
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def S4 (A : Type) [Game A] :=
  ∀ P : A → Prop, num P = 4 → ∃ w, ∀ i, P i → w ▷ i

def D (i j : V) := j ▷ i
def R (i j k : V) := k ▷ i ∧ k ▷ j
def T (i j k l : V) := R i j l ∧ l ▷ k
def inn (P : V → Prop) (i : V) := num (fun j => P j ∧ j ▷ i)

def Tight (i j : V) := i ≠ j ∧ num (R i j) = 11
def Arc (i j : V) := i ▷ j ∧ Tight i j
def e (i : V) := num (D i) - 25
def x (i j : V) := num (R i j) - 12 - I (j = i) * (13 + e i)
def X (i : V) (P : V → Prop) := wt P (x i)
def High (i : V) := e i > 0
def Low (i : V) := e i = 0
def J (i j : V) := wt (R i j) e
def g (i j : V) := num (fun k => R i j k ∧ High k)
def H (A : Type) [Game A] :=
  ∀ i j : A, Tight i j → 10 ≤ J i j ∧ 18 ≤ J i j + g i j

theorem full_num : num (fun _ : V => True) = 52 := by
  unfold num
  simp only [Ipos True.intro, constSum, Int.mul_one]

theorem S4_le (s : S4 V) (P : V → Prop) (h : num P ≤ 4) :
    ∃ w, ∀ i, P i → w ▷ i := by
  have aux (n : Nat) (Q : V → Prop) (hQ : num Q + n = 4) : ∃ w, ∀ i, Q i → w ▷ i := by
    induction n generalizing Q with
    | zero => exact s Q (by omega)
    | succ n ih =>
      have lt : num Q < num (fun _ : V => True) := by rw [full_num]; omega
      obtain ⟨i,_,hi⟩ := pick_out lt
      obtain ⟨w, hw⟩ := ih (fun j => Q j ∨ j = i) (by rw [one_more hi]; omega)
      exact ⟨w,fun j hj => hw j (.inl hj)⟩
  exact aux (4 - num P).toNat P (by omega)

theorem common_in_R (s : S4 V) (i j k l : V) :
    1 ≤ num (fun m => R i j m ∧ R k l m) := by
  let A := fun u => u = i ∨ u = j ∨ u = k ∨ u = l
  have four : num A ≤ 4 := by
    calc
      _ ≤ num (fun u => u = i) + num (fun u => u = j) +
          num (fun u => u = k) + num (fun u => u = l) := by
        unfold num A
        rw [← addSum, ← addSum, ← addSum]
        apply monoSum
        intro u
        unfold I
        grind
      _ = 4 := by simp only [num_point]; omega
  obtain ⟨v,hv⟩ := S4_le s A four
  have h : R i j v ∧ R k l v := ⟨⟨hv i (.inl rfl),hv j (.inr (.inl rfl))⟩,
    hv k (.inr (.inr (.inl rfl))), hv l (.inr (.inr (.inr rfl)))⟩
  exact num_ge h

theorem triple_min (s : S4 V) (i j k : V) : 5 ≤ num (T i j k) := by
  apply byContradiction
  intro small
  obtain ⟨w, hw⟩ := S4_le s (T i j k) (by omega)
  have pos := common_in_R s i j k w
  obtain ⟨v,hij,hk,hw'⟩ := pick (by exact pos : 0 < num (fun m => R i j m ∧ R k w m))
  exact rev (hw v ⟨hij,hk⟩) hw'

theorem internal (P : V → Prop) :
    2 * wt P (inn P) = num P * (num P - 1) := by
  have hs := wins_sum P P
  rw [num_congr (P := fun i => P i ∧ P i) (Q := P) (fun _ => and_self_iff)] at hs
  unfold inn
  rw [Int.mul_sub, Int.mul_one, ← hs]
  omega

theorem min_internal {P : V → Prop} {d : Int} (hp : 0 < num P)
    (bound : ∀ i, P i → d ≤ inn P i) : 2*d + 1 ≤ num P := by
  have lo := wt_lower bound
  have ar := internal P
  have h : num P * (2*d) ≤ num P * (num P - 1) := by
    rw [← ar, Int.mul_comm 2 d, ← Int.mul_assoc]; omega
  have := Int.le_of_mul_le_mul_left h hp
  omega

theorem regular_internal {P : V → Prop} {d : Int} (size : num P = 2*d + 1)
    (bound : ∀ i, P i → d ≤ inn P i) {i : V} (hi : P i) : inn P i = d := by
  apply point_lower bound _ hi
  have ar := internal P
  rw [show num P - 1 = d*2 by omega, ← Int.mul_assoc] at ar
  omega

theorem pair_min (s : S4 V) (i j : V) : 11 ≤ num (R i j) := by
  have : 0 < num (R i j) := by
    have := num_le (P := T i j i) (Q := R i j) (fun _ h => h.1)
    have := triple_min s i j i
    omega
  exact min_internal (d := 5) this (fun k _ => triple_min s i j k)

theorem tight_reg (s : S4 V) {i j : V} (h : Tight i j) {k : V} (hk : R i j k) :
    inn (R i j) k = 5 :=
  regular_internal (d := 5) h.2 (fun r _ => triple_min s i j r) hk

end EP
#print axioms EP.triple_min
#print axioms EP.pair_min
#print axioms EP.tight_reg
#print axioms EP.common_in_R
