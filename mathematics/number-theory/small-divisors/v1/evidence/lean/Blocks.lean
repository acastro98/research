import Lean

/-!
Elementary implications used for intervals meeting every small modulus.
Lean 4.8.0, using the core library only. Natural endpoints include zero.
The number of entries in [k,k+s] is s+1. A multiple must lie in the interval.
-/
namespace Blocks

def InBlock (k s m : Nat) : Prop := k ≤ m ∧ m ≤ k+s

def Hit (k s d : Nat) : Prop := ∃ m, InBlock k s m ∧ d ∣ m

def Covers (k s R : Nat) : Prop := ∀ d, 0 < d → d ≤ R → Hit k s d

def Q : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (Q n) (n+1)

theorem Q_pos (n : Nat) : 0 < Q n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ih) (Nat.succ_ne_zero n))

theorem Q_dvd_iff {n m : Nat} :
    Q n ∣ m ↔ ∀ d, 0 < d → d ≤ n → d ∣ m := by
  induction n with
  | zero =>
      constructor
      · intro _ d hd hd'
        omega
      · intro _
        exact Nat.one_dvd _
  | succ n ih =>
      constructor
      · intro h d hd hdn
        by_cases he : d = n+1
        · subst d
          exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) h
        exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h) d hd (by omega)
      · intro f
        exact Nat.lcm_dvd (ih.mpr fun d hd hdn => f d hd (by omega))
          (f (n+1) (by omega) (by omega))

theorem divides_Q {n d : Nat} (hd : 0 < d) (hn : d ≤ n) : d ∣ Q n :=
  Q_dvd_iff.mp (Nat.dvd_refl _) d hd hn

variable {k s m n d e R h u J : Nat}

/-- A test using the right endpoint, with both ends included. -/
theorem hit_iff_mod (hd : 0 < d) : Hit k s d ↔ (k+s)%d ≤ s := by
  constructor
  · rintro ⟨m, ⟨hm,hm'⟩, ⟨t,rfl⟩⟩
    have ht := (Nat.le_div_iff_mul_le hd).mpr (show t*d ≤ k+s from
      by rw [Nat.mul_comm]; exact hm')
    have := Nat.mul_le_mul_left d ht
    have := Nat.mod_add_div (k+s) d
    omega
  · intro hm
    have := Nat.mod_add_div (k+s) d
    exact ⟨d*((k+s)/d), ⟨by omega,by omega⟩, Nat.dvd_mul_right _ _⟩

theorem unique_hit (hs : s < d) (hm : InBlock k s m) (hn : InBlock k s n)
    (dm : d ∣ m) (dn : d ∣ n) : m = n := by
  unfold InBlock at *
  by_cases lt : m < n
  · have := Nat.le_of_dvd (show 0 < n-m by omega) (Nat.dvd_sub (by omega) dn dm)
    omega
  by_cases gt : n < m
  · have := Nat.le_of_dvd (show 0 < m-n by omega) (Nat.dvd_sub (by omega) dm dn)
    omega
  omega

/-- The entire group d,2d,...,hd has a hit at one and the same member
    when d exceeds the width. No primality or coprimality is needed. -/
theorem group_iff (hs : s < d) (hh : 0 < h) :
    (∀ j, 0 < j → j ≤ h → Hit k s (d*j)) ↔ Hit k s (d*Q h) := by
  constructor
  · intro f
    have one : Hit k s d := by simpa using f 1 (by omega) hh
    obtain ⟨m, hm, ⟨t,rfl⟩⟩ := one
    refine ⟨d*t, hm, Nat.mul_dvd_mul_left d (Q_dvd_iff.mpr ?_)⟩
    intro j hj hjh
    obtain ⟨n, hn, hdj⟩ := f j hj hjh
    have he := unique_hit hs hm hn (Nat.dvd_mul_right d t)
      (Nat.dvd_trans (Nat.dvd_mul_right d j) hdj)
    rw [← he] at hdj
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) hdj
  · rintro ⟨m,hm,hd⟩ j hj hjh
    exact ⟨m,hm,Nat.dvd_trans (Nat.mul_dvd_mul_left d (divides_Q hj hjh)) hd⟩

theorem grouped_hit (F : Covers k s R) (hs : s < d) (hh : 0 < h)
    (hR : d*h ≤ R) : Hit k s (d*Q h) := by
  apply (group_iff hs hh).mp
  intro j hj hjh
  exact F _ (Nat.mul_pos (by omega) hj)
    (Nat.le_trans (Nat.mul_le_mul_left d hjh) hR)

/-- A multiple of d strictly above s and no larger than s+d. -/
theorem next_multiple (s : Nat) (hd : 0 < d) :
    ∃ t, s < t ∧ t ≤ s+d ∧ d ∣ t := by
  have := Nat.mod_add_div s d
  have := Nat.mod_lt s hd
  refine ⟨d*(s/d)+d, by omega, by omega, ?_⟩
  exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)

/-- Common member, including what can still be forced if s < u < 2s. -/
theorem common_member (F : Covers k s R) (hh : 0 < h)
    (height : s < Q h) (hu : s < u) (bound : u*h ≤ R) :
    ∃ m, InBlock k s m ∧ Q h ∣ m ∧
      (∀ d, s < d → d ≤ u → d*Q h ∣ m) ∧ Q (u-s) ∣ m := by
  obtain ⟨m,hm,hM⟩ := grouped_hit F hu hh bound
  have base := Nat.dvd_trans (Nat.dvd_mul_left _ _) hM
  have all : ∀ d, s < d → d ≤ u → d*Q h ∣ m := by
    intro d ds du
    obtain ⟨n,hn,hN⟩ := grouped_hit F ds hh (Nat.le_trans (Nat.mul_le_mul_right h du) bound)
    have he := unique_hit height hm hn base (Nat.dvd_trans (Nat.dvd_mul_left _ _) hN)
    rw [he]
    exact hN
  refine ⟨m,hm,base,all,Q_dvd_iff.mpr ?_⟩
  intro d hd hdu
  obtain ⟨t,ht,ht',dt⟩ := next_multiple s hd
  exact Nat.dvd_trans dt (Nat.dvd_trans (Nat.dvd_mul_right t _) (all t ht (by omega)))

/-- The exact-count regime. The weaker inequality u > s would not suffice. -/
theorem full_member (F : Covers k s R) (hh : 0 < h)
    (height : s < Q h) (hu : s < u) (twice : 2*s ≤ u) (bound : u*h ≤ R) :
    ∃ m, InBlock k s m ∧ Q u ∣ m ∧
      (∀ n, InBlock k s n → Q u ∣ n → n = m) := by
  obtain ⟨m,hm,_,all,lo⟩ := common_member F hh height hu bound
  have hm' : Q u ∣ m := by
    apply Q_dvd_iff.mpr
    intro d hd hdu
    by_cases ds : s < d
    · exact Nat.dvd_trans (Nat.dvd_mul_right d _) (all d ds hdu)
    exact Q_dvd_iff.mp lo d hd (by omega)
  have size := Nat.le_of_dvd (Q_pos u) (divides_Q (show 0 < u by omega) (Nat.le_refl u))
  exact ⟨m,hm,hm',fun _ hn hn' => unique_hit (by omega) hn hm hn' hm'⟩

/-- Absolute value of a signed offset, retaining both positions as arguments. -/
def gap (m n : Nat) := (m-n)+(n-m)

theorem gap_dvd {j : Nat} (h1 : j ∣ m) (h2 : j ∣ n) : j ∣ gap m n := by
  unfold gap
  by_cases le : n ≤ m
  · rw [Nat.sub_eq_zero_of_le le, Nat.add_zero]
    exact Nat.dvd_sub le h1 h2
  rw [Nat.sub_eq_zero_of_le (by omega : m ≤ n), Nat.zero_add]
  exact Nat.dvd_sub (by omega) h2 h1

theorem gap_range (hm : InBlock k s m) (hn : InBlock k s n)
    (miss : ¬ d ∣ m) (hit : d ∣ n) : 0 < gap m n ∧ gap m n ≤ s := by
  have ne : m ≠ n := fun h => miss (h.symm ▸ hit)
  unfold InBlock at hm hn
  unfold gap
  omega

/-- Each obligation j must be visible on a nonzero offset of a d-multiple. -/
theorem exception_cover (F : Covers k s R) (hm : InBlock k s m)
    (hd : 0 < d) (miss : ¬ d ∣ m) (limit : d*J ≤ R) (base : Q J ∣ m) :
    ∀ j, 0 < j → j ≤ J → ∃ n, InBlock k s n ∧ d ∣ n ∧
        0 < gap m n ∧ gap m n ≤ s ∧ j ∣ gap m n := by
  intro j hj hjJ
  obtain ⟨n,hn,djn⟩ := F _ (Nat.mul_pos hd hj)
    (Nat.le_trans (Nat.mul_le_mul_left d hjJ) limit)
  have dn := Nat.dvd_trans (Nat.dvd_mul_right _ _) djn
  have r := gap_range hm hn miss dn
  exact ⟨n,hn,dn,r.1,r.2,gap_dvd (Q_dvd_iff.mp base _ hj hjJ)
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) djn)⟩

/-- Two distinct hits imply the next d-multiple after the earlier hit is present. -/
theorem next_in (hm : InBlock k s m) (hn : InBlock k s n)
    (dm : d ∣ m) (dn : d ∣ n) (lt : m < n) :
    InBlock k s (m+d) ∧ d ∣ m+d := by
  have := Nat.le_of_dvd (show 0 < n-m by omega) (Nat.dvd_sub (by omega) dn dm)
  unfold InBlock at *
  exact ⟨⟨by omega,by omega⟩, Nat.dvd_add dm (Nat.dvd_refl _)⟩

/-- Exceptions have two adjacent d-multiples. In the increasing list of
    all such multiples the first gap therefore identifies d. -/
theorem exception_pair (F : Covers k s R) (hm : InBlock k s m)
    (hd : 0 < d) (miss : ¬ d ∣ m) (limit : d*J ≤ R) (base : Q J ∣ m)
    (pos : 0 < J) (large : s < Q J) :
    ∃ t, InBlock k s t ∧ d ∣ t ∧ InBlock k s (t+d) ∧ d ∣ t+d := by
  have f := exception_cover F hm hd miss limit base
  obtain ⟨a,ha,da,ga,gs,_⟩ := f 1 (by omega) pos
  by_cases sole : ∀ t, InBlock k s t → d ∣ t → t = a
  · have many : Q J ∣ gap m a := by
      apply Q_dvd_iff.mpr
      intro j hj hjJ
      obtain ⟨b,hb,db,_,_,jb⟩ := f j hj hjJ
      rw [sole b hb db] at jb
      exact jb
    have := Nat.le_of_dvd ga many
    omega
  apply Classical.byContradiction
  intro none
  apply sole
  intro b hb db
  by_cases lt : b < a
  · exact False.elim (none ⟨b,hb,db,next_in hb ha db da lt⟩)
  by_cases gt : a < b
  · exact False.elim (none ⟨a,ha,da,next_in ha hb da db gt⟩)
  omega

/-- A collision at one grouped coordinate. A and B are the two
    ordered sample quotients after division by the cofactor L.
    Both signs of the residue difference are permitted. -/
theorem collision_hit {A B p L w : Nat}
    (ordered : A ≤ B) (size : w ≤ (B-A)*L)
    (close : gap (A%p) (B%p) * L ≤ w) :
    Hit ((B-A)*L - w) (2*w) (p*L) := by
  let a := (A/p)*p
  let b := (B/p)*p
  have ha : a*L + (A%p)*L = A*L := by
    dsimp [a]
    rw [← Nat.add_mul, Nat.mul_comm (A/p) p, Nat.div_add_mod]
  have hb : b*L + (B%p)*L = B*L := by
    dsimp [b]
    rw [← Nat.add_mul, Nat.mul_comm (B/p) p, Nat.div_add_mod]
  have le : a ≤ b := by
    by_cases zero : p = 0
    · simp [a,b,zero]
    apply Nat.mul_le_mul_right
    exact (Nat.le_div_iff_mul_le (by omega : p > 0)).mpr
      (Nat.le_trans (Nat.div_mul_le_self A p) ordered)
  have he : (b-a)*L = b*L-a*L := Nat.mul_sub_right_distrib _ _ _
  have he' : (B-A)*L = B*L-A*L := Nat.mul_sub_right_distrib _ _ _
  unfold gap at close
  rw [Nat.add_mul, Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at close
  refine ⟨(b-a)*L, ⟨by omega,by omega⟩, ?_⟩
  exact Nat.mul_dvd_mul_right
    (Nat.dvd_sub le (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)) _

/-- All obligations in one coordinate follow from a collision. -/
theorem collision_group {A B p w : Nat} (ordered : A ≤ B)
    (size : w ≤ (B-A)*Q h) (close : gap (A%p) (B%p)*Q h ≤ w)
    (large : 2*w < p) (pos : 0 < h) :
    ∀ j, 0 < j → j ≤ h → Hit ((B-A)*Q h-w) (2*w) (p*j) :=
  (group_iff large pos).mpr (collision_hit ordered size close)

#print axioms hit_iff_mod
#print axioms group_iff
#print axioms common_member
#print axioms full_member
#print axioms exception_cover
#print axioms exception_pair
#print axioms collision_group

end Blocks
