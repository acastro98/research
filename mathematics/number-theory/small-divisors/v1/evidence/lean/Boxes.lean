import Factors

/-!
The finite interval count from spaced boxes. The prime-only antecedent
is Koch (2026), Lemma 2. This version applies to the full groups.
-/
namespace Blocks
open Classical
noncomputable section

/-- Count a label class by the distinct positive differences to its first
    member. If index 0 is absent, apply the same bound to the shifted list. -/
theorem one_class (n : Nat) (f : Nat → Nat) (P : Nat → Prop)
    (diff : ∀ i j, i < j → f i = f j → P (j-i)) (b : Nat) :
    sumN (n+1) (fun i => bit (f i = b)) ≤ 1 + sumN n (fun i => bit (P (i+1))) := by
  induction n generalizing f with
  | zero =>
    simp [sumN,bit]
    split <;> omega
  | succ n ih =>
    rw [Nat.add_comm (n+1) 1,S_split]
    by_cases first : f 0 = b
    · have h : sumN 1 (fun i => bit (f i = b)) = 1 := by simp [sumN,bit,first]
      rw [h]
      apply Nat.add_le_add (Nat.le_refl _)
      apply S_le
      intro i _
      apply bit_mono
      intro eq
      have hp := diff 0 (1+i) (by omega) (first.trans eq.symm)
      simpa only [Nat.sub_zero,Nat.add_comm 1 i] using hp
    have h : sumN 1 (fun i => bit (f i = b)) = 0 := by simp [sumN,bit,first]
    rw [h,Nat.zero_add]
    have shift : ∀ i j, i < j → f (1+i) = f (1+j) → P (j-i) := by
      intro i j ij eq
      have hp := diff (1+i) (1+j) (by omega) eq
      rwa [Nat.add_sub_add_left] at hp
    apply Nat.le_trans (ih (fun i => f (1+i)) shift)
    exact Nat.add_le_add (Nat.le_refl _) (Nat.le_add_right _ _)

theorem many_differences {C : Nat} (T : Nat) (f : Nat → Nat) (P : Nat → Prop)
    (bound : ∀ i, f i < C) (diff : ∀ i j, i < j → f i = f j → P (j-i)) :
    T ≤ sumN (T*C) (fun i => bit (P (i+1))) := by
  let J := T*C
  let h := sumN J (fun i => bit (P (i+1)))
  have count : sumN C (fun b => sumN (J+1) (fun i => bit (f i = b))) = J+1 := by
    rw [S_swap]
    have singles : ∀ i, i < J+1 → sumN C (fun b => bit (f i = b)) = 1 := by
      intro i _
      rw [← S_single (bound i)]
      exact S_congr (fun _ _ => bit_eq eq_comm)
    rw [S_congr (g:=fun _ => 1) singles,S_const,Nat.mul_one]
  by_cases small : h < T
  · have le : sumN C (fun b => sumN (J+1) (fun i => bit (f i = b))) ≤
        sumN C (fun _ => T) :=
      S_le (fun b _ => Nat.le_trans (one_class J f P diff b) (show 1+h ≤ T by omega))
    rw [count,S_const,Nat.mul_comm C T] at le
    exact False.elim (Nat.not_succ_le_self J le)
  exact Nat.le_of_not_lt small

def side (w : Nat) (c : Coord) := 1+w/c.E

def radix (w : Nat) (c : Coord) := (c.M-1)/side w c + 1

def digit (i S w : Nat) (c : Coord) := ((i*(S/c.E)) % c.M) / side w c

def boxes (w : Nat) : List Coord → Nat
  | [] => 1
  | c::cs => radix w c * boxes w cs

def label (i S w : Nat) : List Coord → Nat
  | [] => 0
  | c::cs => digit i S w c + radix w c * label i S w cs

variable {i j S D w s R z : Nat} {cs : List Coord} {c : Coord}

theorem side_pos (w : Nat) (c : Coord) : 0 < side w c := Nat.add_pos_left (by omega) _

theorem digit_bound (hM : 0 < c.M) (i S w : Nat) : digit i S w c < radix w c := by
  let r := i*(S/c.E) % c.M
  have lt : r < c.M := Nat.mod_lt _ hM
  have le : r ≤ c.M-1 := by omega
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (side_pos w c)).mpr
    (Nat.le_trans (Nat.div_mul_le_self r _) le))

theorem label_bound (fit : fits D s cs) (i S w : Nat) :
    label i S w cs < boxes w cs := by
  induction cs with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    obtain ⟨_,pos,_,_,_,tail⟩ := fit
    have d := digit_bound pos i S w
    have h := Nat.mul_le_mul_left (radix w c) (Nat.succ_le_of_lt (ih tail))
    rw [Nat.mul_succ] at h
    rw [label,boxes]
    omega

theorem same_label (hM : 0 < c.M)
    (h : label i S w (c::cs) = label j S w (c::cs)) :
    digit i S w c = digit j S w c ∧ label i S w cs = label j S w cs := by
  rw [label,label] at h
  have rem := congrArg (fun x => x % radix w c) h
  dsimp only at rem
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (digit_bound hM i S w),Nat.mod_eq_of_lt (digit_bound hM j S w)] at rem
  have hpos : 0 < radix w c := Nat.zero_lt_succ _
  refine ⟨rem,Nat.eq_of_mul_eq_mul_left hpos ?_⟩
  omega

theorem box_close {A B b : Nat} (hb : 0 < b) (same : A/b = B/b) : gap A B < b := by
  have ha := Nat.div_add_mod A b
  have hc := Nat.div_add_mod B b
  have := Nat.mod_lt A hb
  have := Nat.mod_lt B hb
  rw [same] at ha
  unfold gap
  omega

theorem step_hit (div : c.E ∣ S) (big : w ≤ S) (length : 2*w ≤ s)
    (lt : i < j) (same : digit i S w c = digit j S w c) :
    Hit ((j-i)*S-w) s (c.E*c.M) := by
  let A := i*(S/c.E)
  let B := j*(S/c.E)
  have he : (B-A)*c.E = (j-i)*S := by
    dsimp [A,B]
    rw [← Nat.mul_sub_right_distrib,Nat.mul_assoc,Nat.div_mul_cancel div]
  have dist : gap (A%c.M) (B%c.M) < 1+w/c.E := box_close (side_pos w c) same
  have tight : gap (A%c.M) (B%c.M)*c.E ≤ w :=
    Nat.le_trans (Nat.mul_le_mul_right _ (show gap (A%c.M) (B%c.M) ≤ w/c.E by omega))
      (Nat.div_mul_le_self _ _)
  have size : w ≤ (B-A)*c.E := by
    rw [he]
    have h := Nat.mul_le_mul_right S (show 1 ≤ j-i by omega)
    rw [Nat.one_mul] at h
    exact Nat.le_trans big h
  have ok := collision_hit (show A ≤ B from Nat.mul_le_mul_right _ (Nat.le_of_lt lt)) size tight
  rw [he,Nat.mul_comm c.M] at ok
  obtain ⟨m,⟨lo,hi⟩,dv⟩ := ok
  exact ⟨m,⟨lo,by omega⟩,dv⟩

theorem equal_labels_meet (fit : fits D s cs) (div : D ∣ S) (big : w ≤ S)
    (length : 2*w ≤ s) (lt : i < j) (same : label i S w cs = label j S w cs) :
    meet ((j-i)*S-w) s cs := by
  induction cs with
  | nil => exact True.intro
  | cons c cs ih =>
    obtain ⟨_,pos,ed,_,_,tail⟩ := fit
    obtain ⟨head,rest⟩ := same_label pos same
    exact ⟨step_hit (Nat.dvd_trans ed div) big length lt head,ih tail rest⟩

/-- At least T distinct good starts among the first T*C grid points.
    S > w+1 ensures that even the first arithmetic start k is at least 2.
    An even length can append a term, as the condition is 2*w ≤ s. -/
theorem witnesses (width : s ≤ z) (sq : R ≤ z*z)
    (div : Q z ∣ S) (big : w+1 < S) (length : 2*w ≤ s) (T : Nat) :
    T ≤ sumN (T*boxes w (entries (Q z) R R))
      (fun i => bit (Covers ((i+1)*S-w) s R)) := by
  have grp := decomposition width sq
  apply many_differences T (fun i => label i S w (entries (Q z) R R))
    (fun n => Covers (n*S-w) s R) (fun i => label_bound grp.fit i S w)
  intro i j lt same
  have h := Nat.mul_le_mul_right S (show 1 ≤ j-i by omega)
  rw [Nat.one_mul] at h
  apply groups_suffice grp _
    (equal_labels_meet grp.fit div (by omega) length lt same)
  exact ⟨(j-i)*S,⟨by omega,by omega⟩,Nat.dvd_trans div (Nat.dvd_mul_left _ _)⟩

#print axioms many_differences
#print axioms step_hit
#print axioms witnesses

theorem ordered_starts (big : w+1 < S) (lt : i < j) :
    1 ≤ (i+1)*S-w-1 ∧ (i+1)*S-w-1 < (j+1)*S-w-1 := by
  have pos : 0 < S := by omega
  have lo := Nat.mul_le_mul_right S (show 1 ≤ i+1 by omega)
  rw [Nat.one_mul] at lo
  have inc := Nat.mul_lt_mul_of_pos_right (show i+1 < j+1 by omega) pos
  omega

#print axioms ordered_starts

end
end Blocks
