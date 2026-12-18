import Exceptions

/-!
Prime powers in the paper. We only need that a minimal nondivisor is a
prime power and that the top powers through J form a coprime list of
length pi(J) and product Q(J). This file proves both without Mathlib.
-/
namespace Blocks
open Classical
noncomputable section

def PrimeN (p : Nat) := 1 < p ∧ ∀ d, 1 < d → d ∣ p → d = p

def primeCount (n : Nat) := sumN n (fun i => bit (PrimeN (i+1)))

variable {p q a b n m r D J z d s : Nat}

theorem prime_factor (gt : 1 < r) : ∃ p, PrimeN p ∧ p ∣ r := by
  obtain ⟨p,⟨hp,dv⟩,lo⟩ := least_of_exists (P:=fun t => 1 < t ∧ t ∣ r)
    ⟨r, gt, Nat.dvd_refl _⟩
  refine ⟨p, ⟨hp, ?_⟩, dv⟩
  intro t ht dt
  exact Nat.le_antisymm (Nat.le_of_dvd (by omega) dt) (lo t ⟨ht,Nat.dvd_trans dt dv⟩)

theorem marker_power (hr : Marker D r) :
    ∃ p i, PrimeN p ∧ r = p^(i+1) := by
  have big : 1 < r := by
    have := hr.1
    have ne : r ≠ 1 := fun e => hr.2.1 (by rw [e]; exact Nat.one_dvd _)
    omega
  obtain ⟨p,hp,dp⟩ := prime_factor big
  have pure : ∀ t, 0 < t → t ∣ r → ∃ j, t = p^j := by
    intro t
    induction t using Nat.strongInductionOn with
    | ind t ih =>
      intro pos dv
      by_cases one : t = 1
      · exact ⟨0, by simpa using one⟩
      have g := marker_shared hr hp.1 (show 1 < t by omega) dp dv
      have eq := hp.2 _ g (Nat.gcd_dvd_left p t)
      have dd : p ∣ t := by rw [← eq]; exact Nat.gcd_dvd_right _ _
      have ht := Nat.mul_div_cancel' dd
      have nonzero : t/p ≠ 0 := by
        intro e
        rw [e,Nat.mul_zero] at ht
        omega
      obtain ⟨i,hi⟩ := ih (t/p) (Nat.div_lt_self pos hp.1) (Nat.pos_of_ne_zero nonzero)
        (Nat.dvd_trans (show t/p ∣ t from ⟨p, by rw [Nat.mul_comm,ht]⟩) dv)
      exact ⟨i+1, by rw [Nat.pow_succ',← hi,ht]⟩
  obtain ⟨j,hj⟩ := pure r hr.1 (Nat.dvd_refl _)
  cases j with
  | zero => simp at hj; omega
  | succ i => exact ⟨p,i,hp,hj⟩

theorem cop_power (cop : Nat.gcd a b = 1) (i : Nat) : Nat.gcd a (b^i) = 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.pow_succ]; exact coprime_prod ih cop

theorem prime_powers_coprime (hp : PrimeN p) (hq : PrimeN q) (ne : p ≠ q)
    (i j : Nat) : Nat.gcd (p^i) (q^j) = 1 := by
  have cop : Nat.gcd p q = 1 := by
    have gt := Nat.gcd_pos_of_pos_left q (Nat.lt_trans (by decide : 0 < 1) hp.1)
    by_cases large : 1 < Nat.gcd p q
    · exact False.elim (ne ((hp.2 _ large (Nat.gcd_dvd_left _ _)).symm.trans
                              (hq.2 _ large (Nat.gcd_dvd_right _ _))))
    omega
  apply cop_power
  rw [Nat.gcd_comm]
  apply cop_power
  rw [Nat.gcd_comm]
  exact cop

theorem top_exponent (hp : PrimeN p) (le : p ≤ J) :
    ∃ i, 0 < i ∧ p^i ≤ J ∧ J < p^(i+1) := by
  have bound : ∀ b : Nat, b < p^b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => exact Nat.lt_of_le_of_lt ih (Nat.pow_lt_pow_succ hp.1)
  obtain ⟨a,ha,lo⟩ := least_of_exists (P:=fun t => J < p^t) ⟨J,bound J⟩
  have pp := hp.1
  cases a with
  | zero => simp at ha; omega
  | succ i =>
    have nz : 0 < i := by
      by_cases h : i = 0
      · simp [h] at ha; omega
      omega
    exact ⟨i,nz,Nat.le_of_not_lt (fun h => Nat.not_succ_le_self i (lo i h)),ha⟩

theorem cop_list {qs : List Nat} (h : ∀ t, t ∈ qs → Nat.gcd a t = 1) :
    Nat.gcd a (divisorProduct qs) = 1 := by
  induction qs with
  | nil => exact Nat.gcd_one_right _
  | cons t qs ih =>
    exact coprime_prod (h t (by simp)) (ih (fun u hu => h _ (by simp [hu])))

theorem top_list (le : n ≤ J) :
    ∃ qs, List.length qs = primeCount n ∧ independent qs ∧
      (∀ t, t ∈ qs → ∃ p i, PrimeN p ∧ p ≤ n ∧ t = p^i ∧ 0 < t ∧ t ≤ J) ∧
      (∀ p i, PrimeN p → 0 < i →
        (p^i ∣ divisorProduct qs ↔ p ≤ n ∧ p^i ≤ J)) := by
  induction n with
  | zero =>
    refine ⟨[], rfl, trivial, by simp, ?_⟩
    intro p i hp hi
    have := hp.1
    have big := Nat.pow_lt_pow_of_lt hp.1 hi
    simp at big
    change p^i ∣ 1 ↔ _
    exact ⟨fun h => by have := Nat.eq_one_of_dvd_one h; omega, fun h => by omega⟩
  | succ n ih =>
    obtain ⟨qs,len,ind,powers,factors⟩ := ih (by omega)
    by_cases h : PrimeN (n+1)
    · obtain ⟨i,_,small,big⟩ := top_exponent h le
      have pos : 0 < (n+1)^i := Nat.pow_pos (by omega)
      have cop : ∀ j t, t ∈ qs → Nat.gcd ((n+1)^j) t = 1 := by
        intro j t ht
        obtain ⟨p,e,hp,bound,rfl,_⟩ := powers _ ht
        exact prime_powers_coprime h hp (by omega) _ _
      refine ⟨(n+1)^i :: qs, ?_, ⟨pos, ?_, ind⟩, ?_, ?_⟩
      · simp [len,primeCount,sumN,bit,h]
      · intro t ht
        rw [Nat.gcd_comm]
        exact cop i _ ht
      · intro t ht
        cases List.mem_cons.mp ht with
        | inl eq => exact ⟨n+1,i,h, by omega,eq, by omega, by omega⟩
        | inr old =>
          obtain ⟨p,e,hp,bound,rest⟩ := powers _ old
          exact ⟨p,e,hp,by omega,rest⟩
      · intro p j hp hj
        rw [divisorProduct]
        by_cases eq : p = n+1
        · subst p
          constructor
          · intro dv
            rw [Nat.mul_comm] at dv
            have d := cancel_coprime (cop_list (cop j)) dv
            exact ⟨by omega, Nat.le_trans (Nat.le_of_dvd pos d) small⟩
          · intro h'
            have lt := Nat.lt_of_le_of_lt h'.2 big
            have je := (Nat.pow_lt_pow_iff_right h.1).mp lt
            exact Nat.dvd_trans (Nat.pow_dvd_pow _ (show j ≤ i by omega))
              (Nat.dvd_mul_right _ _)
        · have g := prime_powers_coprime hp h eq j i
          constructor
          · intro dv
            obtain ⟨bound,size⟩ := (factors p j hp hj).mp (cancel_coprime g dv)
            exact ⟨by omega,size⟩
          · intro t
            exact Nat.dvd_trans ((factors p j hp hj).mpr ⟨by omega,t.2⟩)
              (Nat.dvd_mul_left _ _)
    · refine ⟨qs, ?_, ind, ?_, ?_⟩
      · simp [len,primeCount,sumN,bit,h]
      · intro t ht
        obtain ⟨p,e,hp,bound,rest⟩ := powers _ ht
        exact ⟨p,e,hp,by omega,rest⟩
      · intro p i hp hi
        have ne : p ≠ n + 1 := fun e => h (e ▸ hp)
        rw [factors p i hp hi]
        omega

theorem list_dvd {qs : List Nat} (ind : independent qs)
    (div : ∀ t, t ∈ qs → t ∣ D) : divisorProduct qs ∣ D := by
  induction qs with
  | nil => exact Nat.one_dvd _
  | cons q qs ih =>
    obtain ⟨_,cop,tail⟩ := ind
    apply divides_product _ (div q (by simp)) (ih tail (fun t h => div _ (by simp [h])))
    apply cop_list
    intro t ht
    rw [Nat.gcd_comm]
    exact cop _ ht

theorem maximal_powers (J : Nat) :
    ∃ qs, List.length qs = primeCount J ∧ independent qs ∧
      (∀ t, t ∈ qs → 0 < t ∧ t ≤ J) ∧ divisorProduct qs = Q J ∧
      (∀ p i, PrimeN p → 0 < i → (p^i ∣ divisorProduct qs ↔ p^i ≤ J)) := by
  obtain ⟨qs,len,ind,powers,factors⟩ := top_list (Nat.le_refl J)
  have size : ∀ t, t ∈ qs → 0 < t ∧ t ≤ J := by
    intro t ht
    obtain ⟨_,_,_,_,_,bounds⟩ := powers _ ht
    exact bounds
  have good : ∀ p i, PrimeN p → 0 < i → (p^i ∣ divisorProduct qs ↔ p^i ≤ J) := by
    intro p i hp hi
    have le := Nat.pow_le_pow_of_le hp.1 (show 1 ≤ i from hi)
    rw [Nat.pow_one] at le
    rw [factors p i hp hi]
    omega
  refine ⟨qs,len,ind,size,Nat.dvd_antisymm ?_ ?_,good⟩
  · exact list_dvd ind (fun t ht => divides_Q (size _ ht).1 (size _ ht).2)
  · apply Q_dvd_iff.mpr
    intro d hd le
    apply Classical.byContradiction
    intro miss
    obtain ⟨r,hr,dv⟩ := marker_exists hd miss
    have small := Nat.le_trans (Nat.le_of_dvd hd dv) le
    obtain ⟨p,i,hp,rfl⟩ := marker_power hr
    exact hr.2.1 ((good p _ hp (by omega)).mpr small)

theorem power_le_iff (hp : PrimeN p) (hi : 0 < n) :
    p^n ∣ Q z ↔ p^n ≤ z := by
  obtain ⟨_,_,_,_,eq,good⟩ := maximal_powers z
  rw [← eq]
  exact good _ _ hp hi

theorem first_power (positive : 0 < z) :
    Marker (Q z) r ↔ ∃ p i, PrimeN p ∧ r = p^(i+1) ∧ p^i ≤ z ∧ z < r := by
  constructor
  · intro hr
    obtain ⟨p,i,hp,rfl⟩ := marker_power hr
    refine ⟨p,i,hp,rfl,?_,detected hr⟩
    by_cases zero : i = 0
    · simpa [zero] using positive
    apply (power_le_iff hp (Nat.pos_of_ne_zero zero)).mp
    exact hr.2.2 _ (Nat.pow_lt_pow_succ hp.1) (Nat.pow_dvd_pow _ (by omega))
  · rintro ⟨p,i,hp,rfl,lo,hi⟩
    have miss : ¬ p^(i+1) ∣ Q z :=
      fun h => Nat.not_le_of_lt hi ((power_le_iff hp (by omega)).mp h)
    have pos := Nat.lt_trans positive hi
    obtain ⟨t,mt,dt⟩ := marker_exists pos miss
    have lt := detected mt
    obtain ⟨q,j,hq,rfl⟩ := marker_power mt
    have eq : q = p := by
      by_cases same : q = p
      · exact same
      have g := prime_powers_coprime hq hp same (j+1) (i+1)
      rw [Nat.gcd_eq_left dt] at g
      omega
    subst q
    have up := Nat.le_of_dvd pos dt
    have lower := (Nat.pow_lt_pow_iff_right hp.1).mp (Nat.lt_of_le_of_lt lo lt)
    have upper := (Nat.pow_le_pow_iff_right hp.1).mp up
    have eqij : i = j := by omega
    rw [eqij]
    exact mt

/-- Lemma 5, finite bound for the union with no supplied factor list. -/
theorem prime_exception_count (two : 0 < r) (pos : 0 < J) (large : s < Q J) :
    sumN (s+1) (fun d => bit (exception s r J d)) * Q J ≤
      (r+1)^(primeCount J) * (2*s)^(r+1) := by
  obtain ⟨qs,len,ind,size,eq,_⟩ := maximal_powers J
  rw [← len,← eq]
  exact exception_count two pos large size ind

#print axioms marker_power
#print axioms maximal_powers
#print axioms first_power
#print axioms prime_exception_count

end
end Blocks
