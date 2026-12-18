import Counting

/-!
Derive the arithmetic groups from divisibility alone. A minimal
nondivisor of Q z is a first prime power above z, but the proof
here does not require the prime-factorization theorem.
-/
namespace Blocks
open Classical
noncomputable section

def Marker (D r : Nat) : Prop :=
  0 < r ∧ ¬ r ∣ D ∧ ∀ t, t < r → t ∣ r → t ∣ D

variable {a b d m r t z D R s n : Nat}

theorem divides_product (cop : Nat.gcd a b = 1) (da : a ∣ m) (db : b ∣ m) :
    a*b ∣ m := by
  have h := Nat.lcm_dvd da db
  rw [← Nat.gcd_mul_lcm,cop,Nat.one_mul]
  exact h

theorem reduced_coprime (ha : 0 < a) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  rw [Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)]
  exact Nat.div_self (Nat.gcd_pos_of_pos_left b ha)

/-- Two nontrivial divisors of one marker cannot be coprime. -/
theorem marker_shared (hr : Marker D r) (ha : 1 < a) (hb : 1 < b)
    (da : a ∣ r) (db : b ∣ r) : 1 < Nat.gcd a b := by
  have pos := Nat.gcd_pos_of_pos_left b (by omega : a > 0)
  by_cases cop : Nat.gcd a b = 1
  · have dr := divides_product cop da db
    obtain ⟨q,hq⟩ := dr
    have le1 : b*q < r := by
      have hh := Nat.div_lt_self hr.1 ha
      rw [hq,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega : a > 0)] at hh
      rw [hq,Nat.mul_assoc]
      exact hh
    have le2 : a*q < r := by
      have hh := Nat.div_lt_self hr.1 hb
      rw [hq,Nat.mul_comm a b,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega : b > 0)] at hh
      rw [hq,Nat.mul_comm a b,Nat.mul_assoc]
      exact hh
    have d1 := hr.2.2 _ le1 (by rw [hq,Nat.mul_assoc]; exact Nat.dvd_mul_left _ _)
    have d2 := hr.2.2 _ le2 (by rw [hq,Nat.mul_comm a b,Nat.mul_assoc]; exact Nat.dvd_mul_left _ _)
    have both := Nat.lcm_dvd d1 d2
    have eq : Nat.lcm (b*q) (a*q) = r := by
      have h := Nat.gcd_mul_lcm (b*q) (a*q)
      rw [Nat.gcd_mul_right,Nat.gcd_comm b a,cop,Nat.one_mul] at h
      have posq : 0 < q := by
        by_cases no : q = 0
        · have := hr.1
          rw [hq,no,Nat.mul_zero] at this
          omega
        omega
      apply Nat.eq_of_mul_eq_mul_left posq
      rw [h,hq]
      ac_rfl
    rw [eq] at both
    exact False.elim (hr.2.1 both)
  omega

theorem strict_quotient (hr : Marker D r) (ht : Marker D t) (ne : r ≠ t)
    (d1 : a ∣ r) (d2 : a ∣ t) : 1 < r/a := by
  have eq := Nat.mul_div_cancel' d1
  have pr := hr.1
  by_cases zero : r/a = 0
  · rw [zero,Nat.mul_zero] at eq
    omega
  by_cases one : r/a = 1
  · rw [one,Nat.mul_one] at eq
    subst a
    have := Nat.le_of_dvd ht.1 d2
    exact False.elim (hr.2.1 (ht.2.2 _ (by omega) d2))
  have nn : 0 < r/a := Nat.pos_of_ne_zero zero
  exact Nat.lt_of_le_of_ne nn (Ne.symm one)

theorem markers_coprime (hr : Marker D r) (ht : Marker D t) (ne : r ≠ t) :
    Nat.gcd r t = 1 := by
  have pos := Nat.gcd_pos_of_pos_left t hr.1
  by_cases many : 1 < Nat.gcd r t
  · let g := Nat.gcd r t
    have gr : g ∣ r := Nat.gcd_dvd_left _ _
    have gt : g ∣ t := Nat.gcd_dvd_right _ _
    have big := strict_quotient hr ht ne gr gt
    have big' := strict_quotient ht hr ne.symm gt gr
    have dr : r/g ∣ r := by
      exact ⟨g,(Nat.div_mul_cancel gr).symm⟩
    have dt : t/g ∣ t := by
      exact ⟨g,(Nat.div_mul_cancel gt).symm⟩
    have shared := marker_shared hr big many dr gr
    have more := marker_shared ht shared big'
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) gt) dt
    have bad : Nat.gcd (Nat.gcd (r/g) g) (t/g) ∣ Nat.gcd (r/g) (t/g) :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _)
    have cop : Nat.gcd (r/g) (t/g) = 1 := reduced_coprime hr.1
    rw [cop] at bad
    exact False.elim ((Nat.ne_of_gt more) (Nat.eq_one_of_dvd_one bad))
  omega

theorem marker_exists (pos : 0 < d) (miss : ¬ d ∣ D) :
    ∃ r, Marker D r ∧ r ∣ d := by
  induction d using Nat.strongInductionOn with
  | ind d ih =>
    by_cases minimal : ∀ t, t < d → t ∣ d → t ∣ D
    · exact ⟨d,⟨pos,miss,minimal⟩, Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro no
    apply minimal
    intro t lt dv
    by_cases yes : t ∣ D
    · exact yes
    obtain ⟨r,hr,rt⟩ := ih t lt (Nat.pos_of_dvd_of_pos dv pos) yes
    exact False.elim (no ⟨r,hr,Nat.dvd_trans rt dv⟩)

def need (R r : Nat) := r * Q (R/r)

def entry (D R r : Nat) : Coord :=
  let E := Nat.gcd (need R r) D
  ⟨E, need R r / E⟩

def entries (D R : Nat) : Nat → List Coord
  | 0 => []
  | n+1 => if Marker D (n+1)
           then entry D R (n+1) :: entries D R n
           else entries D R n

theorem mem_entries {c : Coord} :
    c ∈ entries D R n ↔ ∃ r, r ≤ n ∧ Marker D r ∧ c = entry D R r := by
  induction n with
  | zero =>
    simp only [entries,List.not_mem_nil,false_iff]
    rintro ⟨r,h,hr,_⟩
    have := hr.1
    omega
  | succ n ih =>
    rw [entries]
    split
    next yes =>
      rw [List.mem_cons,ih]
      constructor
      · rintro (eq | ⟨r,h,hr,he⟩)
        · exact ⟨_,Nat.le_refl _,yes,eq⟩
        · exact ⟨r,by omega,hr,he⟩
      rintro ⟨r,le,hr,he⟩
      by_cases last : r = n+1
      · subst r
        exact Or.inl he
      exact Or.inr ⟨r,by omega,hr,he⟩
    next no =>
      rw [ih]
      constructor
      · rintro ⟨r,h,hr,he⟩; exact ⟨r,by omega,hr,he⟩
      rintro ⟨r,le,hr,he⟩
      have ne : r ≠ n+1 := fun e => no (e ▸ hr)
      exact ⟨r,by omega,hr,he⟩

theorem need_pos (pos : 0 < r) : 0 < need R r := Nat.mul_pos pos (Q_pos _)

theorem need_to_period (hr : 0 < r) (le : r ≤ R) : need R r ∣ Q R := by
  have rQ := divides_Q hr le
  obtain ⟨a,ha⟩ := rQ
  rw [ha]
  apply Nat.mul_dvd_mul_left
  apply Q_dvd_iff.mpr
  intro j hj lim
  apply Nat.dvd_of_mul_dvd_mul_left hr
  rw [← ha]
  have bound := Nat.le_trans (Nat.mul_le_mul_left r lim) (Nat.mul_div_le R r)
  exact divides_Q (Nat.mul_pos hr hj) bound

theorem detected (hr : Marker (Q z) r) : z < r := by
  by_cases le : r ≤ z
  · exact False.elim (hr.2.1 (divides_Q hr.1 le))
  omega

theorem Q_mono (le : a ≤ b) : Q a ∣ Q b :=
  Q_dvd_iff.mpr (fun _ hd bound => divides_Q hd (Nat.le_trans bound le))

theorem need_factor (sq : R ≤ z*z) (hr : Marker (Q z) r) :
    (entry (Q z) R r).M ∣ r := by
  have gt := detected hr
  have small : R/r ≤ z := Nat.div_le_of_le_mul
    (Nat.le_trans sq (Nat.mul_le_mul_right z (Nat.le_of_lt gt)))
  have dv : need R r ∣ Q z * r := by
    rw [Nat.mul_comm]
    exact Nat.mul_dvd_mul_left r (Q_mono small)
  let E := Nat.gcd (need R r) (Q z)
  have he : E ∣ Q z := Nat.gcd_dvd_right _ _
  have hn : E ∣ need R r := Nat.gcd_dvd_left _ _
  have pos : 0 < E := Nat.gcd_pos_of_pos_left _ (need_pos hr.1)
  apply cancel_coprime (reduced_coprime (need_pos hr.1))
  apply Nat.dvd_of_mul_dvd_mul_left pos
  change E * (need R r / E) ∣ E * (Q z / E * r)
  rw [← Nat.mul_assoc,Nat.mul_div_cancel' he,Nat.mul_div_cancel' hn]
  exact dv

theorem coprime_prod (ha : Nat.gcd d a = 1) (hb : Nat.gcd d b = 1) :
    Nat.gcd d (a*b) = 1 := by
  have dv := Nat.gcd_mul_dvd_mul_gcd d a b
  rw [ha,hb,Nat.one_mul] at dv
  exact Nat.eq_one_of_dvd_one dv

theorem coprime_down (cop : Nat.gcd r t = 1) (da : a ∣ r) (db : b ∣ t) :
    Nat.gcd a b = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← cop]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) da)
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) db)

theorem tail_coprime (sq : R ≤ z*z) (hr : Marker (Q z) r) (lt : n < r) :
    Nat.gcd (entry (Q z) R r).M (period (entries (Q z) R n)) = 1 := by
  induction n with
  | zero => simp [entries,period]
  | succ n ih =>
    rw [entries]
    split
    next ht =>
      rw [period]
      exact coprime_prod
        (coprime_down (markers_coprime hr ht (by omega)) (need_factor sq hr)
          (need_factor sq ht)) (ih (by omega))
    next => exact ih (by omega)

theorem entry_eq (D R r : Nat) :
    (entry D R r).E * (entry D R r).M = need R r :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem entries_fit (width : s ≤ z) (sq : R ≤ z*z) (n : Nat) :
    fits (Q z) s (entries (Q z) R n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [entries]
    split
    next hr =>
      have big := detected hr
      have pos : 0 < need R (n+1) := need_pos hr.1
      have div : (entry (Q z) R (n+1)).E ∣ Q z := Nat.gcd_dvd_right _ _
      refine ⟨Nat.gcd_pos_of_pos_left _ pos,Nat.div_gcd_pos_of_pos_left _ pos,div,?_,?_,ih⟩
      · rw [entry_eq]
        have := Nat.le_of_dvd pos (Nat.dvd_mul_right (n+1) (Q (R/(n+1))))
        omega
      rw [Nat.mul_comm (Q z),Nat.mul_div_assoc _ div]
      exact coprime_prod (tail_coprime sq hr (by omega)) (reduced_coprime pos)
    next => exact ih

theorem decomposition (width : s ≤ z) (sq : R ≤ z*z) :
    Groups (Q z) s R (entries (Q z) R R) := by
  refine ⟨entries_fit width sq R,?_,?_⟩
  · intro c hc
    obtain ⟨r,le,hr,rfl⟩ := mem_entries.mp hc
    have big := detected hr
    have hpos : 1 ≤ R/r := (Nat.le_div_iff_mul_le hr.1).mpr (by simpa using le)
    exact ⟨r,R/r,by omega,hpos,Nat.mul_div_le R r,entry_eq _ _ _⟩
  intro d hd le
  by_cases dv : d ∣ Q z
  · exact Or.inl dv
  obtain ⟨r,hr,rd⟩ := marker_exists hd dv
  have rR := Nat.le_trans (Nat.le_of_dvd hd rd) le
  refine Or.inr ⟨entry (Q z) R r,mem_entries.mpr ⟨r,rR,hr,rfl⟩,?_⟩
  rw [entry_eq]
  have pos := Nat.pos_of_ne_zero (show d/r ≠ 0 from fun eq => by
    have hi := Nat.mul_div_cancel' rd
    rw [eq,Nat.mul_zero] at hi
    omega)
  have bd := (Nat.le_div_iff_mul_le hr.1).mpr
    (show d/r*r ≤ R from Nat.le_trans (Nat.div_mul_le_self d r) le)
  have dv' := Nat.mul_dvd_mul_left r (divides_Q pos bd)
  rw [Nat.mul_div_cancel' rd] at dv'
  exact dv'

theorem entry_period_dvd {cs : List Coord} {c : Coord} (fit : fits D s cs)
    (hc : c ∈ cs) : c.E*c.M ∣ D*period cs := by
  induction cs with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨_,_,div,_,_,tail⟩ := fit
    rw [period]
    cases List.mem_cons.mp hc with
    | inl e =>
      subst c
      rw [← Nat.mul_assoc]
      exact Nat.dvd_trans (Nat.mul_dvd_mul_right div x.M) (Nat.dvd_mul_right _ _)
    | inr h =>
      rw [Nat.mul_comm x.M,← Nat.mul_assoc]
      exact Nat.dvd_trans (ih tail h) (Nat.dvd_mul_right _ _)

theorem product_dvd {cs : List Coord} (fit : fits D s cs)
    (base : D ∣ m) (all : ∀ c, c ∈ cs → c.E*c.M ∣ m) : D*period cs ∣ m := by
  induction cs with
  | nil => simpa [period] using base
  | cons x xs ih =>
    obtain ⟨pos,_,div,_,cop,tail⟩ := fit
    have old := ih tail (fun c h => all c (List.mem_cons_of_mem _ h))
    have step := all x (List.mem_cons_self _ _)
    obtain ⟨t,mt⟩ := old
    have sub : x.E ∣ D*period xs := Nat.dvd_trans div (Nat.dvd_mul_right _ _)
    have h : x.M ∣ D*period xs/x.E*t := by
      apply Nat.dvd_of_mul_dvd_mul_left pos
      rw [← Nat.mul_assoc,Nat.mul_div_cancel' sub,← mt]
      exact step
    rw [period,Nat.mul_comm x.M,← Nat.mul_assoc,mt]
    exact Nat.mul_dvd_mul_left _ (cancel_coprime cop h)

theorem period_identity (cut : z ≤ R) (sq : R ≤ z*z) :
    Q R = Q z * period (entries (Q z) R R) := by
  have grp := decomposition (s:=0) (Nat.zero_le z) sq
  apply Nat.dvd_antisymm
  · apply Q_dvd_iff.mpr
    intro d hd bd
    cases grp.complete d hd bd with
    | inl dv => exact Nat.dvd_trans dv (Nat.dvd_mul_right _ _)
    | inr h =>
      obtain ⟨c,hc,dv⟩ := h
      exact Nat.dvd_trans dv (entry_period_dvd grp.fit hc)
  apply product_dvd grp.fit (Q_mono cut)
  intro c hc
  obtain ⟨r,le,hr,rfl⟩ := mem_entries.mp hc
  rw [entry_eq]
  exact need_to_period hr.1 le

/-- Closed finite formula. The height may be any positive h with Q h > s
    satisfying the bounds. In particular no minimality hypothesis is hidden. -/
theorem finite_formula {u h : Nat} (hh : 0 < h) (height : s < Q h)
    (hu : s < u) (twice : 2*s ≤ u) (bound : u*h ≤ R) (sq : R ≤ u*u) :
    successes R s (Q R) = sumN (s+1) (fun a => factors a s (entries (Q u) R R)) := by
  have cut := Nat.le_trans (show u ≤ u*h from
    by simpa using Nat.mul_le_mul_left u (show 1 ≤ h from hh)) bound
  exact anchored_count (decomposition (Nat.le_of_lt hu) sq)
    (period_identity cut sq) hh height hu twice bound

/-- Two-sided bounds, assuming only a necessary restriction on the base.
    Taking P to be True gives the unrestricted upper estimate. -/
theorem frequency_bounds (width : s ≤ z) (cut : z ≤ R) (sq : R ≤ z*z)
    (P : Nat → Prop) (nec : ∀ k t, Covers (k+Q z*t) s R → P k) :
    weight 0 s (entries (Q z) R R) ≤ successes R s (Q R) ∧
    successes R s (Q R) ≤
      sumN (Q z) (fun k => bit (P k)) * weight 0 s (entries (Q z) R R) := by
  have grp := decomposition width sq
  rw [period_identity cut sq]
  exact ⟨density_lower grp (Q_pos _),density_upper grp P nec⟩

theorem frequency_with_divisor {G : Nat} (width : s ≤ z) (cut : z ≤ R)
    (sq : R ≤ z*z) (hg : 0 < G) (div : G ∣ Q z) (nec : ∀ k, Covers k s R → Hit k s G) :
    successes R s (Q R) ≤ (Q z/G)*(s+1) * weight 0 s (entries (Q z) R R) := by
  rw [period_identity cut sq]
  exact density_restricted (decomposition width sq) hg div nec

#print axioms markers_coprime
#print axioms decomposition
#print axioms period_identity
#print axioms finite_formula
#print axioms frequency_bounds
#print axioms frequency_with_divisor

end
end Blocks
