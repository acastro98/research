import Blocks

/-! A finite counting argument in Lean core, without an imported CRT.
    'sumN n f' is the sum of f from 0 to n-1. -/
namespace Blocks
open Classical
noncomputable section

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumN n f + f n

def bit (P : Prop) : Nat := if P then 1 else 0
variable {n m k s a b d : Nat} {f g : Nat → Nat}

theorem S_const (n c : Nat) : sumN n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN,ih,Nat.succ_mul]

theorem S_congr (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumN,sumN,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem S_le (h : ∀ i, i < n → f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem S_tight (h : ∀ i, i < n → f i ≤ g i) (e : sumN n f = sumN n g) :
    ∀ i, i < n → f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      have h' : ∀ i, i < n → f i ≤ g i := fun i hi => h i (by omega)
      have le : sumN n f ≤ sumN n g := S_le (f:=f) (g:=g) h'
      have last := h n (by omega)
      rw [sumN,sumN] at e
      intro i hi
      by_cases endi : i = n
      · subst i
        omega
      exact ih h' (by omega) i (by omega)

theorem S_add (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN,ih]; omega

theorem S_mul (n : Nat) (f : Nat → Nat) (a : Nat) :
    sumN n (fun i => f i * a) = sumN n f * a := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN,ih,Nat.add_mul]

theorem S_swap (n m : Nat) (F : Nat → Nat → Nat) :
    sumN n (fun i => sumN m (F i)) = sumN m (fun j => sumN n (fun i => F i j)) := by
  induction n with
  | zero => simp [sumN,S_const]
  | succ n ih =>
      simp only [sumN,ih,S_add]

theorem S_split (n m : Nat) (f : Nat → Nat) :
    sumN (n+m) f = sumN n f + sumN m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => rw [Nat.add_succ,sumN,sumN,ih,Nat.add_assoc]

theorem S_blocks (n m : Nat) (f : Nat → Nat) :
    sumN (n*m) f = sumN n (fun i => sumN m (fun j => f (m*i+j))) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [Nat.succ_mul,S_split,ih,sumN,Nat.mul_comm m n]

theorem S_cols (n m : Nat) (f : Nat → Nat) :
    sumN (n*m) f = sumN m (fun j => sumN n (fun i => f (j+m*i))) := by
  rw [S_blocks,S_swap]
  simp only [Nat.add_comm]

theorem bit_eq {P Q : Prop} (h : P ↔ Q) : bit P = bit Q := by rw [h]

theorem S_single (h : k < n) :
    sumN n (fun i => bit (i = k)) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [sumN]
      by_cases hk : n = k
      · subst k
        have h0 := S_congr (n:=n) (f:=fun i => bit (i=n)) (g:=fun _ => 0)
          (fun i hi => by simp [bit,show i ≠ n by omega])
        rw [h0,S_const]
        simp [bit]
      rw [ih (by omega)]
      simp [bit,hk]

theorem S_one {P : Nat → Prop} (h : ∀ i j, i < n → j < n → P i → P j → i=j) :
    sumN n (fun i => bit (P i)) = bit (∃ i, i < n ∧ P i) := by
  by_cases e : ∃ i, i < n ∧ P i
  · rw [show bit (∃ i, i < n ∧ P i) = 1 by simp [bit,e]]
    obtain ⟨k,hk,hp⟩ := e
    rw [← S_single hk]
    apply S_congr
    intro i hi
    exact bit_eq ⟨fun p => h i k hi hk p hp,fun eq => eq.symm ▸ hp⟩
  have h0 := S_congr (n:=n) (f:=fun i => bit (P i)) (g:=fun _ => 0)
    (fun i hi => by simp [bit,show ¬ P i from fun p => e ⟨i,hi,p⟩])
  rw [h0,S_const]
  simp [bit,e]

/-- A finite injection of a range to itself gives one preimage per value. -/
theorem permutation (into : ∀ i, i < n → f i < n)
    (inj : ∀ i j, i < n → j < n → f i = f j → i=j) (hk : k < n) :
    sumN n (fun i => bit (f i = k)) = 1 := by
  let c := fun j => sumN n (fun i => bit (f i = j))
  have small : ∀ j, j < n → c j ≤ (fun _ => 1) j := by
    intro j _
    dsimp [c]
    rw [S_one (P:=fun i => f i = j) (fun i l hi hl e e' => inj i l hi hl (e.trans e'.symm))]
    unfold bit
    split <;> omega
  have tight : sumN n c = sumN n (fun _ => 1) := by
    dsimp [c]
    rw [S_swap]
    apply S_congr
    intro i hi
    rw [← S_single (into i hi)]
    exact S_congr (fun j _ => bit_eq eq_comm)
  exact S_tight (f:=c) (g:=fun _ => 1) small tight k hk

theorem cancel_coprime (gcd : Nat.gcd m d = 1) (dv : m ∣ d*n) : m ∣ n := by
  have h := Nat.gcd_mul_dvd_mul_gcd m d n
  rw [gcd,Nat.one_mul,Nat.gcd_eq_left_iff_dvd.mp dv] at h
  exact Nat.dvd_trans h (Nat.gcd_dvd_right _ _)

theorem mod_sub_dvd (le : a ≤ b) (e : a%m = b%m) : m ∣ b-a := by
  have h1 := Nat.mod_add_div a m
  have h2 := Nat.mod_add_div b m
  have he : b-a = m*(b/m)-m*(a/m) := by omega
  rw [he]
  exact Nat.dvd_sub (by omega) (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/-- Permutation by an affine map, with no imported CRT. -/
theorem one_solution (hm : 0 < m) (gcd : Nat.gcd m d = 1) (a : Nat) :
    sumN m (fun i => bit (m ∣ a+d*i)) = 1 := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  let r := fun i => (a+d*i)%m
  have dir : ∀ i j, i < j → j < m → r i = r j → False := by
    intro i j ij jm eq
    have le := Nat.mul_le_mul_left d (Nat.le_of_lt ij)
    have h := mod_sub_dvd (Nat.add_le_add (Nat.le_refl a) le) eq
    rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at h
    have := Nat.le_of_dvd (show 0 < j-i by omega) (cancel_coprime gcd h)
    omega
  apply permutation (f:=r) (fun _ _ => Nat.mod_lt _ hm) _ hm
  intro i j hi hj eq
  by_cases lt : i < j
  · exact False.elim (dir i j lt hj eq)
  by_cases gt : j < i
  · exact False.elim (dir j i gt hi eq.symm)
  omega

/-- If E divides the current stride D, dividing by E leaves a permutation
    modulo M. This applies to prime powers too. -/
theorem lift_count {D E M : Nat} (hE : 0 < E) (hM : 0 < M) (div : E ∣ D)
    (cop : Nat.gcd M (D/E) = 1) (a : Nat) :
    sumN M (fun t => bit (E*M ∣ a+D*t)) = bit (E ∣ a) := by
  by_cases ha : E ∣ a
  · rw [show bit (E ∣ a) = 1 by simp [bit,ha],← one_solution hM cop (a/E)]
    apply S_congr
    intro i _
    apply bit_eq
    have he : a+D*i = E*(a/E+D/E*i) := by
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_div_cancel' ha,Nat.mul_div_cancel' div]
    rw [he]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hE,Nat.mul_dvd_mul_left E⟩
  have no : ∀ i, ¬ E*M ∣ a+D*i := by
    intro i h
    have := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
    exact ha ((Nat.dvd_add_iff_left (Nat.dvd_trans div (Nat.dvd_mul_right D i))).mpr this)
  simp [bit,no,ha,S_const]

/-- Number of available positions for a fixed base start k. -/
def spots (k s E : Nat) := sumN (s+1) (fun i => bit (E ∣ k+i))

theorem S_reverse (n : Nat) (f : Nat → Nat) :
    sumN n f = sumN n (fun i => f (n-1-i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumN, ih]
      have h := S_split 1 n (fun i => f (n+1-1-i))
      rw [Nat.add_comm 1 n] at h
      rw [h]
      have he : sumN n (fun i => f (n+1-1-(1+i))) = sumN n (fun i => f (n-1-i)) :=
        S_congr (fun i _ => by rw [show n+1-1-(1+i) = n-1-i by omega])
      rw [he]
      simp [sumN,Nat.add_comm]

theorem S_no {P : Nat → Prop} (no : ∀ i, i < n → ¬ P i) :
    sumN n (fun i => bit (P i)) = 0 := by
  have h := S_congr (n:=n) (f:=fun i => bit (P i)) (g:=fun _ => 0)
    (fun i hi => by simp [bit,no i hi])
  rw [h,S_const,Nat.mul_zero]

theorem positive_multiples (hd : 0 < d) (n : Nat) :
    sumN n (fun i => bit (d ∣ 1+i)) = n/d := by
  let v := n/d
  let r := n%d
  have eq : n = v*d+r := by dsimp [v,r]; rw [Nat.mul_comm,Nat.div_add_mod]
  have no : ∀ i, i < r → ¬ d ∣ 1+(v*d+i) := by
    intro i hi h
    have e : d ∣ (1+i)+v*d := by rw [show 1+i+v*d = 1+(v*d+i) by omega]; exact h
    have h' := (Nat.dvd_add_iff_left (Nat.dvd_mul_left d v)).mpr e
    have small : r < d := Nat.mod_lt n hd
    have := Nat.le_of_dvd (show 0 < 1+i by omega) h'
    omega
  change _ = v
  conv => lhs; arg 1; rw [eq]
  rw [S_split, S_no no, Nat.add_zero, S_blocks]
  have block : ∀ j, j < v → sumN d (fun i => bit (d ∣ 1+(d*j+i))) = 1 := by
    intro j _
    have h := one_solution hd (d:=1) (Nat.gcd_one_right d) (1+d*j)
    simpa only [Nat.one_mul,Nat.add_assoc] using h
  exact (S_congr (g:=fun _ => 1) block).trans (by rw [S_const,Nat.mul_one])

theorem spots_at {E : Nat} (hE : 0 < E) (ha : a ≤ s) (dv : E ∣ k+a) :
    spots k s E = 1 + a/E + (s-a)/E := by
  unfold spots
  rw [show s+1 = a+1+(s-a) by omega,S_split,sumN]
  have left : sumN a (fun i => bit (E ∣ k+i)) = a/E := by
    rw [S_reverse,← positive_multiples hE a]
    apply S_congr
    intro i hi
    apply bit_eq
    have eq : 1+i+(k+(a-1-i)) = k+a := by omega
    constructor
    · intro h
      apply (Nat.dvd_add_iff_left h).mpr
      rw [eq]
      exact dv
    · intro h
      apply (Nat.dvd_add_iff_right h).mpr
      rw [eq]
      exact dv
  have right : sumN (s-a) (fun i => bit (E ∣ k+(a+1+i))) = (s-a)/E := by
    rw [← positive_multiples hE (s-a)]
    apply S_congr
    intro i _
    apply bit_eq
    rw [show k+(a+1+i) = (k+a)+(1+i) by omega]
    exact (Nat.dvd_add_iff_right dv).symm
  rw [left,right]
  simp [bit,dv,Nat.add_comm]

theorem spots_max {E : Nat} (hE : 0 < E) (k s : Nat) :
    spots k s E ≤ 1 + s/E := by
  by_cases e : ∃ a, a ≤ s ∧ E ∣ k+a
  · obtain ⟨a,ha,dv⟩ := e
    rw [spots_at hE ha dv,Nat.add_assoc]
    have h := Nat.add_le_add (Nat.div_mul_le_self a E) (Nat.div_mul_le_self (s-a) E)
    rw [← Nat.add_mul, Nat.add_sub_of_le ha] at h
    exact Nat.add_le_add (Nat.le_refl _) ((Nat.le_div_iff_mul_le hE).mpr h)
  have no : ∀ i, i < s+1 → ¬ E ∣ k+i := fun i hi h => e ⟨i,by omega,h⟩
  rw [spots,S_no no]
  exact Nat.zero_le _

theorem hit_by_offset : Hit k s d ↔ ∃ i, i < s+1 ∧ d ∣ k+i := by
  constructor
  · rintro ⟨m,⟨lo,hi⟩,dv⟩
    exact ⟨m-k,by omega,by rw [Nat.add_sub_of_le lo];exact dv⟩
  rintro ⟨i,hi,dv⟩
  exact ⟨k+i,⟨by omega,by omega⟩,dv⟩

theorem hit_bit (large : s < d) : bit (Hit k s d) = spots k s d := by
  rw [hit_by_offset,spots]
  apply Eq.symm
  apply S_one
  intro i j hi hj h1 h2
  have eq := unique_hit (k:=k) large (m:=k+i) (n:=k+j) ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ h1 h2
  omega

theorem shift_div {B : Nat} (dv : d ∣ B) : d ∣ k+B+a ↔ d ∣ k+a := by
  rw [show k+B+a = k+a+B by omega]
  exact (Nat.dvd_add_iff_left dv).symm

theorem shift_hit {B : Nat} (dv : d ∣ B) : Hit (k+B) s d ↔ Hit k s d := by
  simp only [hit_by_offset,shift_div dv]

theorem shift_spots {B : Nat} (dv : d ∣ B) : spots (k+B) s d = spots k s d :=
  S_congr (fun _ _ => bit_eq (shift_div dv))

/-- The contribution of a single cofactor group for all lifts of one residue. -/
theorem one_group {D E M : Nat} (hE : 0 < E) (hM : 0 < M) (div : E ∣ D)
    (cop : Nat.gcd M (D/E) = 1) (large : s < E*M) (k : Nat) :
    sumN M (fun t => bit (Hit (k+D*t) s (E*M))) = spots k s E := by
  simp only [hit_bit large,spots]
  rw [S_swap]
  apply S_congr
  intro i _
  simp only [Nat.add_right_comm k (D*_) i]
  exact lift_count hE hM div cop (k+i)

structure Coord where
  E : Nat
  M : Nat

def period : List Coord → Nat
  | [] => 1
  | c::cs => c.M * period cs

def fits (D s : Nat) : List Coord → Prop
  | [] => True
  | c::cs => 0 < c.E ∧ 0 < c.M ∧ c.E ∣ D ∧ s < c.E*c.M ∧
      Nat.gcd c.M (D*period cs/c.E) = 1 ∧ fits D s cs

def meet (k s : Nat) : List Coord → Prop
  | [] => True
  | c::cs => Hit k s (c.E*c.M) ∧ meet k s cs

def weight (k s : Nat) : List Coord → Nat
  | [] => 1
  | c::cs => spots k s c.E * weight k s cs

variable {D B E M : Nat} {cs : List Coord}

theorem shift_meet (fit : fits D s cs) (dv : D*period cs ∣ B) :
    meet (k+B) s cs ↔ meet k s cs := by
  induction cs with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    obtain ⟨_,_,div,_,_,tail⟩ := fit
    rw [period,← Nat.mul_assoc] at dv
    have d1 := Nat.dvd_trans
      (Nat.dvd_trans (Nat.mul_dvd_mul_right div c.M) (Nat.dvd_mul_right (D*c.M) _)) dv
    have d2 : D*period cs ∣ B := by
      rw [Nat.mul_assoc,Nat.mul_comm c.M,← Nat.mul_assoc] at dv
      exact Nat.dvd_trans (Nat.dvd_mul_right (D*period cs) _) dv
    rw [meet,meet,shift_hit d1,ih tail d2]

theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases p : P <;> simp [bit,p]

/-- Product of local counts over a fixed base class. The stride grows
    as the groups are lifted. 'fits' records the exact gcd tests used. -/
theorem grouped_count (fit : fits D s cs) (k : Nat) :
    sumN (period cs) (fun t => bit (meet (k+D*t) s cs)) = weight k s cs := by
  induction cs with
  | nil => simp [period,sumN,bit,meet,weight]
  | cons c cs ih =>
    obtain ⟨hE,hM,div,large,cop,tail⟩ := fit
    rw [period, S_cols,weight,Nat.mul_comm,←ih tail,←S_mul]
    apply S_congr
    intro i _
    have div' := Nat.dvd_trans div (Nat.dvd_mul_right D (period cs))
    have step := one_group hE hM div' cop large (k+D*i)
    rw [shift_spots (Nat.dvd_trans div (Nat.dvd_mul_right D i))] at step
    rw [←step,Nat.mul_comm,←S_mul]
    apply S_congr
    intro j _
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc,meet,
        shift_meet tail (Nat.dvd_mul_right (D*period cs) j),bit_and]

variable {R : Nat}

/-- Each large group comes from the requested moduli. Together with
    divisors of D they account for every d at most R. -/
structure Groups (D s R : Nat) (cs : List Coord) : Prop where
  fit : fits D s cs
  origin : ∀ c, c ∈ cs → ∃ r h, s < r ∧ 0 < h ∧ r*h ≤ R ∧ c.E*c.M = r*Q h
  complete : ∀ d, 0 < d → d ≤ R → d ∣ D ∨ ∃ c, c ∈ cs ∧ d ∣ c.E*c.M

theorem meet_iff : meet k s cs ↔ ∀ c, c ∈ cs → Hit k s (c.E*c.M) := by
  induction cs with
  | nil => simp [meet]
  | cons c cs ih => simp [meet,ih]

theorem groups_needed (grp : Groups D s R cs) (F : Covers k s R) : meet k s cs := by
  rw [meet_iff]
  intro c hc
  obtain ⟨r,h,hr,hh,hR,eq⟩ := grp.origin c hc
  rw [eq]
  exact grouped_hit F hr hh hR

theorem hit_down (dv : d ∣ m) : Hit k s m → Hit k s d := by
  rintro ⟨t,ht,good⟩
  exact ⟨t,ht,Nat.dvd_trans dv good⟩

theorem groups_suffice (grp : Groups D s R cs)
    (base : Hit k s D) (ok : meet k s cs) : Covers k s R := by
  intro d hd hR
  cases grp.complete d hd hR with
  | inl dv => exact hit_down dv base
  | inr e =>
    obtain ⟨c,hc,dv⟩ := e
    exact hit_down dv (meet_iff.mp ok c hc)

theorem weight_max (fit : fits D s cs) (k : Nat) : weight k s cs ≤ weight 0 s cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    obtain ⟨hE,_,_,_,_,tail⟩ := fit
    rw [weight,weight,spots_at hE (show 0 ≤ s from Nat.zero_le _)
        (show c.E ∣ 0+0 from Nat.dvd_zero _)]
    simp only [Nat.zero_div,Nat.sub_zero,Nat.add_zero]
    exact Nat.mul_le_mul (spots_max hE k s) (ih tail)

def successes (R s N : Nat) := sumN N (fun k => bit (Covers k s R))

theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · simp [bit,hp,h hp]
  simp [bit,hp]

theorem S_at (f : Nat → Nat) (hk : k < n) : f k ≤ sumN n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    by_cases h : k = n
    · subst k
      omega
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Finite lower bound. Restrict to starts divisible by the chosen base. -/
theorem density_lower (grp : Groups D s R cs) (hd : 0 < D) :
    weight 0 s cs ≤ successes R s (D*period cs) := by
  rw [successes,Nat.mul_comm,S_cols]
  apply Nat.le_trans _ (S_at _ hd)
  rw [← grouped_count grp.fit]
  apply S_le
  intro i _
  apply bit_mono
  apply groups_suffice grp
  rw [hit_by_offset]
  exact ⟨0,by omega,by simpa using Nat.dvd_mul_right D i⟩

/-- Finite upper bound for any necessary condition on the base residues. -/
theorem density_upper (grp : Groups D s R cs) (P : Nat → Prop)
    (nec : ∀ k t, Covers (k+D*t) s R → P k) :
    successes R s (D*period cs) ≤ sumN D (fun k => bit (P k)) * weight 0 s cs := by
  rw [successes,Nat.mul_comm,S_cols,←S_mul]
  apply S_le
  intro k _
  by_cases hk : P k
  · rw [show bit (P k) = 1 by simp [bit,hk],Nat.one_mul]
    apply Nat.le_trans _ (weight_max grp.fit k)
    rw [← grouped_count grp.fit]
    exact S_le (fun _ _ => bit_mono (groups_needed grp))
  have no : ∀ t, t < period cs → ¬ Covers (k+D*t) s R :=
    fun t _ h => hk (nec k t h)
  rw [S_no no]
  exact Nat.zero_le _

theorem hit_weight (k s D : Nat) : bit (Hit k s D) ≤ spots k s D := by
  by_cases e : Hit k s D
  · have eq : bit (Hit k s D) = 1 := by simp [bit,e]
    obtain ⟨i,hi,h⟩ := hit_by_offset.mp e
    unfold spots
    apply Nat.le_trans _ (S_at _ hi)
    rw [eq]
    simp [bit,h]
  simp [bit,e]

theorem residue_once (hd : 0 < d) (a : Nat) :
    sumN d (fun i => bit (d ∣ i+a)) = 1 := by
  have h := one_solution hd (d:=1) (Nat.gcd_one_right d) a
  simpa only [Nat.one_mul,Nat.add_comm a] using h

theorem base_hit_bound (hg : 0 < d) (div : d ∣ D) (s : Nat) :
    sumN D (fun k => bit (Hit k s d)) ≤ (D/d)*(s+1) := by
  apply Nat.le_trans (S_le (fun i _ => hit_weight i s d))
  have block : ∀ j, sumN d (fun k => spots (d*j+k) s d) = s+1 := by
    intro j
    have eq : sumN d (fun k => spots (d*j+k) s d) = sumN d (fun k => spots k s d) :=
      S_congr (fun k _ => by rw [Nat.add_comm (d*j),shift_spots (Nat.dvd_mul_right d j)])
    rw [eq]
    simp only [spots]
    rw [S_swap]
    have h := S_congr (n:=s+1) (f:=fun a => sumN d (fun k => bit (d ∣ k+a)))
      (g:=fun _ => 1) (fun a _ => residue_once hg a)
    rw [h,S_const,Nat.mul_one]
  conv => lhs; arg 1; rw [← Nat.div_mul_cancel div]
  rw [S_blocks]
  simp only [block,S_const]
  exact Nat.le_refl _

/-- The extra small-modulus restriction used for the sharp density estimate.
    The analytic argument supplies G by discarding a universal exceptional set. -/
theorem density_restricted {G : Nat} (grp : Groups D s R cs)
    (hg : 0 < G) (div : G ∣ D) (nec : ∀ k, Covers k s R → Hit k s G) :
    successes R s (D*period cs) ≤ (D/G)*(s+1)*weight 0 s cs := by
  apply Nat.le_trans (density_upper grp (fun k => Hit k s G) ?_)
  · exact Nat.mul_le_mul_right _ (base_hit_bound hg div s)
  intro k t F
  exact (shift_hit (Nat.dvd_trans div (Nat.dvd_mul_right D t))).mp (nec _ F)

def factors (a s : Nat) : List Coord → Nat
  | [] => 1
  | c::cs => (1+a/c.E+(s-a)/c.E) * factors a s cs

theorem factors_at (fit : fits D s cs) (ha : a ≤ s) (dv : D ∣ k+a) :
    weight k s cs = factors a s cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hE,_,div,_,_,tail⟩ := fit
    rw [weight,factors,spots_at hE ha (Nat.dvd_trans div dv),ih tail]

/-- Exact number of good residues when a hit at D is necessary.
    Outer sum is over the position of that multiple. -/
theorem exact_count (grp : Groups D s R cs) (large : s < D)
    (nec : ∀ k, Covers k s R → Hit k s D) :
    successes R s (D*period cs) = sumN (s+1) (fun a => factors a s cs) := by
  have row : ∀ k, sumN (period cs) (fun t => bit (Covers (k+D*t) s R)) =
      sumN (s+1) (fun a => bit (D ∣ k+a) * weight k s cs) := by
    intro k
    rw [S_mul,← spots,← hit_bit large,← grouped_count grp.fit,Nat.mul_comm,← S_mul]
    apply S_congr
    intro i _
    rw [← bit_and]
    apply bit_eq
    have shift := shift_hit (k:=k) (s:=s) (Nat.dvd_mul_right D i)
    exact ⟨fun h => ⟨groups_needed grp h,shift.mp (nec _ h)⟩,
      fun h => groups_suffice grp (shift.mpr h.2) h.1⟩
  rw [successes,Nat.mul_comm,S_cols]
  simp only [row]
  rw [S_swap]
  apply S_congr
  intro a ha
  have key : ∀ k, k < D → bit (D ∣ k+a) * weight k s cs =
      bit (D ∣ k+a) * factors a s cs := by
    intro k _
    by_cases h : D ∣ k+a
    · rw [factors_at grp.fit (by omega : a ≤ s) h]
    simp [bit,h]
  rw [S_congr key,S_mul,residue_once (by omega : 0 < D),Nat.one_mul]

/-- Combination with the common-member proof. The user of the theorem
    supplies the elementary prime-power factorization (Groups and period).
    No hypothesis here asserts the number of solutions. -/
theorem anchored_count {u h : Nat} (grp : Groups (Q u) s R cs)
    (period_eq : Q R = Q u * period cs)
    (hh : 0 < h) (height : s < Q h) (hu : s < u) (twice : 2*s ≤ u)
    (bound : u*h ≤ R) :
    successes R s (Q R) = sumN (s+1) (fun a => factors a s cs) := by
  rw [period_eq]
  have size := Nat.le_of_dvd (Q_pos u) (divides_Q (show 0 < u by omega) (Nat.le_refl u))
  apply exact_count grp (by omega)
  intro k F
  obtain ⟨m,hm,dv,_⟩ := full_member F hh height hu twice bound
  exact ⟨m,hm,dv⟩

#print axioms one_group
#print axioms grouped_count
#print axioms spots_at
#print axioms density_lower
#print axioms density_upper
#print axioms density_restricted
#print axioms anchored_count

end
end Blocks
