import Factors

/-!
Count the union of possible exceptions over all starts. Signed slots
z in [-s,s] use the natural coordinate s+z. Its magnitude is gap s (s+z).
The application takes the pairwise coprime list of top prime powers
through J. No asymptotic estimate on this list is assumed here.
-/
namespace Blocks
open Classical
noncomputable section

abbrev Vec := Nat → Nat

def put (v : Vec) (i a : Nat) : Vec := fun j => if j=i then a else v j

def grid (s : Nat) : Nat → (Vec → Nat) → Nat
  | 0, f => f (fun _ => 0)
  | n+1, f => grid s n (fun v => sumN (2*s+1) (fun x => f (put v n x)))

def mass (v : Vec) : Nat → Nat
  | 0 => 1
  | n+1 => mass v n * v n

variable {s n d a k m r J R : Nat} {f g : Vec → Nat}

theorem grid_le (h : ∀ v, f v ≤ g v) : grid s n f ≤ grid s n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [grid,grid]
    exact ih (fun _ => S_le (fun _ _ => h _))

theorem grid_congr (h : ∀ v, f v = g v) : grid s n f = grid s n g := by
  exact congrArg (grid s n) (show f = g from funext h)

theorem grid_mul (f : Vec → Nat) (a : Nat) :
    grid s n (fun v => f v * a) = grid s n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [grid,S_mul,ih]

theorem grid_swap (F : Vec → Nat → Nat) :
    grid s n (fun v => sumN a (F v)) = sumN a (fun i => grid s n (fun v => F v i)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [grid]
    have eq : ∀ v, sumN (2*s+1) (fun x => sumN a (F (put v n x))) =
        sumN a (fun i => sumN (2*s+1) (fun x => F (put v n x) i)) :=
      fun v => S_swap _ _ (fun x => F (put v n x))
    simp only [eq]
    rw [ih]
    rfl

theorem grid_witness (v : Vec) (bd : ∀ i, i < n → v i ≤ 2*s)
    (yes : ∀ w, (∀ i, i < n → w i = v i) → 1 ≤ f w) :
    1 ≤ grid s n f := by
  induction n generalizing f with
  | zero => exact yes _ (fun i hi => by omega)
  | succ n ih =>
    rw [grid]
    apply ih (fun i hi => bd i (by omega))
    intro w eq
    have le := bd n (by omega)
    apply Nat.le_trans _ (S_at _ (show v n < 2*s+1 by omega))
    apply yes
    intro i hi
    by_cases h : i = n
    · subst i; simp [put]
    simp [put,h,eq i (by omega)]

def valid (s n : Nat) (b v : Vec) :=
  ∀ i, i < n → v i ≠ s ∧ b i ∣ gap s (v i)

theorem legal_slots (hd : 0 < d) (s : Nat) :
    sumN (2*s+1) (fun x => bit (x ≠ s ∧ d ∣ gap s x)) = 2*(s/d) := by
  rw [show 2*s+1 = s+1+s by omega,S_split,sumN]
  have pre : sumN s (fun x => bit (x ≠ s ∧ d ∣ gap s x)) = s/d := by
    rw [S_reverse,←positive_multiples hd s]
    apply S_congr
    intro i hi
    have eq : gap s (s-1-i) = 1+i := by unfold gap; omega
    rw [eq]
    simp [show s-1-i ≠ s by omega]
  have post : sumN s (fun i => bit (s+1+i ≠ s ∧ d ∣ gap s (s+1+i))) = s/d := by
    rw [←positive_multiples hd s]
    apply S_congr
    intro i _
    have eq : gap s (s+1+i) = 1+i := by unfold gap; omega
    rw [eq]
    simp [show s+1+i ≠ s by omega]
  rw [pre,post]
  simp [bit,Nat.two_mul]

theorem valid_last (b v : Vec) (s n x : Nat) :
    valid s (n+1) b (put v n x) ↔ valid s n b v ∧ (x ≠ s ∧ b n ∣ gap s x) := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [put, Nat.ne_of_lt hi] using h i (by omega)
    simpa [put] using h n (by omega)
  rintro ⟨old,last⟩ i hi
  by_cases e : i=n
  · subst i; simpa [put] using last
  simpa [put,e] using old i (by omega)

theorem grid_product {b : Vec} (pos : ∀ i, i < n → 0 < b i) :
    grid s n (fun v => bit (valid s n b v)) * mass b n ≤ (2*s)^n := by
  induction n with
  | zero => simp [grid,valid,bit,mass]; split <;> omega
  | succ n ih =>
    have last := pos n (by omega)
    have step : ∀ v, sumN (2*s+1) (fun x => bit (valid s (n+1) b (put v n x))) =
        bit (valid s n b v) * (2*(s/b n)) := by
      intro v
      rw [←legal_slots last s,Nat.mul_comm (bit _),←S_mul]
      apply S_congr
      intro x _
      rw [valid_last,bit_and,Nat.mul_comm (bit _)]
    rw [grid]
    simp only [step,grid_mul,mass,Nat.pow_succ]
    have small : 2*(s/b n)*b n ≤ 2*s := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self s _)
    apply Nat.le_trans _ (Nat.mul_le_mul (ih (fun i hi => pos i (by omega))) small)
    exact Nat.le_of_eq (by ac_rfl)

def assigned (s n : Nat) (b : Vec) (qs : List Nat) (v : Vec) :=
  valid s n b v ∧ ∀ q, q ∈ qs → ∃ i, i < n ∧ q ∣ gap s (v i)

def volume (s n : Nat) (b : Vec) (qs : List Nat) :=
  grid s n (fun v => bit (assigned s n b qs v))

def divisorProduct : List Nat → Nat
  | [] => 1
  | q::qs => q * divisorProduct qs

def independent : List Nat → Prop
  | [] => True
  | q::qs => 0 < q ∧ (∀ p, p ∈ qs → Nat.gcd p q = 1) ∧ independent qs

def allowed (n : Nat) (qs : List Nat) (b : Vec) :=
  ∀ i, i < n → 0 < b i ∧ ∀ p, p ∈ qs → Nat.gcd p (b i) = 1

def addFactor (b : Vec) (q i : Nat) : Vec := put b i (b i*q)

variable {qs : List Nat} {b : Vec} {q i : Nat}

theorem mass_same (h : ∀ i, i < n → f' i = g' i) : mass f' n = mass g' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass,mass,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem increased_mass (hi : i < n) :
    mass (addFactor b q i) n = mass b n * q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mass,mass]
    by_cases last : i=n
    · subst i
      have eq : mass (addFactor b q n) n = mass b n :=
        mass_same (fun j hj => by simp [addFactor, put,Nat.ne_of_lt hj])
      rw [eq]
      simp [addFactor,put,Nat.mul_assoc]
    rw [ih (by omega)]
    have ne := Ne.symm last
    simp [addFactor,put,ne,Nat.mul_right_comm]

theorem allowed_next (ok : allowed n (q::qs) b) (cop : independent (q::qs)) :
    allowed n qs (addFactor b q i) := by
  intro j hj
  have hold := ok j hj
  by_cases eq : j=i
  · subst i
    simp only [addFactor,put,if_pos rfl]
    exact ⟨Nat.mul_pos hold.1 cop.1,
      fun p hp => coprime_prod (hold.2 p (List.mem_cons_of_mem _ hp)) (cop.2.1 p hp)⟩
  simp only [addFactor,put,if_neg eq]
  exact ⟨hold.1,fun p hp => hold.2 p (List.mem_cons_of_mem _ hp)⟩

theorem distribute (ok : allowed n (q::qs) b) :
    volume s n b (q::qs) ≤ sumN n (fun i => volume s n (addFactor b q i) qs) := by
  unfold volume
  rw [← grid_swap (fun v i => bit (assigned s n (addFactor b q i) qs v))]
  apply grid_le
  intro v
  by_cases good : assigned s n b (q::qs) v
  · obtain ⟨i,hi,div⟩ := good.2 q (List.mem_cons_self _ _)
    apply Nat.le_trans _ (S_at _ hi)
    apply bit_mono
    intro _
    refine ⟨?_,fun p hp => good.2 p (List.mem_cons_of_mem _ hp)⟩
    intro j hj
    have old := good.1 j hj
    by_cases eq : j=i
    · subst j
      simp only [addFactor,put,if_pos rfl]
      have gcd := (ok i hi).2 q (List.mem_cons_self _ _)
      rw [Nat.gcd_comm] at gcd
      exact ⟨old.1,divides_product gcd old.2 div⟩
    simpa [addFactor,put,eq] using old
  simp [bit,good]

theorem vector_bound (cop : independent qs) (ok : allowed n qs b) :
    volume s n b qs * (mass b n * divisorProduct qs) ≤ n^qs.length * (2*s)^n := by
  induction qs generalizing b with
  | nil =>
    simp [divisorProduct,volume,assigned]
    exact grid_product (fun i hi => (ok i hi).1)
  | cons q qs ih =>
    have step : ∀ i, i < n →
        volume s n (addFactor b q i) qs * (mass b n * divisorProduct (q::qs))
            ≤ n^qs.length * (2*s)^n := by
      intro i hi
      have h := ih (b:=addFactor b q i) cop.2.2 (allowed_next ok cop)
      rw [increased_mass hi,Nat.mul_assoc (mass b n)] at h
      exact h
    apply Nat.le_trans (Nat.mul_le_mul_right _ (distribute ok))
    rw [← S_mul]
    apply Nat.le_trans (S_le (g:=fun _ => n^qs.length * (2*s)^n) step)
    rw [S_const,List.length_cons,Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)

/-- Count a union of possible differences, not just the differences
    belonging to any one block. The recovered difference is v 1 - v 0. -/
theorem difference_bound (P : Nat → Prop) (cop : independent qs) (two : 2 ≤ n)
    (encode : ∀ d, d ≤ s → P d → ∃ v : Vec, (∀ i, i < n → v i ≤ 2*s) ∧
      assigned s n (fun _ => 1) qs v ∧ v 1 - v 0 = d) :
    sumN (s+1) (fun d => bit (P d)) * divisorProduct qs ≤
      n^qs.length * (2*s)^n := by
  let B : Vec := fun _ => 1
  let F := fun (v : Vec) d => bit (assigned s n B qs v ∧ v 1-v 0=d)
  have lower : ∀ d, d < s+1 → bit (P d) ≤ grid s n (fun v => F v d) := by
    intro d dh
    by_cases h : P d
    · obtain ⟨v,bd,yes,eq⟩ := encode d (by omega) h
      rw [show bit (P d) = 1 by simp [bit,h]]
      apply grid_witness v bd
      intro w same
      have hw : assigned s n B qs w := by
        constructor
        · intro i hi
          rw [same i hi]
          exact yes.1 i hi
        intro p hp
        obtain ⟨i,hi,div⟩ := yes.2 p hp
        exact ⟨i,hi,by rw [same i hi]; exact div⟩
      have he : w 1 - w 0 = d := by rw [same 1 (by omega),same 0 (by omega),eq]
      simp [F,bit,hw,he]
    simp [bit,h]
  have upper : ∀ v, sumN (s+1) (F v) ≤ bit (assigned s n B qs v) := by
    intro v
    dsimp only [F]
    rw [S_one (P:=fun d => assigned s n B qs v ∧ v 1-v 0=d)
      (fun i j _ _ h h' => h.2.symm.trans h'.2)]
    apply bit_mono
    rintro ⟨_,_,p,_⟩
    exact p
  have bound := S_le (n:=s+1) (f:=fun d => bit (P d))
    (g:=fun d => grid s n (fun v => F v d)) lower
  rw [← grid_swap F] at bound
  have main := Nat.le_trans bound (grid_le upper)
  have init : allowed n qs B := fun _ _ => ⟨Nat.zero_lt_one,fun _ _ => Nat.gcd_one_right _⟩
  have mass1 : ∀ m, mass B m = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [mass,ih];rfl
  have cap := vector_bound (s:=s) cop init
  rw [mass1,Nat.one_mul] at cap
  exact Nat.le_trans (Nat.mul_le_mul_right _ main) cap

theorem least_of_exists {P : Nat → Prop} (e : ∃ t, P t) :
    ∃ t, P t ∧ ∀ x, P x → t ≤ x := by
  obtain ⟨a,ha⟩ := e
  induction a using Nat.strongInductionOn with
  | ind a ih =>
    by_cases ok : ∀ x, P x → a ≤ x
    · exact ⟨a,ha,ok⟩
    apply Classical.byContradiction
    intro no
    apply ok
    intro x hx
    by_cases le : a ≤ x
    · exact le
    exact False.elim (no (ih x (by omega) hx))

/-- A potential exception allows *any* successful block and distinguished
    member with the displayed divisibility. All starts share this one set. -/
def exception (s r J d : Nat) : Prop :=
  0 < d ∧ s/d = r ∧ ∃ k m R, Covers k s R ∧ InBlock k s m ∧
    ¬ d ∣ m ∧ d*J ≤ R ∧ Q J ∣ m

theorem encode_exception (pos : 0 < J) (large : s < Q J)
    (through : ∀ q, q ∈ qs → 0 < q ∧ q ≤ J) (exc : exception s r J d) :
    ∃ v : Vec, (∀ i, i < r+1 → v i ≤ 2*s) ∧
      assigned s (r+1) (fun _ => 1) qs v ∧ v 1 - v 0 = d := by
  obtain ⟨hd,hr,k,m,R,F,hm,miss,limit,base⟩ := exc
  obtain ⟨a,ha,da,had,_⟩ := exception_pair F hm hd miss limit base pos large
  let A := fun t => InBlock k s t ∧ d ∣ t
  obtain ⟨t,⟨ht,dt⟩,first⟩ := least_of_exists (P:=A) ⟨a,ha,da⟩
  have t1 : t+d ≤ k+s := Nat.le_trans (Nat.add_le_add (first a ⟨ha,da⟩)
    (Nat.le_refl d)) had.2
  let f := fun i => if t+i*d ≤ k+s then t+i*d else t
  have member : ∀ i, A (f i) := by
    intro i
    dsimp only [f]
    split
    next hi => exact ⟨⟨Nat.le_trans ht.1 (Nat.le_add_right _ _),hi⟩,
      Nat.dvd_add dt (Nat.dvd_mul_left _ _)⟩
    next => exact ⟨ht,dt⟩
  let v : Vec := fun i => s+f i-m
  have bound : ∀ i, v i ≤ 2*s := by
    intro i
    have := (member i).1.2
    have := hm.1
    dsimp only [v]
    omega
  have coord : ∀ i, gap s (v i) = gap m (f i) := by
    intro i
    have := (member i).1.1
    have := hm.2
    dsimp only [v,gap]
    omega
  refine ⟨v,fun i _ => bound i,⟨?_,?_⟩,?_⟩
  · intro i _
    have ne : f i ≠ m := fun e => miss (e ▸ (member i).2)
    have := (member i).1.1
    have := hm.2
    exact ⟨by dsimp only [v]; omega,Nat.one_dvd _⟩
  · intro q hq
    have bounds := through q hq
    obtain ⟨b,hb,db,_,_,dv⟩ := exception_cover F hm hd miss limit base q bounds.1 bounds.2
    have le := first b ⟨hb,db⟩
    have small : b-t ≤ s := by have := ht.1; have := hb.2; omega
    obtain ⟨i,hi⟩ := Nat.dvd_sub le db dt
    have size : i ≤ s/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm,←hi]
      exact small
    have bi : t+i*d=b := by rw [Nat.mul_comm,← hi];omega
    have eq : f i = b := by simp [f,bi,hb.2]
    exact ⟨i,by omega,by rw [coord,eq];exact dv⟩
  · have zz : f 0 = t := by simp [f]
    have oo : f 1 = t+d := by simp [f,t1]
    have := ht.1
    have := hm.2
    dsimp only [v]
    rw [zz,oo]
    omega

/-- Uniform in the starting point. With qs the top prime powers through J,
    the coefficient on the left is Q J and the exponent on r+1 is pi(J). -/
theorem exception_count (two : 0 < r) (pos : 0 < J) (large : s < Q J)
    (through : ∀ q, q ∈ qs → 0 < q ∧ q ≤ J) (cop : independent qs) :
    sumN (s+1) (fun d => bit (exception s r J d)) * divisorProduct qs ≤
      (r+1)^qs.length * (2*s)^(r+1) :=
  difference_bound (exception s r J) cop (by omega)
    (fun _ _ => encode_exception pos large through)

#print axioms vector_bound
#print axioms difference_bound
#print axioms encode_exception
#print axioms exception_count

end
end Blocks
