import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.SpecificLimits.Basic

/- Component PennyField -/
section

/- Exact field at denominator 2808. All computations below use integer
   data. The real interpretation uses x + i sqrt(3) y. -/
namespace Coin

abbrev Cell := ℤ × ℤ
abbrev Site := Cell × ℕ
abbrev Plane := ℝ × ℝ

structure K where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr
abbrev Point := K × K
abbrev Table := ℕ → Point

def K.plus (x y : K) : K := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def K.minus (x y : K) : K := ⟨x.a-y.a, x.b-y.b, x.c-y.c, x.d-y.d⟩
def K.times (n : ℤ) (x : K) : K := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def K.sqr (x : K) : K :=
  ⟨x.a*x.a + 33*x.b*x.b + 321*(x.c*x.c+33*x.d*x.d),
   2*(x.a*x.b+321*x.c*x.d),2*(x.a*x.c+33*x.b*x.d),2*(x.a*x.d+x.b*x.c)⟩

noncomputable def K.val (x : K) : ℝ :=
  x.a + x.b * Real.sqrt 33 + (x.c + x.d * Real.sqrt 33)*Real.sqrt 321

theorem K.val_plus (x y : K) : (x.plus y).val = x.val + y.val := by
  simp only [K.plus, K.val, Int.cast_add]
  ring

theorem K.val_minus (x y : K) : (x.minus y).val = x.val - y.val := by
  simp only [K.minus, K.val, Int.cast_sub]
  ring

theorem K.val_times (n : ℤ) (x : K) : (K.times n x).val = n*x.val := by
  simp only [K.times, K.val, Int.cast_mul]
  ring

private theorem sq_pair (a b t r : ℝ) (e : t^2 = r) :
    (a+b*t)^2 = a*a + r*b*b + 2*(a*b)*t := by
  rw [← e]
  ring

theorem K.val_sqr (x : K) : x.sqr.val = x.val^2 := by
  have e : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have f : Real.sqrt 321 ^ 2 = 321 := Real.sq_sqrt (by norm_num)
  simp only [K.sqr,K.val,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rw [sq_pair _ _ _ _ f]
  ring_nf
  rw [e]
  ring

def U : Point := (⟨48438,2574,0,0⟩,⟨-1170,78,0,0⟩)
def V : Point := (⟨-18954,1638,0,0⟩,⟨-30654,-1638,0,0⟩)
def step (z : Cell) : Point :=
  ((K.times z.1 U.1).plus (K.times z.2 V.1), (K.times z.1 U.2).plus (K.times z.2 V.2))
def move (p q : Point) : Point := (p.1.plus q.1,p.2.plus q.2)
def pos (T : Table) (s : Site) : Point := move (T s.2) (step s.1)

def norm (x y : Point) : K :=
  (x.1.minus y.1).sqr.plus (K.times 3 (x.2.minus y.2).sqr)
def isUnit (x y : Point) : Bool := decide (norm x y = ⟨7884864,0,0,0⟩)
noncomputable def flat (p : Point) : Plane := (p.1.val / 2808, p.2.val / 2808)
noncomputable def physical (p : Plane) : Plane := (p.1, Real.sqrt 3*p.2)
noncomputable def realSite (T : Table) (s : Site) : Plane := physical (flat (pos T s))
noncomputable def sqDist (p q : Plane) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2
noncomputable def dist (p q : Plane) : ℝ := Real.sqrt (sqDist p q)
noncomputable def cost (p q : Plane) : ℝ := (p.1-q.1)^2 + 3*(p.2-q.2)^2

theorem sq_physical (p q : Plane) : sqDist (physical p) (physical q) = cost p q := by
  simp only [sqDist,physical,cost,← mul_sub,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem norm_eq (p q : Point) : (norm p q).val = 7884864 * cost (flat p) (flat q) := by
  simp only [norm,K.val_plus,K.val_sqr,K.val_minus,K.val_times,Int.cast_ofNat,cost,flat]
  ring

theorem isUnit_spec {p q : Point} (h : isUnit p q = true) : cost (flat p) (flat q) = 1 := by
  have he : norm p q = ⟨7884864,0,0,0⟩ := of_decide_eq_true h
  have e := norm_eq p q
  rw [he] at e
  norm_num [K.val] at e
  linarith

theorem flat_move (p q : Point) : flat (move p q) = flat p + flat q := by
  ext <;> simp only [flat, move, Prod.fst_add, Prod.snd_add, K.val_plus,add_div]

theorem step_x (z : Cell) :
    (flat (step z)).1 = z.1 * (flat U).1 + z.2 * (flat V).1 := by
  simp only [flat,step,K.val_plus,K.val_times]
  ring

theorem step_y (z : Cell) :
    (flat (step z)).2 = z.1 * (flat U).2 + z.2 * (flat V).2 := by
  simp only [flat,step,K.val_plus,K.val_times]
  ring

theorem flat_step_add (z w : Cell) : flat (step (z+w)) = flat (step z) + flat (step w) := by
  ext <;> simp only [step_x,step_y,Prod.fst_add,Prod.snd_add,Int.cast_add] <;> ring

def push (z : Cell) (s : Site) : Site := (z+s.1,s.2)

theorem flat_push (T : Table) (z : Cell) (s : Site) :
    flat (pos T (push z s)) = flat (pos T s) + flat (step z) := by
  simp only [push,pos,flat_move,flat_step_add,add_assoc,add_comm,add_left_comm]

theorem cost_move (p q r : Plane) : cost (p+r) (q+r) = cost p q := by
  simp only [cost,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

theorem cost_flip (p q : Plane) : cost p q = cost q p := by
  simp only [cost]
  ring

theorem dist_push (T : Table) (z : Cell) (s t : Site) :
    dist (realSite T (push z s)) (realSite T (push z t)) = dist (realSite T s) (realSite T t) := by
  simp only [dist,realSite,sq_physical,flat_push,cost_move]

theorem unit_push (T : Table) (z : Cell) (s t : Site)
    (h : isUnit (pos T s) (pos T t) = true) :
    dist (realSite T (push z s)) (realSite T (push z t)) = 1 := by
  rw [dist_push]
  simp only [realSite,dist,sq_physical,isUnit_spec h,Real.sqrt_one]

end Coin
end

/- Component PennyBox -/
section

/- Outward bounds. Boxes use units of 1/1000 in the flat coordinates.
   To enclose a radical we only need the two integer square comparisons. -/
namespace Coin

def K.approx (p : K) : ℤ :=
  1000000*p.a + 5744562*p.b + 17916472*p.c + 102922300*p.d
def K.err (p : K) : ℤ := |p.b| + |p.c| + |p.d|

private theorem rad_diff (z q : ℝ) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (lo : q^2 ≤ z * 1000000^2) (hi : z * 1000000^2 ≤ (q+1)^2) :
    |Real.sqrt z * 1000000 - q| ≤ 1 := by
  have sq : (Real.sqrt z * 1000000)^2 = z * 1000000^2 := by
    rw [mul_pow,Real.sq_sqrt hz]
  rw [← sq] at lo hi
  have hn : 0 ≤ Real.sqrt z * 1000000 := by positivity
  apply abs_le.mpr
  constructor <;> nlinarith

private theorem rad_mul (p x y : ℝ) (h : |x*1000000-y| ≤ 1) :
    |p*(x*1000000-y)| ≤ |p| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h

theorem K.approx_bound (p : K) : |p.val * 1000000 - (p.approx : ℝ)| ≤ (p.err : ℝ) := by
  have h₁ := rad_mul (p.b:ℝ) _ _ (rad_diff 33 5744562 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  have h₂ := rad_mul (p.c:ℝ) _ _ (rad_diff 321 17916472 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  have h₃ := rad_mul (p.d:ℝ) _ _ (rad_diff 10593 102922300 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  have rt : Real.sqrt 10593 = Real.sqrt 33 * Real.sqrt 321 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 33)]
    norm_num
  rw [rt] at h₃
  have ht := abs_le.mp h₁
  have hu := abs_le.mp h₂
  have hv := abs_le.mp h₃
  simp only [K.val,K.approx,K.err,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_abs]
  exact abs_le.mpr (by constructor <;> linarith)

def enclosed (p : K) (lo hi : ℤ) : Bool :=
  decide (lo*2808000 ≤ p.approx - p.err) && decide (p.approx + p.err ≤ hi*2808000)

theorem enclosed_spec {p : K} {lo hi : ℤ} (h : enclosed p lo hi = true) :
    (lo : ℝ) ≤ p.val / 2808 * 1000 ∧ p.val / 2808 * 1000 ≤ (hi:ℝ) := by
  simp only [enclosed,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ : ((lo*2808000:ℤ):ℝ) ≤ ((p.approx - p.err:ℤ):ℝ) := Int.cast_le.mpr h.1
  have h₂ : ((p.approx + p.err:ℤ):ℝ) ≤ ((hi*2808000:ℤ):ℝ) := Int.cast_le.mpr h.2
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sub] at h₁ h₂
  have he := abs_le.mp p.approx_bound
  constructor <;> linarith

structure Box where
  l : ℤ
  r : ℤ
  b : ℤ
  t : ℤ
  deriving Repr

def Box.holds (a : Box) (p : Plane) : Prop :=
  ((a.l:ℝ) ≤ p.1*1000 ∧ p.1*1000 ≤ (a.r:ℝ)) ∧
  ((a.b:ℝ) ≤ p.2*1000 ∧ p.2*1000 ≤ (a.t:ℝ))

def Box.fits (a : Box) (p : Point) : Bool :=
  enclosed p.1 a.l a.r && enclosed p.2 a.b a.t

theorem Box.fits_sound {a : Box} {p : Point} (h : a.fits p = true) : a.holds (flat p) := by
  have t := (Bool.and_eq_true _ _).mp h
  exact ⟨enclosed_spec t.1,enclosed_spec t.2⟩

def Box.sub (a c : Box) : Bool :=
  decide (c.l ≤ a.l) && decide (a.r ≤ c.r) && decide (c.b ≤ a.b) && decide (a.t ≤ c.t)

theorem Box.sub_sound {a c : Box} {p : Plane} (h : a.sub c = true)
    (hp : a.holds p) : c.holds p := by
  simp only [Box.sub,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hr⟩,hb⟩,ht⟩ := h
  exact ⟨⟨(Int.cast_le.mpr hl).trans hp.1.1,hp.1.2.trans (Int.cast_le.mpr hr)⟩,
         ⟨(Int.cast_le.mpr hb).trans hp.2.1,hp.2.2.trans (Int.cast_le.mpr ht)⟩⟩

def Box.plus (a c : Box) : Box := ⟨a.l+c.l,a.r+c.r,a.b+c.b,a.t+c.t⟩

theorem Box.plus_sound {a c : Box} {p q : Plane} (hp : a.holds p) (hq : c.holds q) :
    (a.plus c).holds (p+q) := by
  simp only [Box.holds,Box.plus,Prod.fst_add,Prod.snd_add,Int.cast_add,add_mul] at *
  exact ⟨⟨add_le_add hp.1.1 hq.1.1,add_le_add hp.1.2 hq.1.2⟩,
         ⟨add_le_add hp.2.1 hq.2.1,add_le_add hp.2.2 hq.2.2⟩⟩

def gap (a b c d : ℤ) : ℤ := max 0 (max (a-d) (c-b))

private theorem gap_bound {a b c d : ℤ} {x y : ℝ}
    (hx : (a:ℝ) ≤ x*1000 ∧ x*1000 ≤ (b:ℝ)) (hy : (c:ℝ) ≤ y*1000 ∧ y*1000 ≤ (d:ℝ)) :
    ((gap a b c d : ℤ) : ℝ)^2 ≤ (x-y)^2*1000000 := by
  have h : ((gap a b c d : ℤ) : ℝ) ≤ |(x-y)*1000| := by
    simp only [gap,Int.cast_max,Int.cast_zero,Int.cast_sub]
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have he := pow_le_pow_left (by simp [gap] : 0 ≤ ((gap a b c d : ℤ):ℝ)) h 2
  rw [sq_abs,mul_pow] at he
  norm_num at he
  exact he

def Box.apart (a c : Box) : Bool :=
  let x := gap a.l a.r c.l c.r
  let y := gap a.b a.t c.b c.t
  decide (1000000 < x*x + 3*(y*y))

theorem Box.apart_sound {a c : Box} {p q : Plane} (h : a.apart c = true)
    (hp : a.holds p) (hq : c.holds q) : 1 < cost p q := by
  simp only [Box.apart,decide_eq_true_eq] at h
  have e := (Int.cast_lt (R := ℝ)).mpr h
  simp only [Int.cast_ofNat,Int.cast_mul,Int.cast_add] at e
  have ex := gap_bound hp.1 hq.1
  have ey := gap_bound hp.2 hq.2
  unfold cost
  linarith

end Coin

end

/- Component PennyFar -/
section

/- No truncation hypothesis. Five oriented differences suffice. -/
namespace Coin

abbrev Marks := ℕ → Bool
def frame : Box := ⟨-17000,17000,-8000,8000⟩

theorem U_bounds : 22 ≤ |(flat U).1| ∧ |(flat U).2| ≤ 1 := by
  have a : Box.fits ⟨22000,23000,-1000,1000⟩ U = true := by decide
  have h := Box.fits_sound a
  norm_num [Box.holds] at h
  exact ⟨le_trans (by linarith) (le_abs_self _),abs_le.mpr (by constructor <;> linarith)⟩

theorem V_bounds : |(flat V).1| ≤ 4 ∧ 14 ≤ |(flat V).2| := by
  have a : Box.fits ⟨-4000,4000,-15000,-14000⟩ V = true := by decide
  have h := Box.fits_sound a
  norm_num [Box.holds] at h
  exact ⟨abs_le.mpr (by constructor <;> linarith),le_trans (by linarith) (neg_le_abs _)⟩

private theorem dominant {u v a b x y k l r : ℝ} (big : k ≤ |u|) (small : |v| ≤ l)
    (dom : |b| ≤ |a|) (ha : 2 ≤ |a|) (hl : 0 ≤ l) (hk : l ≤ k)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (margin : 1+2*r < 2*(k-l)) :
    1 < (x-(y+(a*u+b*v)))^2 := by
  have main := abs_sub (a*u+b*v) (b*v)
  rw [add_sub_cancel_right,abs_mul,abs_mul] at main
  have inv := abs_sub (x-(y+(a*u+b*v))) (x-y)
  rw [show (x-(y+(a*u+b*v)))-(x-y) = -(a*u+b*v) by ring,abs_neg] at inv
  have l₁ := mul_le_mul_of_nonneg_left big (abs_nonneg a)
  have l₂ := mul_le_mul_of_nonneg_left small (abs_nonneg b)
  have l₃ := mul_le_mul_of_nonneg_right dom hl
  have l₄ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hk)
  have : 1 < |x-(y+(a*u+b*v))| := by linarith [abs_sub x y]
  simpa only [one_pow] using (sq_lt_sq.mpr (by simpa using this :
    |(1:ℝ)| < |x-(y+(a*u+b*v))|))

theorem far {p q : Plane} {z : Cell} (hp : frame.holds p) (hq : frame.holds q)
    (hz : 2 ≤ |z.1| ∨ 2 ≤ |z.2|) : 1 < cost p (q + flat (step z)) := by
  norm_num [frame, Box.holds] at hp hq
  have h : (2:ℝ) ≤ |(z.1:ℝ)| ∨ (2:ℝ) ≤ |(z.2:ℝ)| := by
    rcases hz with h|h
    · left
      exact_mod_cast h
    · right
      exact_mod_cast h
  simp only [cost,Prod.fst_add,Prod.snd_add,step_x,step_y]
  rcases le_total |(z.2:ℝ)| |(z.1:ℝ)| with h₁|h₂
  · have hg := dominant (x:=p.1) (y:=q.1) (r:=17) U_bounds.1 V_bounds.1 h₁
      (h.elim id (fun e => e.trans h₁)) (by norm_num) (by norm_num)
      (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      (by norm_num)
    exact lt_of_lt_of_le hg (le_add_of_nonneg_right (by positivity))
  · have hg := dominant (x:=p.2) (y:=q.2) (r:=8) V_bounds.2 U_bounds.2 h₂
      (h.elim (fun e => e.trans h₂) id) (by norm_num) (by norm_num)
      (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      (by norm_num)
    rw [add_comm ((z.2:ℝ)*_)] at hg
    linarith [sq_nonneg (p.1-(q.1+((z.1:ℝ)*(flat U).1+(z.2:ℝ)*(flat V).1)))]

def Good (T : Table) (M : Marks) (z : Cell) (i j : ℕ) : Prop :=
  (z = 0 → i ≠ j) →
  let d := cost (flat (T i)) (flat (T j) + flat (step z))
  1 ≤ d ∧ (M i = true → M j = true → 1 < d)

theorem good_strict {T : Table} {M : Marks} {z : Cell} {i j : ℕ}
    (h : 1 < cost (flat (T i)) (flat (T j) + flat (step z))) : Good T M z i j :=
  fun _ => ⟨h.le,fun _ _ => h⟩

theorem flat_step_zero : flat (step 0) = 0 := by
  ext <;> simp [step_x,step_y]

theorem flat_step_neg (z : Cell) : flat (step (-z)) = -flat (step z) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← flat_step_add,add_left_neg,flat_step_zero]

theorem good_flip {T : Table} {M : Marks} {z : Cell} {i j : ℕ}
    (h : Good T M (-z) j i) : Good T M z i j := by
  intro hn
  have hg := h (fun hz => (hn (neg_eq_zero.mp hz)).symm)
  dsimp only at hg ⊢
  have eq := cost_move (flat (T j)) (flat (T i) + flat (step (-z))) (flat (step z))
  rw [flat_step_neg,add_assoc,add_left_neg,add_zero,cost_flip] at eq
  rw [eq]
  rw [flat_step_neg] at hg
  exact ⟨hg.1,fun mi mj => hg.2 mj mi⟩

def near : List Cell := [(0,0),(0,1),(1,-1),(1,0),(1,1)]
theorem alternatives (z : Cell) : z ∈ near ∨ -z ∈ near ∨ 2 ≤ |z.1| ∨ 2 ≤ |z.2| := by
  rcases z with ⟨a,b⟩
  simp only [near,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,show -((a,b):Cell) = (-a,-b) from rfl,
    ← not_lt,abs_lt]
  omega

def Safe (T : Table) (M : Marks) : Prop :=
  ∀ s t : Site, s.2 < 410 → t.2 < 410 → s ≠ t →
  1 ≤ dist (realSite T s) (realSite T t) ∧
  (M s.2 = true → M t.2 = true → 1 < dist (realSite T s) (realSite T t))

theorem reduce_shifts {T : Table} {M : Marks}
    (frame_ok : ∀ i, i < 410 → frame.holds (flat (T i)))
    (small : ∀ z ∈ near, ∀ i j, i < 410 → j < 410 → Good T M z i j) :
    Safe T M := by
  rintro ⟨a,i⟩ ⟨b,j⟩ hi hj hne
  have hg : Good T M (b-a) i j := by
    rcases alternatives (b-a) with ha|hb|hc
    · exact small _ ha i j hi hj
    · exact good_flip (small _ hb j i hj hi)
    · exact good_strict (far (frame_ok _ hi) (frame_ok _ hj) hc)
  have h := hg (by
    intro e h
    exact hne (Prod.ext (sub_eq_zero.mp e).symm h))
  have ee : flat (step b) = flat (step (b-a)) + flat (step a) := by
    rw [← flat_step_add,sub_add_cancel]
  simp only [dist,realSite,sq_physical,pos,flat_move,ee,← add_assoc,cost_move]
  exact ⟨Real.one_le_sqrt.mpr h.1,fun mi mj => (Real.lt_sqrt (by norm_num)).mpr
    (by simpa only [one_pow] using h.2 mi mj)⟩

end Coin
end

/- Component PennyTree -/
section

/- A checked bounding-volume hierarchy. The list of point labels may be
   permuted or padded. A separate routing witness establishes coverage. -/
namespace Coin

inductive Tree where
  | leaf : Box → ℕ → Tree
  | fork : Box → Tree → Tree → Tree

namespace Tree
def box : Tree → Box
  | leaf b _ => b
  | fork b _ _ => b

def has (i : ℕ) : Tree → Prop
  | leaf _ j => i = j
  | fork _ l r => has i l ∨ has i r

def atPath (n : ℕ) : Tree → ℕ
  | leaf _ i => i
  | fork _ l r => if n % 2 = 0 then atPath (n/2) l else atPath (n/2) r

theorem atPath_mem (n : ℕ) (u : Tree) : has (atPath n u) u := by
  induction u generalizing n with
  | leaf _ _ => rfl
  | fork b l r hl hr =>
    rw [atPath,has]
    split
    · exact Or.inl (hl _)
    · exact Or.inr (hr _)

def covers (t : Tree) (route : ℕ → ℕ) : Bool :=
  (List.range 410).all fun i => decide (atPath (route i) t = i)

theorem covered {t : Tree} {route : ℕ → ℕ} (h : covers t route = true) :
    ∀ i, i < 410 → has i t := by
  intro i hi
  have he : atPath (route i) t = i := of_decide_eq_true
    (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  exact he ▸ atPath_mem (route i) t

def valid (T : Table) : Tree → Bool
  | leaf b i => b.fits (T i)
  | fork b l r => l.box.sub b && r.box.sub b && valid T l && valid T r

theorem valid_spec {T : Table} {t : Tree} (h : valid T t = true)
    {i : ℕ} (hi : has i t) : t.box.holds (flat (T i)) := by
  induction t with
  | leaf b j =>
    change i = j at hi
    subst i
    exact Box.fits_sound h
  | fork b l r hl hr =>
    simp only [valid,Bool.and_eq_true] at h
    rcases (show has i l ∨ has i r from hi) with hh|hh
    · exact Box.sub_sound h.1.1.1 (hl h.1.2 hh)
    · exact Box.sub_sound h.1.1.2 (hr h.2 hh)

def closeOK (T : Table) (M : Marks) (z : Cell) (i j : ℕ) : Bool :=
  (decide (z = 0) && decide (i = j)) ||
  (!(M i && M j) && isUnit (T i) (move (T j) (step z)))

theorem closeOK_spec {T : Table} {M : Marks} {z : Cell} {i j : ℕ}
    (h : closeOK T M z i j = true) : Good T M z i j := by
  intro hn
  simp only [closeOK, Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hz,he⟩|⟨hm,hu⟩
  · exact (hn hz he).elim
  · have h' := isUnit_spec hu
    rw [flat_move] at h'
    refine ⟨le_of_eq h'.symm,?_⟩
    intro hi hj
    simp [hi,hj] at hm

def cross (T : Table) (M : Marks) (z : Cell) (b : Box) : Tree → Tree → Bool
  | leaf a i, leaf c j => a.apart (c.plus b) || closeOK T M z i j
  | fork a l r, fork c u v =>
    a.apart (c.plus b) ||
      (cross T M z b l u && cross T M z b l v && cross T M z b r u && cross T M z b r v)
  | _, _ => false

private theorem boxes {T : Table} {M : Marks} {z : Cell} {b : Box} {s t : Tree}
    {i j : ℕ} (hb : b.fits (step z) = true)
    (hs : valid T s = true) (ht : valid T t = true)
    (hi : has i s) (hj : has j t) (h : s.box.apart (t.box.plus b) = true) : Good T M z i j :=
  good_strict (Box.apart_sound h (valid_spec hs hi)
    (Box.plus_sound (valid_spec ht hj) (Box.fits_sound hb)))

theorem cross_spec {T : Table} {M : Marks} {z : Cell} {b : Box} {s t : Tree}
    {i j : ℕ} (hb : b.fits (step z) = true)
    (hs : valid T s = true) (ht : valid T t = true)
    (hi : has i s) (hj : has j t)
    (h : cross T M z b s t = true) : Good T M z i j := by
  induction s generalizing t with
  | leaf a k =>
    cases t with
    | fork => simp [cross] at h
    | leaf c m =>
      rw [cross,Bool.or_eq_true] at h
      rcases h with h|h
      · exact boxes hb hs ht hi hj h
      · change i = k at hi
        change j = m at hj
        subst k
        subst m
        exact closeOK_spec h
  | fork a l r il ir =>
    cases t with
    | leaf => simp [cross] at h
    | fork c u v =>
      rw [cross,Bool.or_eq_true] at h
      rcases h with h|h
      · exact boxes hb hs ht hi hj h
      simp only [valid,Bool.and_eq_true] at hs ht h
      rw [has] at hi hj
      rcases hi with hi|hi <;> rcases hj with hj|hj
      · exact il hs.1.2 ht.1.2 hi hj h.1.1.1
      · exact il hs.1.2 ht.2 hi hj h.1.1.2
      · exact ir hs.2 ht.1.2 hi hj h.1.2
      · exact ir hs.2 ht.2 hi hj h.2

-- The zero-shift test may use symmetry to avoid duplicating work.
def within (T : Table) (M : Marks) : Tree → Bool
  | leaf _ _ => true
  | fork _ l r =>
    within T M l && within T M r && cross T M 0 ⟨0,0,0,0⟩ l r

theorem within_spec {T : Table} {M : Marks} {s : Tree}
    {i j : ℕ} (hs : valid T s = true) (hi : has i s) (hj : has j s)
    (h : within T M s = true) : Good T M 0 i j := by
  induction s with
  | leaf a k =>
    intro hn
    exact (hn rfl (Eq.trans (show i = k from hi) (Eq.symm (show j = k from hj)))).elim
  | fork a l r il ir =>
    simp only [valid,within,Bool.and_eq_true] at hs h
    rw [has] at hi hj
    have hh : Box.fits ⟨0,0,0,0⟩ (step 0) = true := by decide
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact il hs.1.2 hi hj h.1.1
    · exact cross_spec hh hs.1.2 hs.2 hi hj h.2
    · apply good_flip
      rw [neg_zero]
      exact cross_spec hh hs.1.2 hs.2 hj hi h.2
    · exact ir hs.2 hi hj h.1.2

end Tree
end Coin

end

/- Component PennyPoints -/
section

/- Generated from the integer cell data. -/
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Coin.Data

def pt (i : ℕ) : Point :=
  (if i < 205 then (if i < 102 then (if i < 51 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then (⟨2691,585,0,0⟩,⟨-10647,39,0,0⟩) else (if i < 2 then (⟨5499,585,0,0⟩,⟨-10647,39,0,0⟩) else (⟨8307,585,0,0⟩,⟨-10647,39,0,0⟩))) else (if i < 4 then (⟨1287,585,0,0⟩,⟨-9243,39,0,0⟩) else (if i < 5 then (⟨4095,585,0,0⟩,⟨-9243,39,0,0⟩) else (⟨6903,585,0,0⟩,⟨-9243,39,0,0⟩)))) else (if i < 9 then (if i < 7 then (⟨9711,585,0,0⟩,⟨-9243,39,0,0⟩) else (if i < 8 then (⟨-117,585,0,0⟩,⟨-7839,39,0,0⟩) else (⟨2691,585,0,0⟩,⟨-7839,39,0,0⟩))) else (if i < 10 then (⟨5499,585,0,0⟩,⟨-7839,39,0,0⟩) else (if i < 11 then (⟨8307,585,0,0⟩,⟨-7839,39,0,0⟩) else (⟨11115,585,0,0⟩,⟨-7839,39,0,0⟩))))) else (if i < 18 then (if i < 15 then (if i < 13 then (⟨-1521,585,0,0⟩,⟨-6435,39,0,0⟩) else (if i < 14 then (⟨1287,585,0,0⟩,⟨-6435,39,0,0⟩) else (⟨4095,585,0,0⟩,⟨-6435,39,0,0⟩))) else (if i < 16 then (⟨6903,585,0,0⟩,⟨-6435,39,0,0⟩) else (if i < 17 then (⟨9711,585,0,0⟩,⟨-6435,39,0,0⟩) else (⟨12519,585,0,0⟩,⟨-6435,39,0,0⟩)))) else (if i < 21 then (if i < 19 then (⟨-117,585,0,0⟩,⟨-5031,39,0,0⟩) else (if i < 20 then (⟨2691,585,0,0⟩,⟨-5031,39,0,0⟩) else (⟨5499,585,0,0⟩,⟨-5031,39,0,0⟩))) else (if i < 23 then (if i < 22 then (⟨8307,585,0,0⟩,⟨-5031,39,0,0⟩) else (⟨11115,585,0,0⟩,⟨-5031,39,0,0⟩)) else (if i < 24 then (⟨1287,585,0,0⟩,⟨-3627,39,0,0⟩) else (⟨4095,585,0,0⟩,⟨-3627,39,0,0⟩)))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then (⟨6903,585,0,0⟩,⟨-3627,39,0,0⟩) else (if i < 27 then (⟨9711,585,0,0⟩,⟨-3627,39,0,0⟩) else (⟨2691,585,0,0⟩,⟨-2223,39,0,0⟩))) else (if i < 29 then (⟨5499,585,0,0⟩,⟨-2223,39,0,0⟩) else (if i < 30 then (⟨8307,585,0,0⟩,⟨-2223,39,0,0⟩) else (⟨-2925,-351,0,0⟩,⟨-351,39,0,0⟩)))) else (if i < 34 then (if i < 32 then (⟨-1755,-117,0,0⟩,⟨-1521,117,0,0⟩) else (if i < 33 then (⟨-585,117,0,0⟩,⟨-2691,195,0,0⟩) else (⟨585,351,0,0⟩,⟨-3861,273,0,0⟩))) else (if i < 36 then (if i < 35 then (⟨-7605,-819,0,0⟩,⟨1989,-273,0,0⟩) else (⟨-6435,-585,0,0⟩,⟨819,-195,0,0⟩)) else (if i < 37 then (⟨-5265,-351,0,0⟩,⟨-351,-117,0,0⟩) else (⟨-4095,-117,0,0⟩,⟨-1521,-39,0,0⟩))))) else (if i < 44 then (if i < 41 then (if i < 39 then (⟨-2925,117,0,0⟩,⟨-2691,39,0,0⟩) else (if i < 40 then (⟨-1755,351,0,0⟩,⟨-3861,117,0,0⟩) else (⟨-9945,-819,0,0⟩,⟨1989,-429,0,0⟩))) else (if i < 42 then (⟨-8775,-585,0,0⟩,⟨819,-351,0,0⟩) else (if i < 43 then (⟨-7605,-351,0,0⟩,⟨-351,-273,0,0⟩) else (⟨-6435,-117,0,0⟩,⟨-1521,-195,0,0⟩)))) else (if i < 47 then (if i < 45 then (⟨-5265,117,0,0⟩,⟨-2691,-117,0,0⟩) else (if i < 46 then (⟨-4095,351,0,0⟩,⟨-3861,-39,0,0⟩) else (⟨-11115,-585,0,0⟩,⟨819,-507,0,0⟩))) else (if i < 49 then (if i < 48 then (⟨-9945,-351,0,0⟩,⟨-351,-429,0,0⟩) else (⟨-8775,-117,0,0⟩,⟨-1521,-351,0,0⟩)) else (if i < 50 then (⟨-7605,117,0,0⟩,⟨-2691,-273,0,0⟩) else (⟨-6435,351,0,0⟩,⟨-3861,-195,0,0⟩))))))) else (if i < 76 then (if i < 63 then (if i < 57 then (if i < 54 then (if i < 52 then (⟨-5265,585,0,0⟩,⟨-5031,-117,0,0⟩) else (if i < 53 then (⟨-12285,-351,0,0⟩,⟨-351,-585,0,0⟩) else (⟨-11115,-117,0,0⟩,⟨-1521,-507,0,0⟩))) else (if i < 55 then (⟨-9945,117,0,0⟩,⟨-2691,-429,0,0⟩) else (if i < 56 then (⟨-8775,351,0,0⟩,⟨-3861,-351,0,0⟩) else (⟨-7605,585,0,0⟩,⟨-5031,-273,0,0⟩)))) else (if i < 60 then (if i < 58 then (⟨-12285,117,0,0⟩,⟨-2691,-585,0,0⟩) else (if i < 59 then (⟨-11115,351,0,0⟩,⟨-3861,-507,0,0⟩) else (⟨-9945,585,0,0⟩,⟨-5031,-429,0,0⟩))) else (if i < 61 then (⟨-9243,351,0,0⟩,⟨-5265,-663,0,0⟩) else (if i < 62 then (⟨-7839,351,0,0⟩,⟨-6669,-663,0,0⟩) else (⟨-6435,351,0,0⟩,⟨-8073,-663,0,0⟩))))) else (if i < 69 then (if i < 66 then (if i < 64 then (⟨-5031,351,0,0⟩,⟨-9477,-663,0,0⟩) else (if i < 65 then (⟨-12051,351,0,0⟩,⟨-5265,-663,0,0⟩) else (⟨-10647,351,0,0⟩,⟨-6669,-663,0,0⟩))) else (if i < 67 then (⟨-9243,351,0,0⟩,⟨-8073,-663,0,0⟩) else (if i < 68 then (⟨-7839,351,0,0⟩,⟨-9477,-663,0,0⟩) else (⟨-6435,351,0,0⟩,⟨-10881,-663,0,0⟩)))) else (if i < 72 then (if i < 70 then (⟨-14859,351,0,0⟩,⟨-5265,-663,0,0⟩) else (if i < 71 then (⟨-13455,351,0,0⟩,⟨-6669,-663,0,0⟩) else (⟨-12051,351,0,0⟩,⟨-8073,-663,0,0⟩))) else (if i < 74 then (if i < 73 then (⟨-10647,351,0,0⟩,⟨-9477,-663,0,0⟩) else (⟨-9243,351,0,0⟩,⟨-10881,-663,0,0⟩)) else (if i < 75 then (⟨-7839,351,0,0⟩,⟨-12285,-663,0,0⟩) else (⟨-14859,351,0,0⟩,⟨-8073,-663,0,0⟩)))))) else (if i < 89 then (if i < 82 then (if i < 79 then (if i < 77 then (⟨-13455,351,0,0⟩,⟨-9477,-663,0,0⟩) else (if i < 78 then (⟨-12051,351,0,0⟩,⟨-10881,-663,0,0⟩) else (⟨-10647,351,0,0⟩,⟨-12285,-663,0,0⟩))) else (if i < 80 then (⟨-9243,351,0,0⟩,⟨-13689,-663,0,0⟩) else (if i < 81 then (⟨-16263,351,0,0⟩,⟨-9477,-663,0,0⟩) else (⟨-14859,351,0,0⟩,⟨-10881,-663,0,0⟩)))) else (if i < 85 then (if i < 83 then (⟨-13455,351,0,0⟩,⟨-12285,-663,0,0⟩) else (if i < 84 then (⟨-12051,351,0,0⟩,⟨-13689,-663,0,0⟩) else (⟨-17667,351,0,0⟩,⟨-10881,-663,0,0⟩))) else (if i < 87 then (if i < 86 then (⟨-16263,351,0,0⟩,⟨-12285,-663,0,0⟩) else (⟨-14859,351,0,0⟩,⟨-13689,-663,0,0⟩)) else (if i < 88 then (⟨-19071,351,0,0⟩,⟨-9477,-663,0,0⟩) else (⟨-20097,351,-126,0⟩,⟨-7083,-663,-18,0⟩))))) else (if i < 95 then (if i < 92 then (if i < 90 then (⟨-17019,351,-216,0⟩,⟨-5373,-663,36,0⟩) else (if i < 91 then (⟨-16263,351,0,0⟩,⟨-3861,-663,0,0⟩) else (⟨-18387,351,-72,0⟩,⟨-8109,-663,12,0⟩))) else (if i < 93 then (⟨-20781,351,-54,0⟩,⟨-8451,-663,-30,0⟩) else (if i < 94 then (⟨-17703,351,-144,0⟩,⟨-6741,-663,24,0⟩) else (⟨-19413,351,-198,0⟩,⟨-5715,-663,-6,0⟩)))) else (if i < 98 then (if i < 96 then (⟨-15885,351,-126,0⟩,⟨-4743,-663,-18,0⟩) else (if i < 97 then (⟨-17397,351,-90,0⟩,⟨-4491,-663,54,0⟩) else (⟨3393,351,0,0⟩,⟨-10881,-195,0,0⟩))) else (if i < 100 then (if i < 99 then (⟨1053,351,0,0⟩,⟨-10881,-351,0,0⟩) else (⟨-1287,351,0,0⟩,⟨-10881,-507,0,0⟩)) else (if i < 101 then (⟨4563,585,0,0⟩,⟨-12051,-117,0,0⟩) else (⟨2223,585,0,0⟩,⟨-12051,-273,0,0⟩)))))))) else (if i < 153 then (if i < 127 then (if i < 114 then (if i < 108 then (if i < 105 then (if i < 103 then (⟨-117,585,0,0⟩,⟨-12051,-429,0,0⟩) else (if i < 104 then (⟨-2457,585,0,0⟩,⟨-12051,-585,0,0⟩) else (⟨-4797,585,0,0⟩,⟨-12051,-741,0,0⟩))) else (if i < 106 then (⟨-7137,585,0,0⟩,⟨-12051,-897,0,0⟩) else (if i < 107 then (⟨5733,819,0,0⟩,⟨-13221,-39,0,0⟩) else (⟨3393,819,0,0⟩,⟨-13221,-195,0,0⟩)))) else (if i < 111 then (if i < 109 then (⟨1053,819,0,0⟩,⟨-13221,-351,0,0⟩) else (if i < 110 then (⟨-1287,819,0,0⟩,⟨-13221,-507,0,0⟩) else (⟨-3627,819,0,0⟩,⟨-13221,-663,0,0⟩))) else (if i < 112 then (⟨-5967,819,0,0⟩,⟨-13221,-819,0,0⟩) else (if i < 113 then (⟨2223,1053,0,0⟩,⟨-14391,-273,0,0⟩) else (⟨-117,1053,0,0⟩,⟨-14391,-429,0,0⟩))))) else (if i < 120 then (if i < 117 then (if i < 115 then (⟨-2457,1053,0,0⟩,⟨-14391,-585,0,0⟩) else (if i < 116 then (⟨-4797,1053,0,0⟩,⟨-14391,-741,0,0⟩) else (⟨-7137,1053,0,0⟩,⟨-14391,-897,0,0⟩))) else (if i < 118 then (⟨1053,1287,0,0⟩,⟨-15561,-351,0,0⟩) else (if i < 119 then (⟨-1287,1287,0,0⟩,⟨-15561,-507,0,0⟩) else (⟨-3627,1287,0,0⟩,⟨-15561,-663,0,0⟩)))) else (if i < 123 then (if i < 121 then (⟨-5967,1287,0,0⟩,⟨-15561,-819,0,0⟩) else (if i < 122 then (⟨-117,1521,0,0⟩,⟨-16731,-429,0,0⟩) else (⟨-2457,1521,0,0⟩,⟨-16731,-585,0,0⟩))) else (if i < 125 then (if i < 124 then (⟨-4797,1521,0,0⟩,⟨-16731,-741,0,0⟩) else (⟨2223,1521,0,0⟩,⟨-16731,-273,0,0⟩)) else (if i < 126 then (⟨5643,1407,30,12⟩,⟨-16161,-45,-60,2⟩) else (⟨6498,1008,135,15⟩,⟨-14166,12,-75,9⟩)))))) else (if i < 140 then (if i < 133 then (if i < 130 then (if i < 128 then (⟨8073,819,0,0⟩,⟨-13221,117,0,0⟩) else (if i < 129 then (⟨3648,1350,45,5⟩,⟨-15876,-178,-25,3⟩) else (⟨4218,1578,-15,7⟩,⟨-17016,-140,-35,-1⟩))) else (if i < 131 then (⟨5073,1179,90,10⟩,⟨-15021,-83,-50,6⟩) else (if i < 132 then (⟨7068,1236,75,17⟩,⟨-15306,50,-85,5⟩) else (⟨6813,861,30,12⟩,⟨-13431,33,-60,2⟩)))) else (if i < 136 then (if i < 134 then (⟨7758,966,105,3⟩,⟨-13956,96,-15,7⟩) else (if i < 135 then (⟨-2691,-585,0,0⟩,⟨10647,-39,0,0⟩) else (⟨-5499,-585,0,0⟩,⟨10647,-39,0,0⟩))) else (if i < 138 then (if i < 137 then (⟨-8307,-585,0,0⟩,⟨10647,-39,0,0⟩) else (⟨-1287,-585,0,0⟩,⟨9243,-39,0,0⟩)) else (if i < 139 then (⟨-4095,-585,0,0⟩,⟨9243,-39,0,0⟩) else (⟨-6903,-585,0,0⟩,⟨9243,-39,0,0⟩))))) else (if i < 146 then (if i < 143 then (if i < 141 then (⟨-9711,-585,0,0⟩,⟨9243,-39,0,0⟩) else (if i < 142 then (⟨117,-585,0,0⟩,⟨7839,-39,0,0⟩) else (⟨-2691,-585,0,0⟩,⟨7839,-39,0,0⟩))) else (if i < 144 then (⟨-5499,-585,0,0⟩,⟨7839,-39,0,0⟩) else (if i < 145 then (⟨-8307,-585,0,0⟩,⟨7839,-39,0,0⟩) else (⟨-11115,-585,0,0⟩,⟨7839,-39,0,0⟩)))) else (if i < 149 then (if i < 147 then (⟨1521,-585,0,0⟩,⟨6435,-39,0,0⟩) else (if i < 148 then (⟨-1287,-585,0,0⟩,⟨6435,-39,0,0⟩) else (⟨-4095,-585,0,0⟩,⟨6435,-39,0,0⟩))) else (if i < 151 then (if i < 150 then (⟨-6903,-585,0,0⟩,⟨6435,-39,0,0⟩) else (⟨-9711,-585,0,0⟩,⟨6435,-39,0,0⟩)) else (if i < 152 then (⟨-12519,-585,0,0⟩,⟨6435,-39,0,0⟩) else (⟨117,-585,0,0⟩,⟨5031,-39,0,0⟩))))))) else (if i < 179 then (if i < 166 then (if i < 159 then (if i < 156 then (if i < 154 then (⟨-2691,-585,0,0⟩,⟨5031,-39,0,0⟩) else (if i < 155 then (⟨-5499,-585,0,0⟩,⟨5031,-39,0,0⟩) else (⟨-8307,-585,0,0⟩,⟨5031,-39,0,0⟩))) else (if i < 157 then (⟨-11115,-585,0,0⟩,⟨5031,-39,0,0⟩) else (if i < 158 then (⟨-1287,-585,0,0⟩,⟨3627,-39,0,0⟩) else (⟨-4095,-585,0,0⟩,⟨3627,-39,0,0⟩)))) else (if i < 162 then (if i < 160 then (⟨-6903,-585,0,0⟩,⟨3627,-39,0,0⟩) else (if i < 161 then (⟨-9711,-585,0,0⟩,⟨3627,-39,0,0⟩) else (⟨-2691,-585,0,0⟩,⟨2223,-39,0,0⟩))) else (if i < 164 then (if i < 163 then (⟨-5499,-585,0,0⟩,⟨2223,-39,0,0⟩) else (⟨-8307,-585,0,0⟩,⟨2223,-39,0,0⟩)) else (if i < 165 then (⟨2925,351,0,0⟩,⟨351,-39,0,0⟩) else (⟨1755,117,0,0⟩,⟨1521,-117,0,0⟩))))) else (if i < 172 then (if i < 169 then (if i < 167 then (⟨585,-117,0,0⟩,⟨2691,-195,0,0⟩) else (if i < 168 then (⟨-585,-351,0,0⟩,⟨3861,-273,0,0⟩) else (⟨7605,819,0,0⟩,⟨-1989,273,0,0⟩))) else (if i < 170 then (⟨6435,585,0,0⟩,⟨-819,195,0,0⟩) else (if i < 171 then (⟨5265,351,0,0⟩,⟨351,117,0,0⟩) else (⟨4095,117,0,0⟩,⟨1521,39,0,0⟩)))) else (if i < 175 then (if i < 173 then (⟨2925,-117,0,0⟩,⟨2691,-39,0,0⟩) else (if i < 174 then (⟨1755,-351,0,0⟩,⟨3861,-117,0,0⟩) else (⟨9945,819,0,0⟩,⟨-1989,429,0,0⟩))) else (if i < 177 then (if i < 176 then (⟨8775,585,0,0⟩,⟨-819,351,0,0⟩) else (⟨7605,351,0,0⟩,⟨351,273,0,0⟩)) else (if i < 178 then (⟨6435,117,0,0⟩,⟨1521,195,0,0⟩) else (⟨5265,-117,0,0⟩,⟨2691,117,0,0⟩)))))) else (if i < 192 then (if i < 185 then (if i < 182 then (if i < 180 then (⟨4095,-351,0,0⟩,⟨3861,39,0,0⟩) else (if i < 181 then (⟨11115,585,0,0⟩,⟨-819,507,0,0⟩) else (⟨9945,351,0,0⟩,⟨351,429,0,0⟩))) else (if i < 183 then (⟨8775,117,0,0⟩,⟨1521,351,0,0⟩) else (if i < 184 then (⟨7605,-117,0,0⟩,⟨2691,273,0,0⟩) else (⟨6435,-351,0,0⟩,⟨3861,195,0,0⟩)))) else (if i < 188 then (if i < 186 then (⟨5265,-585,0,0⟩,⟨5031,117,0,0⟩) else (if i < 187 then (⟨12285,351,0,0⟩,⟨351,585,0,0⟩) else (⟨11115,117,0,0⟩,⟨1521,507,0,0⟩))) else (if i < 190 then (if i < 189 then (⟨9945,-117,0,0⟩,⟨2691,429,0,0⟩) else (⟨8775,-351,0,0⟩,⟨3861,351,0,0⟩)) else (if i < 191 then (⟨7605,-585,0,0⟩,⟨5031,273,0,0⟩) else (⟨12285,-117,0,0⟩,⟨2691,585,0,0⟩))))) else (if i < 198 then (if i < 195 then (if i < 193 then (⟨11115,-351,0,0⟩,⟨3861,507,0,0⟩) else (if i < 194 then (⟨9945,-585,0,0⟩,⟨5031,429,0,0⟩) else (⟨9243,-351,0,0⟩,⟨5265,663,0,0⟩))) else (if i < 196 then (⟨7839,-351,0,0⟩,⟨6669,663,0,0⟩) else (if i < 197 then (⟨6435,-351,0,0⟩,⟨8073,663,0,0⟩) else (⟨5031,-351,0,0⟩,⟨9477,663,0,0⟩)))) else (if i < 201 then (if i < 199 then (⟨12051,-351,0,0⟩,⟨5265,663,0,0⟩) else (if i < 200 then (⟨10647,-351,0,0⟩,⟨6669,663,0,0⟩) else (⟨9243,-351,0,0⟩,⟨8073,663,0,0⟩))) else (if i < 203 then (if i < 202 then (⟨7839,-351,0,0⟩,⟨9477,663,0,0⟩) else (⟨6435,-351,0,0⟩,⟨10881,663,0,0⟩)) else (if i < 204 then (⟨14859,-351,0,0⟩,⟨5265,663,0,0⟩) else (⟨13455,-351,0,0⟩,⟨6669,663,0,0⟩))))))))) else (if i < 307 then (if i < 256 then (if i < 230 then (if i < 217 then (if i < 211 then (if i < 208 then (if i < 206 then (⟨12051,-351,0,0⟩,⟨8073,663,0,0⟩) else (if i < 207 then (⟨10647,-351,0,0⟩,⟨9477,663,0,0⟩) else (⟨9243,-351,0,0⟩,⟨10881,663,0,0⟩))) else (if i < 209 then (⟨7839,-351,0,0⟩,⟨12285,663,0,0⟩) else (if i < 210 then (⟨14859,-351,0,0⟩,⟨8073,663,0,0⟩) else (⟨13455,-351,0,0⟩,⟨9477,663,0,0⟩)))) else (if i < 214 then (if i < 212 then (⟨12051,-351,0,0⟩,⟨10881,663,0,0⟩) else (if i < 213 then (⟨10647,-351,0,0⟩,⟨12285,663,0,0⟩) else (⟨9243,-351,0,0⟩,⟨13689,663,0,0⟩))) else (if i < 215 then (⟨16263,-351,0,0⟩,⟨9477,663,0,0⟩) else (if i < 216 then (⟨14859,-351,0,0⟩,⟨10881,663,0,0⟩) else (⟨13455,-351,0,0⟩,⟨12285,663,0,0⟩))))) else (if i < 223 then (if i < 220 then (if i < 218 then (⟨12051,-351,0,0⟩,⟨13689,663,0,0⟩) else (if i < 219 then (⟨17667,-351,0,0⟩,⟨10881,663,0,0⟩) else (⟨16263,-351,0,0⟩,⟨12285,663,0,0⟩))) else (if i < 221 then (⟨14859,-351,0,0⟩,⟨13689,663,0,0⟩) else (if i < 222 then (⟨19071,-351,0,0⟩,⟨9477,663,0,0⟩) else (⟨20097,-351,126,0⟩,⟨7083,663,18,0⟩)))) else (if i < 226 then (if i < 224 then (⟨17019,-351,216,0⟩,⟨5373,663,-36,0⟩) else (if i < 225 then (⟨16263,-351,0,0⟩,⟨3861,663,0,0⟩) else (⟨18387,-351,72,0⟩,⟨8109,663,-12,0⟩))) else (if i < 228 then (if i < 227 then (⟨20781,-351,54,0⟩,⟨8451,663,30,0⟩) else (⟨17703,-351,144,0⟩,⟨6741,663,-24,0⟩)) else (if i < 229 then (⟨19413,-351,198,0⟩,⟨5715,663,6,0⟩) else (⟨15885,-351,126,0⟩,⟨4743,663,18,0⟩)))))) else (if i < 243 then (if i < 236 then (if i < 233 then (if i < 231 then (⟨17397,-351,90,0⟩,⟨4491,663,-54,0⟩) else (if i < 232 then (⟨-3393,-351,0,0⟩,⟨10881,195,0,0⟩) else (⟨-1053,-351,0,0⟩,⟨10881,351,0,0⟩))) else (if i < 234 then (⟨1287,-351,0,0⟩,⟨10881,507,0,0⟩) else (if i < 235 then (⟨-4563,-585,0,0⟩,⟨12051,117,0,0⟩) else (⟨-2223,-585,0,0⟩,⟨12051,273,0,0⟩)))) else (if i < 239 then (if i < 237 then (⟨117,-585,0,0⟩,⟨12051,429,0,0⟩) else (if i < 238 then (⟨2457,-585,0,0⟩,⟨12051,585,0,0⟩) else (⟨4797,-585,0,0⟩,⟨12051,741,0,0⟩))) else (if i < 241 then (if i < 240 then (⟨7137,-585,0,0⟩,⟨12051,897,0,0⟩) else (⟨-5733,-819,0,0⟩,⟨13221,39,0,0⟩)) else (if i < 242 then (⟨-3393,-819,0,0⟩,⟨13221,195,0,0⟩) else (⟨-1053,-819,0,0⟩,⟨13221,351,0,0⟩))))) else (if i < 249 then (if i < 246 then (if i < 244 then (⟨1287,-819,0,0⟩,⟨13221,507,0,0⟩) else (if i < 245 then (⟨3627,-819,0,0⟩,⟨13221,663,0,0⟩) else (⟨5967,-819,0,0⟩,⟨13221,819,0,0⟩))) else (if i < 247 then (⟨-2223,-1053,0,0⟩,⟨14391,273,0,0⟩) else (if i < 248 then (⟨117,-1053,0,0⟩,⟨14391,429,0,0⟩) else (⟨2457,-1053,0,0⟩,⟨14391,585,0,0⟩)))) else (if i < 252 then (if i < 250 then (⟨4797,-1053,0,0⟩,⟨14391,741,0,0⟩) else (if i < 251 then (⟨7137,-1053,0,0⟩,⟨14391,897,0,0⟩) else (⟨-1053,-1287,0,0⟩,⟨15561,351,0,0⟩))) else (if i < 254 then (if i < 253 then (⟨1287,-1287,0,0⟩,⟨15561,507,0,0⟩) else (⟨3627,-1287,0,0⟩,⟨15561,663,0,0⟩)) else (if i < 255 then (⟨5967,-1287,0,0⟩,⟨15561,819,0,0⟩) else (⟨117,-1521,0,0⟩,⟨16731,429,0,0⟩))))))) else (if i < 281 then (if i < 268 then (if i < 262 then (if i < 259 then (if i < 257 then (⟨2457,-1521,0,0⟩,⟨16731,585,0,0⟩) else (if i < 258 then (⟨4797,-1521,0,0⟩,⟨16731,741,0,0⟩) else (⟨-2223,-1521,0,0⟩,⟨16731,273,0,0⟩))) else (if i < 260 then (⟨-5643,-1407,-30,-12⟩,⟨16161,45,60,-2⟩) else (if i < 261 then (⟨-6498,-1008,-135,-15⟩,⟨14166,-12,75,-9⟩) else (⟨-8073,-819,0,0⟩,⟨13221,-117,0,0⟩)))) else (if i < 265 then (if i < 263 then (⟨-3648,-1350,-45,-5⟩,⟨15876,178,25,-3⟩) else (if i < 264 then (⟨-4218,-1578,15,-7⟩,⟨17016,140,35,1⟩) else (⟨-5073,-1179,-90,-10⟩,⟨15021,83,50,-6⟩))) else (if i < 266 then (⟨-7068,-1236,-75,-17⟩,⟨15306,-50,85,-5⟩) else (if i < 267 then (⟨-6813,-861,-30,-12⟩,⟨13431,-33,60,-2⟩) else (⟨-7758,-966,-105,-3⟩,⟨13956,-96,15,-7⟩))))) else (if i < 274 then (if i < 271 then (if i < 269 then (⟨14859,585,0,0⟩,⟨-9243,-117,0,0⟩) else (if i < 270 then (⟨13689,819,0,0⟩,⟨-8073,-39,0,0⟩) else (⟨12519,1053,0,0⟩,⟨-6903,39,0,0⟩))) else (if i < 272 then (⟨17199,585,0,0⟩,⟨-9243,-273,0,0⟩) else (if i < 273 then (⟨16029,819,0,0⟩,⟨-8073,-195,0,0⟩) else (⟨14859,1053,0,0⟩,⟨-6903,-117,0,0⟩)))) else (if i < 277 then (if i < 275 then (⟨13689,1287,0,0⟩,⟨-5733,-39,0,0⟩) else (if i < 276 then (⟨18369,819,0,0⟩,⟨-8073,-351,0,0⟩) else (⟨17199,1053,0,0⟩,⟨-6903,-273,0,0⟩))) else (if i < 279 then (if i < 278 then (⟨16029,1287,0,0⟩,⟨-5733,-195,0,0⟩) else (⟨14859,1521,0,0⟩,⟨-4563,-117,0,0⟩)) else (if i < 280 then (⟨19539,1053,0,0⟩,⟨-6903,-429,0,0⟩) else (⟨18369,1287,0,0⟩,⟨-5733,-351,0,0⟩)))))) else (if i < 294 then (if i < 287 then (if i < 284 then (if i < 282 then (⟨17199,1521,0,0⟩,⟨-4563,-273,0,0⟩) else (if i < 283 then (⟨16029,1755,0,0⟩,⟨-3393,-195,0,0⟩) else (⟨20709,1287,0,0⟩,⟨-5733,-507,0,0⟩))) else (if i < 285 then (⟨19539,1521,0,0⟩,⟨-4563,-429,0,0⟩) else (if i < 286 then (⟨18369,1755,0,0⟩,⟨-3393,-351,0,0⟩) else (⟨23049,1287,0,0⟩,⟨-5733,-663,0,0⟩)))) else (if i < 290 then (if i < 288 then (⟨21879,1521,0,0⟩,⟨-4563,-585,0,0⟩) else (if i < 289 then (⟨24219,1521,0,0⟩,⟨-4563,-741,0,0⟩) else (⟨25389,1287,0,0⟩,⟨-5733,-819,0,0⟩))) else (if i < 292 then (if i < 291 then (⟨24534,888,105,-3⟩,⟨-7728,-762,-15,-7⟩) else (⟨21114,774,135,-15⟩,⟨-8298,-534,-75,-9⟩)) else (if i < 293 then (⟨19539,585,0,0⟩,⟨-9243,-429,0,0⟩) else (⟨23964,1116,45,-5⟩,⟨-6588,-724,-25,-3⟩))))) else (if i < 300 then (if i < 297 then (if i < 295 then (⟨25959,1059,60,2⟩,⟨-6873,-857,10,-4⟩) else (if i < 296 then (⟨22539,945,90,-10⟩,⟨-7443,-629,-50,-6⟩) else (⟨23109,717,150,-8⟩,⟨-8583,-667,-40,-10⟩))) else (if i < 298 then (⟨19854,732,105,-3⟩,⟨-8508,-450,-15,-7⟩) else (if i < 299 then (⟨20799,627,30,-12⟩,⟨-9033,-513,-60,-2⟩) else (⟨22113,1755,0,0⟩,⟨-1989,-507,0,0⟩)))) else (if i < 303 then (if i < 301 then (⟨23517,1755,0,0⟩,⟨-3393,-507,0,0⟩) else (if i < 302 then (⟨24921,1755,0,0⟩,⟨-4797,-507,0,0⟩) else (⟨23517,1755,0,0⟩,⟨-585,-507,0,0⟩))) else (if i < 305 then (if i < 304 then (⟨24921,1755,0,0⟩,⟨-1989,-507,0,0⟩) else (⟨26325,1755,0,0⟩,⟨-3393,-507,0,0⟩)) else (if i < 306 then (⟨27729,1755,0,0⟩,⟨-4797,-507,0,0⟩) else (⟨26325,1755,0,0⟩,⟨-585,-507,0,0⟩)))))))) else (if i < 358 then (if i < 332 then (if i < 319 then (if i < 313 then (if i < 310 then (if i < 308 then (⟨27729,1755,0,0⟩,⟨-1989,-507,0,0⟩) else (if i < 309 then (⟨29133,1755,0,0⟩,⟨-3393,-507,0,0⟩) else (⟨30537,1755,0,0⟩,⟨-4797,-507,0,0⟩))) else (if i < 311 then (⟨29133,1755,0,0⟩,⟨-585,-507,0,0⟩) else (if i < 312 then (⟨30537,1755,0,0⟩,⟨-1989,-507,0,0⟩) else (⟨31941,1755,0,0⟩,⟨-3393,-507,0,0⟩)))) else (if i < 316 then (if i < 314 then (⟨33345,1755,0,0⟩,⟨-4797,-507,0,0⟩) else (if i < 315 then (⟨31941,1755,0,0⟩,⟨-585,-507,0,0⟩) else (⟨33345,1755,0,0⟩,⟨-1989,-507,0,0⟩))) else (if i < 317 then (⟨34749,1755,0,0⟩,⟨-3393,-507,0,0⟩) else (if i < 318 then (⟨33345,1755,0,0⟩,⟨819,-507,0,0⟩) else (⟨34749,1755,0,0⟩,⟨-585,-507,0,0⟩))))) else (if i < 325 then (if i < 322 then (if i < 320 then (⟨36153,1755,0,0⟩,⟨-1989,-507,0,0⟩) else (if i < 321 then (⟨24921,1755,0,0⟩,⟨819,-507,0,0⟩) else (⟨27999,1755,-90,0⟩,⟨2529,-507,54,0⟩))) else (if i < 323 then (⟨32103,1755,-54,0⟩,⟨1845,-507,126,0⟩) else (if i < 324 then (⟨34749,1755,0,0⟩,⟨2223,-507,0,0⟩) else (⟨27315,1755,-18,0⟩,⟨1161,-507,42,0⟩)))) else (if i < 328 then (if i < 326 then (⟨25605,1755,-72,0⟩,⟨2187,-507,12,0⟩) else (if i < 327 then (⟨29709,1755,-36,0⟩,⟨1503,-507,84,0⟩) else (⟨30393,1755,-108,0⟩,⟨2871,-507,96,0⟩))) else (if i < 330 then (if i < 329 then (⟨33615,1755,-90,0⟩,⟨1593,-507,54,0⟩) else (⟨33237,1755,36,0⟩,⟨2475,-507,72,0⟩)) else (if i < 331 then (⟨-14859,-585,0,0⟩,⟨9243,117,0,0⟩) else (⟨-13689,-819,0,0⟩,⟨8073,39,0,0⟩)))))) else (if i < 345 then (if i < 338 then (if i < 335 then (if i < 333 then (⟨-12519,-1053,0,0⟩,⟨6903,-39,0,0⟩) else (if i < 334 then (⟨-17199,-585,0,0⟩,⟨9243,273,0,0⟩) else (⟨-16029,-819,0,0⟩,⟨8073,195,0,0⟩))) else (if i < 336 then (⟨-14859,-1053,0,0⟩,⟨6903,117,0,0⟩) else (if i < 337 then (⟨-13689,-1287,0,0⟩,⟨5733,39,0,0⟩) else (⟨-18369,-819,0,0⟩,⟨8073,351,0,0⟩)))) else (if i < 341 then (if i < 339 then (⟨-17199,-1053,0,0⟩,⟨6903,273,0,0⟩) else (if i < 340 then (⟨-16029,-1287,0,0⟩,⟨5733,195,0,0⟩) else (⟨-14859,-1521,0,0⟩,⟨4563,117,0,0⟩))) else (if i < 343 then (if i < 342 then (⟨-19539,-1053,0,0⟩,⟨6903,429,0,0⟩) else (⟨-18369,-1287,0,0⟩,⟨5733,351,0,0⟩)) else (if i < 344 then (⟨-17199,-1521,0,0⟩,⟨4563,273,0,0⟩) else (⟨-16029,-1755,0,0⟩,⟨3393,195,0,0⟩))))) else (if i < 351 then (if i < 348 then (if i < 346 then (⟨-20709,-1287,0,0⟩,⟨5733,507,0,0⟩) else (if i < 347 then (⟨-19539,-1521,0,0⟩,⟨4563,429,0,0⟩) else (⟨-18369,-1755,0,0⟩,⟨3393,351,0,0⟩))) else (if i < 349 then (⟨-23049,-1287,0,0⟩,⟨5733,663,0,0⟩) else (if i < 350 then (⟨-21879,-1521,0,0⟩,⟨4563,585,0,0⟩) else (⟨-24219,-1521,0,0⟩,⟨4563,741,0,0⟩)))) else (if i < 354 then (if i < 352 then (⟨-25389,-1287,0,0⟩,⟨5733,819,0,0⟩) else (if i < 353 then (⟨-24534,-888,-105,3⟩,⟨7728,762,15,7⟩) else (⟨-21114,-774,-135,15⟩,⟨8298,534,75,9⟩))) else (if i < 356 then (if i < 355 then (⟨-19539,-585,0,0⟩,⟨9243,429,0,0⟩) else (⟨-23964,-1116,-45,5⟩,⟨6588,724,25,3⟩)) else (if i < 357 then (⟨-25959,-1059,-60,-2⟩,⟨6873,857,-10,4⟩) else (⟨-22539,-945,-90,10⟩,⟨7443,629,50,6⟩))))))) else (if i < 384 then (if i < 371 then (if i < 364 then (if i < 361 then (if i < 359 then (⟨-23109,-717,-150,8⟩,⟨8583,667,40,10⟩) else (if i < 360 then (⟨-19854,-732,-105,3⟩,⟨8508,450,15,7⟩) else (⟨-20799,-627,-30,12⟩,⟨9033,513,60,2⟩))) else (if i < 362 then (⟨-22113,-1755,0,0⟩,⟨1989,507,0,0⟩) else (if i < 363 then (⟨-23517,-1755,0,0⟩,⟨3393,507,0,0⟩) else (⟨-24921,-1755,0,0⟩,⟨4797,507,0,0⟩)))) else (if i < 367 then (if i < 365 then (⟨-23517,-1755,0,0⟩,⟨585,507,0,0⟩) else (if i < 366 then (⟨-24921,-1755,0,0⟩,⟨1989,507,0,0⟩) else (⟨-26325,-1755,0,0⟩,⟨3393,507,0,0⟩))) else (if i < 369 then (if i < 368 then (⟨-27729,-1755,0,0⟩,⟨4797,507,0,0⟩) else (⟨-26325,-1755,0,0⟩,⟨585,507,0,0⟩)) else (if i < 370 then (⟨-27729,-1755,0,0⟩,⟨1989,507,0,0⟩) else (⟨-29133,-1755,0,0⟩,⟨3393,507,0,0⟩))))) else (if i < 377 then (if i < 374 then (if i < 372 then (⟨-30537,-1755,0,0⟩,⟨4797,507,0,0⟩) else (if i < 373 then (⟨-29133,-1755,0,0⟩,⟨585,507,0,0⟩) else (⟨-30537,-1755,0,0⟩,⟨1989,507,0,0⟩))) else (if i < 375 then (⟨-31941,-1755,0,0⟩,⟨3393,507,0,0⟩) else (if i < 376 then (⟨-33345,-1755,0,0⟩,⟨4797,507,0,0⟩) else (⟨-31941,-1755,0,0⟩,⟨585,507,0,0⟩)))) else (if i < 380 then (if i < 378 then (⟨-33345,-1755,0,0⟩,⟨1989,507,0,0⟩) else (if i < 379 then (⟨-34749,-1755,0,0⟩,⟨3393,507,0,0⟩) else (⟨-33345,-1755,0,0⟩,⟨-819,507,0,0⟩))) else (if i < 382 then (if i < 381 then (⟨-34749,-1755,0,0⟩,⟨585,507,0,0⟩) else (⟨-36153,-1755,0,0⟩,⟨1989,507,0,0⟩)) else (if i < 383 then (⟨-24921,-1755,0,0⟩,⟨-819,507,0,0⟩) else (⟨-27999,-1755,90,0⟩,⟨-2529,507,-54,0⟩)))))) else (if i < 397 then (if i < 390 then (if i < 387 then (if i < 385 then (⟨-32103,-1755,54,0⟩,⟨-1845,507,-126,0⟩) else (if i < 386 then (⟨-34749,-1755,0,0⟩,⟨-2223,507,0,0⟩) else (⟨-27315,-1755,18,0⟩,⟨-1161,507,-42,0⟩))) else (if i < 388 then (⟨-25605,-1755,72,0⟩,⟨-2187,507,-12,0⟩) else (if i < 389 then (⟨-29709,-1755,36,0⟩,⟨-1503,507,-84,0⟩) else (⟨-30393,-1755,108,0⟩,⟨-2871,507,-96,0⟩)))) else (if i < 393 then (if i < 391 then (⟨-33615,-1755,90,0⟩,⟨-1593,507,-54,0⟩) else (if i < 392 then (⟨-33237,-1755,-36,0⟩,⟨-2475,507,-72,0⟩) else (⟨4095,585,0,0⟩,⟨-819,39,0,0⟩))) else (if i < 395 then (if i < 394 then (⟨-2925,585,0,0⟩,⟨-5031,39,0,0⟩) else (⟨6903,585,0,0⟩,⟨-12051,39,0,0⟩)) else (if i < 396 then (⟨12519,585,0,0⟩,⟨-9243,39,0,0⟩) else (⟨-13455,351,0,0⟩,⟨-3861,-663,0,0⟩))))) else (if i < 403 then (if i < 400 then (if i < 398 then (⟨-12285,-819,0,0⟩,⟨1989,-585,0,0⟩) else (if i < 399 then (⟨-4095,-585,0,0⟩,⟨819,-39,0,0⟩) else (⟨-3627,351,0,0⟩,⟨-10881,-663,0,0⟩))) else (if i < 401 then (⟨-10647,351,0,0⟩,⟨-15093,-663,0,0⟩) else (if i < 402 then (⟨-8307,1287,0,0⟩,⟨-15561,-975,0,0⟩) else (⟨2925,-585,0,0⟩,⟨5031,-39,0,0⟩)))) else (if i < 406 then (if i < 404 then (⟨-6903,-585,0,0⟩,⟨12051,-39,0,0⟩) else (if i < 405 then (⟨-12519,-585,0,0⟩,⟨9243,-39,0,0⟩) else (⟨13455,-351,0,0⟩,⟨3861,663,0,0⟩))) else (if i < 408 then (if i < 407 then (⟨12285,819,0,0⟩,⟨-1989,585,0,0⟩) else (⟨3627,-351,0,0⟩,⟨10881,663,0,0⟩)) else (if i < 409 then (⟨20709,1755,0,0⟩,⟨-3393,-507,0,0⟩) else (⟨-20709,-1755,0,0⟩,⟨3393,507,0,0⟩))))))))))
def mark (i : ℕ) : Bool := Nat.testBit 70581656847782966125498491321886246281838774607410791227667819372180584758842669699953650395331555164634844509018373 i
def rootLLLLLLLLL : Tree :=
  Tree.leaf ⟨-5074,-5073,-5732,-5731⟩ 85
def rootLLLLLLLLR : Tree :=
  Tree.leaf ⟨-5074,-5073,-5732,-5731⟩ 85
def rootLLLLLLLRL : Tree :=
  Tree.leaf ⟨-4574,-4573,-6232,-6231⟩ 86
def rootLLLLLLLRR : Tree :=
  Tree.leaf ⟨-4074,-4073,-5732,-5731⟩ 82
def rootLLLLLLRLL : Tree :=
  Tree.leaf ⟨-3074,-3073,-6732,-6731⟩ 400
def rootLLLLLLRLR : Tree :=
  Tree.leaf ⟨-3074,-3073,-6732,-6731⟩ 400
def rootLLLLLLRRL : Tree :=
  Tree.leaf ⟨-3574,-3573,-6232,-6231⟩ 83
def rootLLLLLLRRR : Tree :=
  Tree.leaf ⟨-3074,-3073,-5732,-5731⟩ 78
def rootLLLLLL : Tree :=
  Tree.fork ⟨-5074,-3073,-6732,-5731⟩ (Tree.fork ⟨-5074,-4073,-6232,-5731⟩ (Tree.fork ⟨-5074,-5073,-5732,-5731⟩ (rootLLLLLLLLL) (rootLLLLLLLLR)) (Tree.fork ⟨-4574,-4073,-6232,-5731⟩ (rootLLLLLLLRL) (rootLLLLLLLRR))) (Tree.fork ⟨-3574,-3073,-6732,-5731⟩ (Tree.fork ⟨-3074,-3073,-6732,-6731⟩ (rootLLLLLLRLL) (rootLLLLLLRLR)) (Tree.fork ⟨-3574,-3073,-6232,-5731⟩ (rootLLLLLLRRL) (rootLLLLLLRRR)))
def rootLLLLLRLLL : Tree :=
  Tree.leaf ⟨-6074,-6073,-4732,-4731⟩ 87
def rootLLLLLRLLR : Tree :=
  Tree.leaf ⟨-6074,-6073,-4732,-4731⟩ 87
def rootLLLLLRLRL : Tree :=
  Tree.leaf ⟨-5574,-5573,-5232,-5231⟩ 84
def rootLLLLLRLRR : Tree :=
  Tree.leaf ⟨-5074,-5073,-4732,-4731⟩ 80
def rootLLLLLRRLL : Tree :=
  Tree.leaf ⟨-4574,-4573,-5232,-5231⟩ 81
def rootLLLLLRRLR : Tree :=
  Tree.leaf ⟨-4574,-4573,-5232,-5231⟩ 81
def rootLLLLLRRRL : Tree :=
  Tree.leaf ⟨-3574,-3573,-5232,-5231⟩ 77
def rootLLLLLRRRR : Tree :=
  Tree.leaf ⟨-4074,-4073,-4732,-4731⟩ 76
def rootLLLLLR : Tree :=
  Tree.fork ⟨-6074,-3573,-5232,-4731⟩ (Tree.fork ⟨-6074,-5073,-5232,-4731⟩ (Tree.fork ⟨-6074,-6073,-4732,-4731⟩ (rootLLLLLRLLL) (rootLLLLLRLLR)) (Tree.fork ⟨-5574,-5073,-5232,-4731⟩ (rootLLLLLRLRL) (rootLLLLLRLRR))) (Tree.fork ⟨-4574,-3573,-5232,-4731⟩ (Tree.fork ⟨-4574,-4573,-5232,-5231⟩ (rootLLLLLRRLL) (rootLLLLLRRLR)) (Tree.fork ⟨-4074,-3573,-5232,-4731⟩ (rootLLLLLRRRL) (rootLLLLLRRRR)))
def rootLLLLRLLLL : Tree :=
  Tree.leaf ⟨-326,-325,-7537,-7536⟩ 401
def rootLLLLRLLLR : Tree :=
  Tree.leaf ⟨-326,-325,-7537,-7536⟩ 401
def rootLLLLRLLRL : Tree :=
  Tree.leaf ⟨-388,-387,-6961,-6960⟩ 116
def rootLLLLRLLRR : Tree :=
  Tree.leaf ⟨-450,-449,-6384,-6383⟩ 111
def rootLLLLRLRLL : Tree :=
  Tree.leaf ⟨-2574,-2573,-6232,-6231⟩ 79
def rootLLLLRLRLR : Tree :=
  Tree.leaf ⟨-2574,-2573,-6232,-6231⟩ 79
def rootLLLLRLRRL : Tree :=
  Tree.leaf ⟨-1345,-1344,-6127,-6126⟩ 105
def rootLLLLRLRRR : Tree :=
  Tree.leaf ⟨-512,-511,-5808,-5807⟩ 104
def rootLLLLRL : Tree :=
  Tree.fork ⟨-2574,-325,-7537,-5807⟩ (Tree.fork ⟨-450,-325,-7537,-6383⟩ (Tree.fork ⟨-326,-325,-7537,-7536⟩ (rootLLLLRLLLL) (rootLLLLRLLLR)) (Tree.fork ⟨-450,-387,-6961,-6383⟩ (rootLLLLRLLRL) (rootLLLLRLLRR))) (Tree.fork ⟨-2574,-511,-6232,-5807⟩ (Tree.fork ⟨-2574,-2573,-6232,-6231⟩ (rootLLLLRLRLL) (rootLLLLRLRLR)) (Tree.fork ⟨-1345,-511,-6127,-5807⟩ (rootLLLLRLRRL) (rootLLLLRLRRR)))
def rootLLLLRRLLL : Tree :=
  Tree.leaf ⟨-2074,-2073,-5732,-5731⟩ 74
def rootLLLLRRLLR : Tree :=
  Tree.leaf ⟨-2074,-2073,-5732,-5731⟩ 74
def rootLLLLRRLRL : Tree :=
  Tree.leaf ⟨-2574,-2573,-5232,-5231⟩ 73
def rootLLLLRRLRR : Tree :=
  Tree.leaf ⟨-3074,-3073,-4732,-4731⟩ 72
def rootLLLLRRRLL : Tree :=
  Tree.leaf ⟨-1574,-1573,-5232,-5231⟩ 68
def rootLLLLRRRLR : Tree :=
  Tree.leaf ⟨-2074,-2073,-4732,-4731⟩ 67
def rootLLLLRRRRL : Tree :=
  Tree.leaf ⟨-574,-573,-5232,-5231⟩ 399
def rootLLLLRRRRR : Tree :=
  Tree.leaf ⟨-1074,-1073,-4732,-4731⟩ 63
def rootLLLLRR : Tree :=
  Tree.fork ⟨-3074,-573,-5732,-4731⟩ (Tree.fork ⟨-3074,-2073,-5732,-4731⟩ (Tree.fork ⟨-2074,-2073,-5732,-5731⟩ (rootLLLLRRLLL) (rootLLLLRRLLR)) (Tree.fork ⟨-3074,-2573,-5232,-4731⟩ (rootLLLLRRLRL) (rootLLLLRRLRR))) (Tree.fork ⟨-2074,-573,-5232,-4731⟩ (Tree.fork ⟨-2074,-1573,-5232,-4731⟩ (rootLLLLRRRLL) (rootLLLLRRRLR)) (Tree.fork ⟨-1074,-573,-5232,-4731⟩ (rootLLLLRRRRL) (rootLLLLRRRRR)))
def rootLLLRLLLLL : Tree :=
  Tree.leaf ⟨-7028,-7027,-4558,-4557⟩ 92
def rootLLLRLLLLR : Tree :=
  Tree.leaf ⟨-7028,-7027,-4558,-4557⟩ 92
def rootLLLRLLLRL : Tree :=
  Tree.leaf ⟨-7243,-7242,-3994,-3993⟩ 88
def rootLLLRLLLRR : Tree :=
  Tree.leaf ⟨-6506,-6505,-3604,-3603⟩ 93
def rootLLLRLLRLL : Tree :=
  Tree.leaf ⟨-6290,-6289,-4168,-4167⟩ 91
def rootLLLRLLRLR : Tree :=
  Tree.leaf ⟨-6290,-6289,-4168,-4167⟩ 91
def rootLLLRLLRRL : Tree :=
  Tree.leaf ⟨-4574,-4573,-4232,-4231⟩ 75
def rootLLLRLLRRR : Tree :=
  Tree.leaf ⟨-4074,-4073,-3732,-3731⟩ 70
def rootLLLRLL : Tree :=
  Tree.fork ⟨-7243,-4073,-4558,-3603⟩ (Tree.fork ⟨-7243,-6505,-4558,-3603⟩ (Tree.fork ⟨-7028,-7027,-4558,-4557⟩ (rootLLLRLLLLL) (rootLLLRLLLLR)) (Tree.fork ⟨-7243,-6505,-3994,-3603⟩ (rootLLLRLLLRL) (rootLLLRLLLRR))) (Tree.fork ⟨-6290,-4073,-4232,-3731⟩ (Tree.fork ⟨-6290,-6289,-4168,-4167⟩ (rootLLLRLLRLL) (rootLLLRLLRLR)) (Tree.fork ⟨-4574,-4073,-4232,-3731⟩ (rootLLLRLLRRL) (rootLLLRLLRRR)))
def rootLLLRLRLLL : Tree :=
  Tree.leaf ⟨-7459,-7458,-3430,-3429⟩ 94
def rootLLLRLRLLR : Tree :=
  Tree.leaf ⟨-7459,-7458,-3430,-3429⟩ 94
def rootLLLRLRLRL : Tree :=
  Tree.leaf ⟨-6722,-6721,-3041,-3040⟩ 89
def rootLLLRLRLRR : Tree :=
  Tree.leaf ⟨-6052,-6051,-2612,-2611⟩ 96
def rootLLLRLRRLL : Tree :=
  Tree.leaf ⟨-5743,-5742,-3161,-3160⟩ 95
def rootLLLRLRRLR : Tree :=
  Tree.leaf ⟨-4574,-4573,-3232,-3231⟩ 69
def rootLLLRLRRRL : Tree :=
  Tree.leaf ⟨-5074,-5073,-2732,-2731⟩ 90
def rootLLLRLRRRR : Tree :=
  Tree.leaf ⟨-4136,-4135,-2156,-2155⟩ 57
def rootLLLRLR : Tree :=
  Tree.fork ⟨-7459,-4135,-3430,-2155⟩ (Tree.fork ⟨-7459,-6051,-3430,-2611⟩ (Tree.fork ⟨-7459,-7458,-3430,-3429⟩ (rootLLLRLRLLL) (rootLLLRLRLLR)) (Tree.fork ⟨-6722,-6051,-3041,-2611⟩ (rootLLLRLRLRL) (rootLLLRLRLRR))) (Tree.fork ⟨-5743,-4135,-3232,-2155⟩ (Tree.fork ⟨-5743,-4573,-3232,-3160⟩ (rootLLLRLRRLL) (rootLLLRLRRLR)) (Tree.fork ⟨-5074,-4135,-2732,-2155⟩ (rootLLLRLRRRL) (rootLLLRLRRRR)))
def rootLLLRRLLLL : Tree :=
  Tree.leaf ⟨-3574,-3573,-4232,-4231⟩ 71
def rootLLLRRLLLR : Tree :=
  Tree.leaf ⟨-3574,-3573,-4232,-4231⟩ 71
def rootLLLRRLLRL : Tree :=
  Tree.leaf ⟨-3074,-3073,-3732,-3731⟩ 65
def rootLLLRRLLRR : Tree :=
  Tree.leaf ⟨-3574,-3573,-3232,-3231⟩ 64
def rootLLLRRLRLL : Tree :=
  Tree.leaf ⟨-2574,-2573,-4232,-4231⟩ 66
def rootLLLRRLRLR : Tree :=
  Tree.leaf ⟨-2574,-2573,-4232,-4231⟩ 66
def rootLLLRRLRRL : Tree :=
  Tree.leaf ⟨-1574,-1573,-4232,-4231⟩ 62
def rootLLLRRLRRR : Tree :=
  Tree.leaf ⟨-2074,-2073,-3732,-3731⟩ 61
def rootLLLRRL : Tree :=
  Tree.fork ⟨-3574,-1573,-4232,-3231⟩ (Tree.fork ⟨-3574,-3073,-4232,-3231⟩ (Tree.fork ⟨-3574,-3573,-4232,-4231⟩ (rootLLLRRLLLL) (rootLLLRRLLLR)) (Tree.fork ⟨-3574,-3073,-3732,-3231⟩ (rootLLLRRLLRL) (rootLLLRRLLRR))) (Tree.fork ⟨-2574,-1573,-4232,-3731⟩ (Tree.fork ⟨-2574,-2573,-4232,-4231⟩ (rootLLLRRLRLL) (rootLLLRRLRLR)) (Tree.fork ⟨-2074,-1573,-4232,-3731⟩ (rootLLLRRLRRL) (rootLLLRRLRRR)))
def rootLLLRRRLLL : Tree :=
  Tree.leaf ⟨-4074,-4073,-2732,-2731⟩ 396
def rootLLLRRRLLR : Tree :=
  Tree.leaf ⟨-4074,-4073,-2732,-2731⟩ 396
def rootLLLRRRLRL : Tree :=
  Tree.leaf ⟨-2574,-2573,-3232,-3231⟩ 60
def rootLLLRRRLRR : Tree :=
  Tree.leaf ⟨-3241,-3240,-2413,-2412⟩ 58
def rootLLLRRRRLL : Tree :=
  Tree.leaf ⟨-2345,-2344,-2670,-2669⟩ 59
def rootLLLRRRRLR : Tree :=
  Tree.leaf ⟨-2407,-2406,-2094,-2093⟩ 55
def rootLLLRRRRRL : Tree :=
  Tree.leaf ⟨-1512,-1511,-2351,-2350⟩ 56
def rootLLLRRRRRR : Tree :=
  Tree.leaf ⟨-679,-678,-2032,-2031⟩ 51
def rootLLLRRR : Tree :=
  Tree.fork ⟨-4074,-678,-3232,-2031⟩ (Tree.fork ⟨-4074,-2573,-3232,-2412⟩ (Tree.fork ⟨-4074,-4073,-2732,-2731⟩ (rootLLLRRRLLL) (rootLLLRRRLLR)) (Tree.fork ⟨-3241,-2573,-3232,-2412⟩ (rootLLLRRRLRL) (rootLLLRRRLRR))) (Tree.fork ⟨-2407,-678,-2670,-2031⟩ (Tree.fork ⟨-2407,-2344,-2670,-2093⟩ (rootLLLRRRRLL) (rootLLLRRRRLR)) (Tree.fork ⟨-1512,-678,-2351,-2031⟩ (rootLLLRRRRRL) (rootLLLRRRRRR)))
def rootLLL : Tree :=
  Tree.fork ⟨-7459,-325,-7537,-2031⟩ (Tree.fork ⟨-6074,-325,-7537,-4731⟩ (Tree.fork ⟨-6074,-3073,-6732,-4731⟩ (rootLLLLLL) (rootLLLLLR)) (Tree.fork ⟨-3074,-325,-7537,-4731⟩ (rootLLLLRL) (rootLLLLRR))) (Tree.fork ⟨-7459,-678,-4558,-2031⟩ (Tree.fork ⟨-7459,-4073,-4558,-2155⟩ (rootLLLRLL) (rootLLLRLR)) (Tree.fork ⟨-4074,-678,-4232,-2031⟩ (rootLLLRRL) (rootLLLRRR)))
def rootLLRLLLLLL : Tree :=
  Tree.leaf ⟨-15657,-15656,-304,-303⟩ 391
def rootLLRLLLLLR : Tree :=
  Tree.leaf ⟨-15657,-15656,-304,-303⟩ 391
def rootLLRLLLLRL : Tree :=
  Tree.leaf ⟨-14679,-14678,-424,-423⟩ 384
def rootLLRLLLLRR : Tree :=
  Tree.leaf ⟨-14988,-14987,125,126⟩ 390
def rootLLRLLLRLL : Tree :=
  Tree.leaf ⟨-13725,-13724,-598,-597⟩ 389
def rootLLRLLLRLR : Tree :=
  Tree.leaf ⟨-13725,-13724,-598,-597⟩ 389
def rootLLRLLLRRL : Tree :=
  Tree.leaf ⟨-13941,-13940,-35,-34⟩ 388
def rootLLRLLLRRR : Tree :=
  Tree.leaf ⟨-12988,-12987,-208,-207⟩ 383
def rootLLRLLL : Tree :=
  Tree.fork ⟨-15657,-12987,-598,126⟩ (Tree.fork ⟨-15657,-14678,-424,126⟩ (Tree.fork ⟨-15657,-15656,-304,-303⟩ (rootLLRLLLLLL) (rootLLRLLLLLR)) (Tree.fork ⟨-14988,-14678,-424,126⟩ (rootLLRLLLLRL) (rootLLRLLLLRR))) (Tree.fork ⟨-13941,-12987,-598,-34⟩ (Tree.fork ⟨-13725,-13724,-598,-597⟩ (rootLLRLLLRLL) (rootLLRLLLRLR)) (Tree.fork ⟨-13941,-12987,-208,-34⟩ (rootLLRLLLRRL) (rootLLRLLLRRR)))
def rootLLRLLRLLL : Tree :=
  Tree.leaf ⟨-15966,-15965,245,246⟩ 385
def rootLLRLLRLLR : Tree :=
  Tree.leaf ⟨-15966,-15965,245,246⟩ 385
def rootLLRLLRLRL : Tree :=
  Tree.leaf ⟨-15466,-15465,745,746⟩ 379
def rootLLRLLRLRR : Tree :=
  Tree.leaf ⟨-15966,-15965,1245,1246⟩ 380
def rootLLRLLRRLL : Tree :=
  Tree.leaf ⟨-14966,-14965,1245,1246⟩ 376
def rootLLRLLRRLR : Tree :=
  Tree.leaf ⟨-14966,-14965,1245,1246⟩ 376
def rootLLRLLRRRL : Tree :=
  Tree.leaf ⟨-13204,-13203,355,356⟩ 386
def rootLLRLLRRRR : Tree :=
  Tree.leaf ⟨-13966,-13965,1245,1246⟩ 372
def rootLLRLLR : Tree :=
  Tree.fork ⟨-15966,-13203,245,1246⟩ (Tree.fork ⟨-15966,-15465,245,1246⟩ (Tree.fork ⟨-15966,-15965,245,246⟩ (rootLLRLLRLLL) (rootLLRLLRLLR)) (Tree.fork ⟨-15966,-15465,745,1246⟩ (rootLLRLLRLRL) (rootLLRLLRLRR))) (Tree.fork ⟨-14966,-13203,355,1246⟩ (Tree.fork ⟨-14966,-14965,1245,1246⟩ (rootLLRLLRRLL) (rootLLRLLRRLR)) (Tree.fork ⟨-13966,-13203,355,1246⟩ (rootLLRLLRRRL) (rootLLRLLRRRR)))
def rootLLRLRLLLL : Tree :=
  Tree.leaf ⟨-12250,-12249,181,182⟩ 387
def rootLLRLRLLLR : Tree :=
  Tree.leaf ⟨-12250,-12249,181,182⟩ 387
def rootLLRLRLLRL : Tree :=
  Tree.leaf ⟨-12466,-12465,745,746⟩ 382
def rootLLRLRLLRR : Tree :=
  Tree.leaf ⟨-12966,-12965,1245,1246⟩ 368
def rootLLRLRLRLL : Tree :=
  Tree.leaf ⟨-11966,-11965,1245,1246⟩ 364
def rootLLRLRLRLR : Tree :=
  Tree.leaf ⟨-11966,-11965,1245,1246⟩ 364
def rootLLRLRLRRL : Tree :=
  Tree.leaf ⟨-6051,-6050,-489,-488⟩ 397
def rootLLRLRLRRR : Tree :=
  Tree.leaf ⟨-9299,-9298,1607,1608⟩ 344
def rootLLRLRL : Tree :=
  Tree.fork ⟨-12966,-6050,-489,1608⟩ (Tree.fork ⟨-12966,-12249,181,1246⟩ (Tree.fork ⟨-12250,-12249,181,182⟩ (rootLLRLRLLLL) (rootLLRLRLLLR)) (Tree.fork ⟨-12966,-12465,745,1246⟩ (rootLLRLRLLRL) (rootLLRLRLLRR))) (Tree.fork ⟨-11966,-6050,-489,1608⟩ (Tree.fork ⟨-11966,-11965,1245,1246⟩ (rootLLRLRLRLL) (rootLLRLRLRLR)) (Tree.fork ⟨-9299,-6050,-489,1608⟩ (rootLLRLRLRRL) (rootLLRLRLRRR)))
def rootLLRLRRLLL : Tree :=
  Tree.leaf ⟨-5094,-5093,-1322,-1321⟩ 52
def rootLLRLRRLLR : Tree :=
  Tree.leaf ⟨-5094,-5093,-1322,-1321⟩ 52
def rootLLRLRRLRL : Tree :=
  Tree.leaf ⟨-5156,-5155,-746,-745⟩ 46
def rootLLRLRRLRR : Tree :=
  Tree.leaf ⟨-4322,-4321,-427,-426⟩ 41
def rootLLRLRRRLL : Tree :=
  Tree.leaf ⟨-5218,-5217,-170,-169⟩ 40
def rootLLRLRRRLR : Tree :=
  Tree.leaf ⟨-4384,-4383,149,150⟩ 34
def rootLLRLRRRRL : Tree :=
  Tree.leaf ⟨-4656,-4655,1211,1212⟩ 160
def rootLLRLRRRRR : Tree :=
  Tree.leaf ⟨-5156,-5155,1711,1712⟩ 156
def rootLLRLRR : Tree :=
  Tree.fork ⟨-5218,-4321,-1322,1712⟩ (Tree.fork ⟨-5156,-4321,-1322,-426⟩ (Tree.fork ⟨-5094,-5093,-1322,-1321⟩ (rootLLRLRRLLL) (rootLLRLRRLLR)) (Tree.fork ⟨-5156,-4321,-746,-426⟩ (rootLLRLRRLRL) (rootLLRLRRLRR))) (Tree.fork ⟨-5218,-4383,-170,1712⟩ (Tree.fork ⟨-5218,-4383,-170,150⟩ (rootLLRLRRRLL) (rootLLRLRRRLR)) (Tree.fork ⟨-5156,-4655,1211,1712⟩ (rootLLRLRRRRL) (rootLLRLRRRRR)))
def rootLLRRLLLLL : Tree :=
  Tree.leaf ⟨-3303,-3302,-1836,-1835⟩ 54
def rootLLRRLLLLR : Tree :=
  Tree.leaf ⟨-3303,-3302,-1836,-1835⟩ 54
def rootLLRRLLLRL : Tree :=
  Tree.leaf ⟨-4198,-4197,-1579,-1578⟩ 53
def rootLLRRLLLRR : Tree :=
  Tree.leaf ⟨-3365,-3364,-1260,-1259⟩ 48
def rootLLRRLLRLL : Tree :=
  Tree.leaf ⟨-4260,-4259,-1003,-1002⟩ 47
def rootLLRRLLRLR : Tree :=
  Tree.leaf ⟨-4260,-4259,-1003,-1002⟩ 47
def rootLLRRLLRRL : Tree :=
  Tree.leaf ⟨-3427,-3426,-684,-683⟩ 42
def rootLLRRLLRRR : Tree :=
  Tree.leaf ⟨-2594,-2593,-365,-364⟩ 36
def rootLLRRLL : Tree :=
  Tree.fork ⟨-4260,-2593,-1836,-364⟩ (Tree.fork ⟨-4198,-3302,-1836,-1259⟩ (Tree.fork ⟨-3303,-3302,-1836,-1835⟩ (rootLLRRLLLLL) (rootLLRRLLLLR)) (Tree.fork ⟨-4198,-3364,-1579,-1259⟩ (rootLLRRLLLRL) (rootLLRRLLLRR))) (Tree.fork ⟨-4260,-2593,-1003,-364⟩ (Tree.fork ⟨-4260,-4259,-1003,-1002⟩ (rootLLRRLLRLL) (rootLLRRLLRLR)) (Tree.fork ⟨-3427,-2593,-684,-364⟩ (rootLLRRLLRRL) (rootLLRRLLRRR)))
def rootLLRRLRLLL : Tree :=
  Tree.leaf ⟨-2469,-2468,-1517,-1516⟩ 49
def rootLLRRLRLLR : Tree :=
  Tree.leaf ⟨-2469,-2468,-1517,-1516⟩ 49
def rootLLRRLRLRL : Tree :=
  Tree.leaf ⟨-1574,-1573,-1774,-1773⟩ 50
def rootLLRRLRLRR : Tree :=
  Tree.leaf ⟨-741,-740,-1455,-1454⟩ 45
def rootLLRRLRRLL : Tree :=
  Tree.leaf ⟨-2532,-2531,-941,-940⟩ 43
def rootLLRRLRRLR : Tree :=
  Tree.leaf ⟨-1698,-1697,-622,-621⟩ 37
def rootLLRRLRRRL : Tree :=
  Tree.leaf ⟨-1636,-1635,-1198,-1197⟩ 44
def rootLLRRLRRRR : Tree :=
  Tree.leaf ⟨-803,-802,-879,-878⟩ 38
def rootLLRRLR : Tree :=
  Tree.fork ⟨-2532,-740,-1774,-621⟩ (Tree.fork ⟨-2469,-740,-1774,-1454⟩ (Tree.fork ⟨-2469,-2468,-1517,-1516⟩ (rootLLRRLRLLL) (rootLLRRLRLLR)) (Tree.fork ⟨-1574,-740,-1774,-1454⟩ (rootLLRRLRLRL) (rootLLRRLRLRR))) (Tree.fork ⟨-2532,-802,-1198,-621⟩ (Tree.fork ⟨-2532,-1697,-941,-621⟩ (rootLLRRLRRLL) (rootLLRRLRRLR)) (Tree.fork ⟨-1636,-802,-1198,-878⟩ (rootLLRRLRRRL) (rootLLRRLRRRR)))
def rootLLRRRLLLL : Tree :=
  Tree.leaf ⟨-4156,-4155,711,712⟩ 163
def rootLLRRRLLLR : Tree :=
  Tree.leaf ⟨-4156,-4155,711,712⟩ 163
def rootLLRRRLLRL : Tree :=
  Tree.leaf ⟨-3489,-3488,-108,-107⟩ 35
def rootLLRRRLLRR : Tree :=
  Tree.leaf ⟨-2656,-2655,211,212⟩ 398
def rootLLRRRLRLL : Tree :=
  Tree.leaf ⟨-3156,-3155,711,712⟩ 162
def rootLLRRRLRLR : Tree :=
  Tree.leaf ⟨-3156,-3155,711,712⟩ 162
def rootLLRRRLRRL : Tree :=
  Tree.leaf ⟨-3656,-3655,1211,1212⟩ 159
def rootLLRRRLRRR : Tree :=
  Tree.leaf ⟨-4156,-4155,1711,1712⟩ 155
def rootLLRRRL : Tree :=
  Tree.fork ⟨-4156,-2655,-108,1712⟩ (Tree.fork ⟨-4156,-2655,-108,712⟩ (Tree.fork ⟨-4156,-4155,711,712⟩ (rootLLRRRLLLL) (rootLLRRRLLLR)) (Tree.fork ⟨-3489,-2655,-108,212⟩ (rootLLRRRLLRL) (rootLLRRRLLRR))) (Tree.fork ⟨-4156,-3155,711,1712⟩ (Tree.fork ⟨-3156,-3155,711,712⟩ (rootLLRRRLRLL) (rootLLRRRLRLR)) (Tree.fork ⟨-4156,-3655,1211,1712⟩ (rootLLRRRLRRL) (rootLLRRRLRRR)))
def rootLLRRRRLLL : Tree :=
  Tree.leaf ⟨-865,-864,-303,-302⟩ 31
def rootLLRRRRLLR : Tree :=
  Tree.leaf ⟨-865,-864,-303,-302⟩ 31
def rootLLRRRRLRL : Tree :=
  Tree.leaf ⟨-1760,-1759,-46,-45⟩ 30
def rootLLRRRRLRR : Tree :=
  Tree.leaf ⟨-2156,-2155,711,712⟩ 161
def rootLLRRRRRLL : Tree :=
  Tree.leaf ⟨-2656,-2655,1211,1212⟩ 158
def rootLLRRRRRLR : Tree :=
  Tree.leaf ⟨-1656,-1655,1211,1212⟩ 157
def rootLLRRRRRRL : Tree :=
  Tree.leaf ⟨-927,-926,816,817⟩ 167
def rootLLRRRRRRR : Tree :=
  Tree.leaf ⟨-94,-93,1135,1136⟩ 173
def rootLLRRRR : Tree :=
  Tree.fork ⟨-2656,-93,-303,1212⟩ (Tree.fork ⟨-2156,-864,-303,712⟩ (Tree.fork ⟨-865,-864,-303,-302⟩ (rootLLRRRRLLL) (rootLLRRRRLLR)) (Tree.fork ⟨-2156,-1759,-46,712⟩ (rootLLRRRRLRL) (rootLLRRRRLRR))) (Tree.fork ⟨-2656,-93,816,1212⟩ (Tree.fork ⟨-2656,-1655,1211,1212⟩ (rootLLRRRRRLL) (rootLLRRRRRLR)) (Tree.fork ⟨-927,-93,816,1136⟩ (rootLLRRRRRRL) (rootLLRRRRRRR)))
def rootLLR : Tree :=
  Tree.fork ⟨-15966,-93,-1836,1712⟩ (Tree.fork ⟨-15966,-4321,-1322,1712⟩ (Tree.fork ⟨-15966,-12987,-598,1246⟩ (rootLLRLLL) (rootLLRLLR)) (Tree.fork ⟨-12966,-4321,-1322,1712⟩ (rootLLRLRL) (rootLLRLRR))) (Tree.fork ⟨-4260,-93,-1836,1712⟩ (Tree.fork ⟨-4260,-740,-1836,-364⟩ (rootLLRRLL) (rootLLRRLR)) (Tree.fork ⟨-4156,-93,-303,1712⟩ (rootLLRRRL) (rootLLRRRR)))
def rootLRLLLLLLL : Tree :=
  Tree.leaf ⟨-16466,-16465,1745,1746⟩ 381
def rootLRLLLLLLR : Tree :=
  Tree.leaf ⟨-16466,-16465,1745,1746⟩ 381
def rootLRLLLLLRL : Tree :=
  Tree.leaf ⟨-15466,-15465,1745,1746⟩ 377
def rootLRLLLLLRR : Tree :=
  Tree.leaf ⟨-15966,-15965,2245,2246⟩ 378
def rootLRLLLLRLL : Tree :=
  Tree.leaf ⟨-14466,-14465,1745,1746⟩ 373
def rootLRLLLLRLR : Tree :=
  Tree.leaf ⟨-14466,-14465,1745,1746⟩ 373
def rootLRLLLLRRL : Tree :=
  Tree.leaf ⟨-14966,-14965,2245,2246⟩ 374
def rootLRLLLLRRR : Tree :=
  Tree.leaf ⟨-15466,-15465,2745,2746⟩ 375
def rootLRLLLL : Tree :=
  Tree.fork ⟨-16466,-14465,1745,2746⟩ (Tree.fork ⟨-16466,-15465,1745,2246⟩ (Tree.fork ⟨-16466,-16465,1745,1746⟩ (rootLRLLLLLLL) (rootLRLLLLLLR)) (Tree.fork ⟨-15966,-15465,1745,2246⟩ (rootLRLLLLLRL) (rootLRLLLLLRR))) (Tree.fork ⟨-15466,-14465,1745,2746⟩ (Tree.fork ⟨-14466,-14465,1745,1746⟩ (rootLRLLLLRLL) (rootLRLLLLRLR)) (Tree.fork ⟨-15466,-14965,2245,2746⟩ (rootLRLLLLRRL) (rootLRLLLLRRR)))
def rootLRLLLRLLL : Tree :=
  Tree.leaf ⟨-13466,-13465,1745,1746⟩ 369
def rootLRLLLRLLR : Tree :=
  Tree.leaf ⟨-13466,-13465,1745,1746⟩ 369
def rootLRLLLRLRL : Tree :=
  Tree.leaf ⟨-13966,-13965,2245,2246⟩ 370
def rootLRLLLRLRR : Tree :=
  Tree.leaf ⟨-14466,-14465,2745,2746⟩ 371
def rootLRLLLRRLL : Tree :=
  Tree.leaf ⟨-12466,-12465,1745,1746⟩ 365
def rootLRLLLRRLR : Tree :=
  Tree.leaf ⟨-12466,-12465,1745,1746⟩ 365
def rootLRLLLRRRL : Tree :=
  Tree.leaf ⟨-12966,-12965,2245,2246⟩ 366
def rootLRLLLRRRR : Tree :=
  Tree.leaf ⟨-13466,-13465,2745,2746⟩ 367
def rootLRLLLR : Tree :=
  Tree.fork ⟨-14466,-12465,1745,2746⟩ (Tree.fork ⟨-14466,-13465,1745,2746⟩ (Tree.fork ⟨-13466,-13465,1745,1746⟩ (rootLRLLLRLLL) (rootLRLLLRLLR)) (Tree.fork ⟨-14466,-13965,2245,2746⟩ (rootLRLLLRLRL) (rootLRLLLRLRR))) (Tree.fork ⟨-13466,-12465,1745,2746⟩ (Tree.fork ⟨-12466,-12465,1745,1746⟩ (rootLRLLLRRLL) (rootLRLLLRRLR)) (Tree.fork ⟨-13466,-12965,2245,2746⟩ (rootLRLLLRRRL) (rootLRLLLRRRR)))
def rootLRLLRLLLL : Tree :=
  Tree.leaf ⟨-11966,-11965,2245,2246⟩ 362
def rootLRLLRLLLR : Tree :=
  Tree.leaf ⟨-11966,-11965,2245,2246⟩ 362
def rootLRLLRLLRL : Tree :=
  Tree.leaf ⟨-11466,-11465,1745,1746⟩ 361
def rootLRLLRLLRR : Tree :=
  Tree.leaf ⟨-10966,-10965,2245,2246⟩ 409
def rootLRLLRLRLL : Tree :=
  Tree.leaf ⟨-12466,-12465,2745,2746⟩ 363
def rootLRLLRLRLR : Tree :=
  Tree.leaf ⟨-12466,-12465,2745,2746⟩ 363
def rootLRLLRLRRL : Tree :=
  Tree.leaf ⟨-11737,-11736,3140,3141⟩ 350
def rootLRLLRLRRR : Tree :=
  Tree.leaf ⟨-10904,-10903,2821,2822⟩ 349
def rootLRLLRL : Tree :=
  Tree.fork ⟨-12466,-10903,1745,3141⟩ (Tree.fork ⟨-11966,-10965,1745,2246⟩ (Tree.fork ⟨-11966,-11965,2245,2246⟩ (rootLRLLRLLLL) (rootLRLLRLLLR)) (Tree.fork ⟨-11466,-10965,1745,2246⟩ (rootLRLLRLLRL) (rootLRLLRLLRR))) (Tree.fork ⟨-12466,-10903,2745,3141⟩ (Tree.fork ⟨-12466,-12465,2745,2746⟩ (rootLRLLRLRLL) (rootLRLLRLRLR)) (Tree.fork ⟨-11737,-10903,2821,3141⟩ (rootLRLLRLRRL) (rootLRLLRLRRR)))
def rootLRLLRRLLL : Tree :=
  Tree.leaf ⟨-10842,-10841,3398,3399⟩ 348
def rootLRLLRRLLR : Tree :=
  Tree.leaf ⟨-10842,-10841,3398,3399⟩ 348
def rootLRLLRRLRL : Tree :=
  Tree.leaf ⟨-11675,-11674,3717,3718⟩ 351
def rootLRLLRRLRR : Tree :=
  Tree.leaf ⟨-10922,-10921,4096,4097⟩ 355
def rootLRLLRRRLL : Tree :=
  Tree.leaf ⟨-11868,-11867,4283,4284⟩ 356
def rootLRLLRRRLR : Tree :=
  Tree.leaf ⟨-11114,-11113,4663,4664⟩ 352
def rootLRLLRRRRL : Tree :=
  Tree.leaf ⟨-10168,-10167,4476,4477⟩ 357
def rootLRLLRRRRR : Tree :=
  Tree.leaf ⟨-10361,-10360,5042,5043⟩ 358
def rootLRLLRR : Tree :=
  Tree.fork ⟨-11868,-10167,3398,5043⟩ (Tree.fork ⟨-11675,-10841,3398,4097⟩ (Tree.fork ⟨-10842,-10841,3398,3399⟩ (rootLRLLRRLLL) (rootLRLLRRLLR)) (Tree.fork ⟨-11675,-10921,3717,4097⟩ (rootLRLLRRLRL) (rootLRLLRRLRR))) (Tree.fork ⟨-11868,-10167,4283,5043⟩ (Tree.fork ⟨-11868,-11113,4283,4664⟩ (rootLRLLRRRLL) (rootLRLLRRRLR)) (Tree.fork ⟨-10361,-10167,4476,5043⟩ (rootLRLLRRRRL) (rootLRLLRRRRR)))
def rootLRLRLLLLL : Tree :=
  Tree.leaf ⟨-10133,-10132,1926,1927⟩ 347
def rootLRLRLLLLR : Tree :=
  Tree.leaf ⟨-10133,-10132,1926,1927⟩ 347
def rootLRLRLLLRL : Tree :=
  Tree.leaf ⟨-9237,-9236,2183,2184⟩ 343
def rootLRLRLLLRR : Tree :=
  Tree.leaf ⟨-8404,-8403,1864,1865⟩ 340
def rootLRLRLLRLL : Tree :=
  Tree.leaf ⟨-10070,-10069,2502,2503⟩ 346
def rootLRLRLLRLR : Tree :=
  Tree.leaf ⟨-10070,-10069,2502,2503⟩ 346
def rootLRLRLLRRL : Tree :=
  Tree.leaf ⟨-10008,-10007,3078,3079⟩ 345
def rootLRLRLLRRR : Tree :=
  Tree.leaf ⟨-9175,-9174,2759,2760⟩ 342
def rootLRLRLL : Tree :=
  Tree.fork ⟨-10133,-8403,1864,3079⟩ (Tree.fork ⟨-10133,-8403,1864,2184⟩ (Tree.fork ⟨-10133,-10132,1926,1927⟩ (rootLRLRLLLLL) (rootLRLRLLLLR)) (Tree.fork ⟨-9237,-8403,1864,2184⟩ (rootLRLRLLLRL) (rootLRLRLLLRR))) (Tree.fork ⟨-10070,-9174,2502,3079⟩ (Tree.fork ⟨-10070,-10069,2502,2503⟩ (rootLRLRLLRLL) (rootLRLRLLRLR)) (Tree.fork ⟨-10008,-9174,2759,3079⟩ (rootLRLRLLRRL) (rootLRLRLLRRR)))
def rootLRLRLRLLL : Tree :=
  Tree.leaf ⟨-7508,-7507,2121,2122⟩ 336
def rootLRLRLRLLR : Tree :=
  Tree.leaf ⟨-7508,-7507,2121,2122⟩ 336
def rootLRLRLRLRL : Tree :=
  Tree.leaf ⟨-8342,-8341,2440,2441⟩ 339
def rootLRLRLRLRR : Tree :=
  Tree.leaf ⟨-8280,-8279,3016,3017⟩ 338
def rootLRLRLRRLL : Tree :=
  Tree.leaf ⟨-7446,-7445,2697,2698⟩ 335
def rootLRLRLRRLR : Tree :=
  Tree.leaf ⟨-6613,-6612,2378,2379⟩ 332
def rootLRLRLRRRL : Tree :=
  Tree.leaf ⟨-5656,-5655,2211,2212⟩ 151
def rootLRLRLRRRR : Tree :=
  Tree.leaf ⟨-6551,-6550,2954,2955⟩ 331
def rootLRLRLR : Tree :=
  Tree.fork ⟨-8342,-5655,2121,3017⟩ (Tree.fork ⟨-8342,-7507,2121,3017⟩ (Tree.fork ⟨-7508,-7507,2121,2122⟩ (rootLRLRLRLLL) (rootLRLRLRLLR)) (Tree.fork ⟨-8342,-8279,2440,3017⟩ (rootLRLRLRLRL) (rootLRLRLRLRR))) (Tree.fork ⟨-7446,-5655,2211,2955⟩ (Tree.fork ⟨-7446,-6612,2378,2698⟩ (rootLRLRLRRLL) (rootLRLRLRRLR)) (Tree.fork ⟨-6551,-5655,2211,2955⟩ (rootLRLRLRRRL) (rootLRLRLRRRR)))
def rootLRLRRLLLL : Tree :=
  Tree.leaf ⟨-9113,-9112,3335,3336⟩ 341
def rootLRLRRLLLR : Tree :=
  Tree.leaf ⟨-9113,-9112,3335,3336⟩ 341
def rootLRLRRLLRL : Tree :=
  Tree.leaf ⟨-8218,-8217,3593,3594⟩ 337
def rootLRLRRLLRR : Tree :=
  Tree.leaf ⟨-7384,-7383,3273,3274⟩ 334
def rootLRLRRLRLL : Tree :=
  Tree.leaf ⟨-7322,-7321,3850,3851⟩ 333
def rootLRLRRLRLR : Tree :=
  Tree.leaf ⟨-7322,-7321,3850,3851⟩ 333
def rootLRLRRLRRL : Tree :=
  Tree.leaf ⟨-6489,-6488,3531,3532⟩ 330
def rootLRLRRLRRR : Tree :=
  Tree.leaf ⟨-5656,-5655,3211,3212⟩ 404
def rootLRLRRL : Tree :=
  Tree.fork ⟨-9113,-5655,3211,3851⟩ (Tree.fork ⟨-9113,-7383,3273,3594⟩ (Tree.fork ⟨-9113,-9112,3335,3336⟩ (rootLRLRRLLLL) (rootLRLRRLLLR)) (Tree.fork ⟨-8218,-7383,3273,3594⟩ (rootLRLRRLLRL) (rootLRLRRLLRR))) (Tree.fork ⟨-7322,-5655,3211,3851⟩ (Tree.fork ⟨-7322,-7321,3850,3851⟩ (rootLRLRRLRLL) (rootLRLRRLRLR)) (Tree.fork ⟨-6489,-5655,3211,3532⟩ (rootLRLRRLRRL) (rootLRLRRLRRR)))
def rootLRLRRRLLL : Tree :=
  Tree.leaf ⟨-9415,-9414,4855,4856⟩ 353
def rootLRLRRRLLR : Tree :=
  Tree.leaf ⟨-9415,-9414,4855,4856⟩ 353
def rootLRLRRRLRL : Tree :=
  Tree.leaf ⟨-9129,-9128,4302,4303⟩ 359
def rootLRLRRRLRR : Tree :=
  Tree.leaf ⟨-8442,-8441,4722,4723⟩ 360
def rootLRLRRRRLL : Tree :=
  Tree.leaf ⟨-8156,-8155,4169,4170⟩ 354
def rootLRLRRRRLR : Tree :=
  Tree.leaf ⟨-5788,-5787,5168,5169⟩ 260
def rootLRLRRRRRL : Tree :=
  Tree.leaf ⟨-6148,-6147,5707,5708⟩ 265
def rootLRLRRRRRR : Tree :=
  Tree.leaf ⟨-5520,-5519,6156,6157⟩ 259
def rootLRLRRR : Tree :=
  Tree.fork ⟨-9415,-5519,4169,6157⟩ (Tree.fork ⟨-9415,-8441,4302,4856⟩ (Tree.fork ⟨-9415,-9414,4855,4856⟩ (rootLRLRRRLLL) (rootLRLRRRLLR)) (Tree.fork ⟨-9129,-8441,4302,4723⟩ (rootLRLRRRLRL) (rootLRLRRRLRR))) (Tree.fork ⟨-8156,-5519,4169,6157⟩ (Tree.fork ⟨-8156,-5787,4169,5169⟩ (rootLRLRRRRLL) (rootLRLRRRRLR)) (Tree.fork ⟨-6148,-5519,5707,6157⟩ (rootLRLRRRRRL) (rootLRLRRRRRR)))
def rootLRL : Tree :=
  Tree.fork ⟨-16466,-5519,1745,6157⟩ (Tree.fork ⟨-16466,-10167,1745,5043⟩ (Tree.fork ⟨-16466,-12465,1745,2746⟩ (rootLRLLLL) (rootLRLLLR)) (Tree.fork ⟨-12466,-10167,1745,5043⟩ (rootLRLLRL) (rootLRLLRR))) (Tree.fork ⟨-10133,-5519,1864,6157⟩ (Tree.fork ⟨-10133,-5655,1864,3079⟩ (rootLRLRLL) (rootLRLRLR)) (Tree.fork ⟨-9415,-5519,3211,6157⟩ (rootLRLRRL) (rootLRLRRR)))
def rootLRRLLLLLL : Tree :=
  Tree.leaf ⟨-5156,-5155,2711,2712⟩ 145
def rootLRRLLLLLR : Tree :=
  Tree.leaf ⟨-5156,-5155,2711,2712⟩ 145
def rootLRRLLLLRL : Tree :=
  Tree.leaf ⟨-4656,-4655,2211,2212⟩ 150
def rootLRRLLLLRR : Tree :=
  Tree.leaf ⟨-4156,-4155,2711,2712⟩ 144
def rootLRRLLLRLL : Tree :=
  Tree.leaf ⟨-3156,-3155,1711,1712⟩ 154
def rootLRRLLLRLR : Tree :=
  Tree.leaf ⟨-3156,-3155,1711,1712⟩ 154
def rootLRRLLLRRL : Tree :=
  Tree.leaf ⟨-3656,-3655,2211,2212⟩ 149
def rootLRRLLLRRR : Tree :=
  Tree.leaf ⟨-3156,-3155,2711,2712⟩ 143
def rootLRRLLL : Tree :=
  Tree.fork ⟨-5156,-3155,1711,2712⟩ (Tree.fork ⟨-5156,-4155,2211,2712⟩ (Tree.fork ⟨-5156,-5155,2711,2712⟩ (rootLRRLLLLLL) (rootLRRLLLLLR)) (Tree.fork ⟨-4656,-4155,2211,2712⟩ (rootLRRLLLLRL) (rootLRRLLLLRR))) (Tree.fork ⟨-3656,-3155,1711,2712⟩ (Tree.fork ⟨-3156,-3155,1711,1712⟩ (rootLRRLLLRLL) (rootLRRLLLRLR)) (Tree.fork ⟨-3656,-3155,2211,2712⟩ (rootLRRLLLRRL) (rootLRRLLLRRR)))
def rootLRRLLRLLL : Tree :=
  Tree.leaf ⟨-4656,-4655,3211,3212⟩ 140
def rootLRRLLRLLR : Tree :=
  Tree.leaf ⟨-4656,-4655,3211,3212⟩ 140
def rootLRRLLRLRL : Tree :=
  Tree.leaf ⟨-3656,-3655,3211,3212⟩ 139
def rootLRRLLRLRR : Tree :=
  Tree.leaf ⟨-4156,-4155,3711,3712⟩ 136
def rootLRRLLRRLL : Tree :=
  Tree.leaf ⟨-4551,-4550,4468,4469⟩ 261
def rootLRRLLRRLR : Tree :=
  Tree.leaf ⟨-3656,-3655,4211,4212⟩ 403
def rootLRRLLRRRL : Tree :=
  Tree.leaf ⟨-3156,-3155,3711,3712⟩ 135
def rootLRRLLRRRR : Tree :=
  Tree.leaf ⟨-2822,-2821,4531,4532⟩ 234
def rootLRRLLR : Tree :=
  Tree.fork ⟨-4656,-2821,3211,4532⟩ (Tree.fork ⟨-4656,-3655,3211,3712⟩ (Tree.fork ⟨-4656,-4655,3211,3212⟩ (rootLRRLLRLLL) (rootLRRLLRLLR)) (Tree.fork ⟨-4156,-3655,3211,3712⟩ (rootLRRLLRLRL) (rootLRRLLRLRR))) (Tree.fork ⟨-4551,-2821,3711,4532⟩ (Tree.fork ⟨-4551,-3655,4211,4469⟩ (rootLRRLLRRLL) (rootLRRLLRRLR)) (Tree.fork ⟨-3156,-2821,3711,4532⟩ (rootLRRLLRRRL) (rootLRRLLRRRR)))
def rootLRRLRLLLL : Tree :=
  Tree.leaf ⟨-2656,-2655,2211,2212⟩ 148
def rootLRRLRLLLR : Tree :=
  Tree.leaf ⟨-2656,-2655,2211,2212⟩ 148
def rootLRRLRLLRL : Tree :=
  Tree.leaf ⟨-2156,-2155,1711,1712⟩ 153
def rootLRRLRLLRR : Tree :=
  Tree.leaf ⟨-1656,-1655,2211,2212⟩ 147
def rootLRRLRLRLL : Tree :=
  Tree.leaf ⟨-1156,-1155,1711,1712⟩ 152
def rootLRRLRLRLR : Tree :=
  Tree.leaf ⟨-1156,-1155,1711,1712⟩ 152
def rootLRRLRLRRL : Tree :=
  Tree.leaf ⟨-156,-155,1711,1712⟩ 402
def rootLRRLRLRRR : Tree :=
  Tree.leaf ⟨-656,-655,2211,2212⟩ 146
def rootLRRLRL : Tree :=
  Tree.fork ⟨-2656,-155,1711,2212⟩ (Tree.fork ⟨-2656,-1655,1711,2212⟩ (Tree.fork ⟨-2656,-2655,2211,2212⟩ (rootLRRLRLLLL) (rootLRRLRLLLR)) (Tree.fork ⟨-2156,-1655,1711,2212⟩ (rootLRRLRLLRL) (rootLRRLRLLRR))) (Tree.fork ⟨-1156,-155,1711,2212⟩ (Tree.fork ⟨-1156,-1155,1711,1712⟩ (rootLRRLRLRLL) (rootLRRLRLRLR)) (Tree.fork ⟨-656,-155,1711,2212⟩ (rootLRRLRLRRL) (rootLRRLRLRRR)))
def rootLRRLRRLLL : Tree :=
  Tree.leaf ⟨-2656,-2655,3211,3212⟩ 138
def rootLRRLRRLLR : Tree :=
  Tree.leaf ⟨-2656,-2655,3211,3212⟩ 138
def rootLRRLRRLRL : Tree :=
  Tree.leaf ⟨-2156,-2155,2711,2712⟩ 142
def rootLRRLRRLRR : Tree :=
  Tree.leaf ⟨-1156,-1155,2711,2712⟩ 141
def rootLRRLRRRLL : Tree :=
  Tree.leaf ⟨-1656,-1655,3211,3212⟩ 137
def rootLRRLRRRLR : Tree :=
  Tree.leaf ⟨-2156,-2155,3711,3712⟩ 134
def rootLRRLRRRRL : Tree :=
  Tree.leaf ⟨-1927,-1926,4273,4274⟩ 231
def rootLRRLRRRRR : Tree :=
  Tree.leaf ⟨-1094,-1093,4593,4594⟩ 232
def rootLRRLRR : Tree :=
  Tree.fork ⟨-2656,-1093,2711,4594⟩ (Tree.fork ⟨-2656,-1155,2711,3212⟩ (Tree.fork ⟨-2656,-2655,3211,3212⟩ (rootLRRLRRLLL) (rootLRRLRRLLR)) (Tree.fork ⟨-2156,-1155,2711,2712⟩ (rootLRRLRRLRL) (rootLRRLRRLRR))) (Tree.fork ⟨-2156,-1093,3211,4594⟩ (Tree.fork ⟨-2156,-1655,3211,3712⟩ (rootLRRLRRRLL) (rootLRRLRRRLR)) (Tree.fork ⟨-1927,-1093,4273,4594⟩ (rootLRRLRRRRL) (rootLRRLRRRRR)))
def rootLRRRLLLLL : Tree :=
  Tree.leaf ⟨-5519,-5518,4612,4613⟩ 267
def rootLRRRLLLLR : Tree :=
  Tree.leaf ⟨-5519,-5518,4612,4613⟩ 267
def rootLRRRLLLRL : Tree :=
  Tree.leaf ⟨-4819,-4818,5025,5026⟩ 266
def rootLRRRLLLRR : Tree :=
  Tree.leaf ⟨-5160,-5159,5618,5619⟩ 264
def rootLRRRLLRLL : Tree :=
  Tree.leaf ⟨-3718,-3717,4788,4789⟩ 240
def rootLRRRLLRLR : Tree :=
  Tree.leaf ⟨-3718,-3717,4788,4789⟩ 240
def rootLRRRLLRRL : Tree :=
  Tree.leaf ⟨-2884,-2883,5107,5108⟩ 241
def rootLRRRLLRRR : Tree :=
  Tree.leaf ⟨-2946,-2945,5683,5684⟩ 246
def rootLRRRLL : Tree :=
  Tree.fork ⟨-5519,-2883,4612,5684⟩ (Tree.fork ⟨-5519,-4818,4612,5619⟩ (Tree.fork ⟨-5519,-5518,4612,4613⟩ (rootLRRRLLLLL) (rootLRRRLLLLR)) (Tree.fork ⟨-5160,-4818,5025,5619⟩ (rootLRRRLLLRL) (rootLRRRLLLRR))) (Tree.fork ⟨-3718,-2883,4788,5684⟩ (Tree.fork ⟨-3718,-3717,4788,4789⟩ (rootLRRRLLRLL) (rootLRRRLLRLR)) (Tree.fork ⟨-2946,-2883,5107,5684⟩ (rootLRRRLLRRL) (rootLRRRLLRRR)))
def rootLRRRLRLLL : Tree :=
  Tree.leaf ⟨-4892,-4891,6606,6607⟩ 263
def rootLRRRLRLLR : Tree :=
  Tree.leaf ⟨-4892,-4891,6606,6607⟩ 263
def rootLRRRLRLRL : Tree :=
  Tree.leaf ⟨-4532,-4531,6067,6068⟩ 262
def rootLRRRLRLRR : Tree :=
  Tree.leaf ⟨-3904,-3903,6516,6517⟩ 258
def rootLRRRLRRLL : Tree :=
  Tree.leaf ⟨-3008,-3007,6259,6260⟩ 251
def rootLRRRLRRLR : Tree :=
  Tree.leaf ⟨-2175,-2174,6578,6579⟩ 252
def rootLRRRLRRRL : Tree :=
  Tree.leaf ⟨-3070,-3069,6835,6836⟩ 255
def rootLRRRLRRRR : Tree :=
  Tree.leaf ⟨-2237,-2236,7155,7156⟩ 256
def rootLRRRLR : Tree :=
  Tree.fork ⟨-4892,-2174,6067,7156⟩ (Tree.fork ⟨-4892,-3903,6067,6607⟩ (Tree.fork ⟨-4892,-4891,6606,6607⟩ (rootLRRRLRLLL) (rootLRRRLRLLR)) (Tree.fork ⟨-4532,-3903,6067,6517⟩ (rootLRRRLRLRL) (rootLRRRLRLRR))) (Tree.fork ⟨-3070,-2174,6259,7156⟩ (Tree.fork ⟨-3008,-2174,6259,6579⟩ (rootLRRRLRRLL) (rootLRRRLRRLR)) (Tree.fork ⟨-3070,-2236,6835,7156⟩ (rootLRRRLRRRL) (rootLRRRLRRRR)))
def rootLRRRRLLLL : Tree :=
  Tree.leaf ⟨-1989,-1988,4850,4851⟩ 235
def rootLRRRRLLLR : Tree :=
  Tree.leaf ⟨-1989,-1988,4850,4851⟩ 235
def rootLRRRRLLRL : Tree :=
  Tree.leaf ⟨-2051,-2050,5426,5427⟩ 242
def rootLRRRRLLRR : Tree :=
  Tree.leaf ⟨-1218,-1217,5745,5746⟩ 243
def rootLRRRRLRLL : Tree :=
  Tree.leaf ⟨-260,-259,4912,4913⟩ 233
def rootLRRRRLRLR : Tree :=
  Tree.leaf ⟨-260,-259,4912,4913⟩ 233
def rootLRRRRLRRL : Tree :=
  Tree.leaf ⟨-1156,-1155,5169,5170⟩ 236
def rootLRRRRLRRR : Tree :=
  Tree.leaf ⟨-322,-321,5488,5489⟩ 237
def rootLRRRRL : Tree :=
  Tree.fork ⟨-2051,-259,4850,5746⟩ (Tree.fork ⟨-2051,-1217,4850,5746⟩ (Tree.fork ⟨-1989,-1988,4850,4851⟩ (rootLRRRRLLLL) (rootLRRRRLLLR)) (Tree.fork ⟨-2051,-1217,5426,5746⟩ (rootLRRRRLLRL) (rootLRRRRLLRR))) (Tree.fork ⟨-1156,-259,4912,5489⟩ (Tree.fork ⟨-260,-259,4912,4913⟩ (rootLRRRRLRLL) (rootLRRRRLRLR)) (Tree.fork ⟨-1156,-321,5169,5489⟩ (rootLRRRRLRRL) (rootLRRRRLRRR)))
def rootLRRRRRLLL : Tree :=
  Tree.leaf ⟨-2113,-2112,6002,6003⟩ 247
def rootLRRRRRLLR : Tree :=
  Tree.leaf ⟨-2113,-2112,6002,6003⟩ 247
def rootLRRRRRLRL : Tree :=
  Tree.leaf ⟨-1280,-1279,6321,6322⟩ 248
def rootLRRRRRLRR : Tree :=
  Tree.leaf ⟨-384,-383,6064,6065⟩ 244
def rootLRRRRRRLL : Tree :=
  Tree.leaf ⟨-1342,-1341,6898,6899⟩ 253
def rootLRRRRRRLR : Tree :=
  Tree.leaf ⟨-446,-445,6640,6641⟩ 249
def rootLRRRRRRRL : Tree :=
  Tree.leaf ⟨-1404,-1403,7474,7475⟩ 257
def rootLRRRRRRRR : Tree :=
  Tree.leaf ⟨-508,-507,7217,7218⟩ 254
def rootLRRRRR : Tree :=
  Tree.fork ⟨-2113,-383,6002,7475⟩ (Tree.fork ⟨-2113,-383,6002,6322⟩ (Tree.fork ⟨-2113,-2112,6002,6003⟩ (rootLRRRRRLLL) (rootLRRRRRLLR)) (Tree.fork ⟨-1280,-383,6064,6322⟩ (rootLRRRRRLRL) (rootLRRRRRLRR))) (Tree.fork ⟨-1404,-445,6640,7475⟩ (Tree.fork ⟨-1342,-445,6640,6899⟩ (rootLRRRRRRLL) (rootLRRRRRRLR)) (Tree.fork ⟨-1404,-507,7217,7475⟩ (rootLRRRRRRRL) (rootLRRRRRRRR)))
def rootLRR : Tree :=
  Tree.fork ⟨-5519,-155,1711,7475⟩ (Tree.fork ⟨-5156,-155,1711,4594⟩ (Tree.fork ⟨-5156,-2821,1711,4532⟩ (rootLRRLLL) (rootLRRLLR)) (Tree.fork ⟨-2656,-155,1711,4594⟩ (rootLRRLRL) (rootLRRLRR))) (Tree.fork ⟨-5519,-259,4612,7475⟩ (Tree.fork ⟨-5519,-2174,4612,7156⟩ (rootLRRRLL) (rootLRRRLR)) (Tree.fork ⟨-2113,-259,4850,7475⟩ (rootLRRRRL) (rootLRRRRR)))
def rootRLLLLLLLL : Tree :=
  Tree.leaf ⟨1403,1404,-7475,-7474⟩ 123
def rootRLLLLLLLR : Tree :=
  Tree.leaf ⟨1403,1404,-7475,-7474⟩ 123
def rootRLLLLLLRL : Tree :=
  Tree.leaf ⟨507,508,-7218,-7217⟩ 120
def rootRLLLLLLRR : Tree :=
  Tree.leaf ⟨1341,1342,-6899,-6898⟩ 119
def rootRLLLLLRLL : Tree :=
  Tree.leaf ⟨445,446,-6641,-6640⟩ 115
def rootRLLLLLRLR : Tree :=
  Tree.leaf ⟨445,446,-6641,-6640⟩ 115
def rootRLLLLLRRL : Tree :=
  Tree.leaf ⟨383,384,-6065,-6064⟩ 110
def rootRLLLLLRRR : Tree :=
  Tree.leaf ⟨1279,1280,-6322,-6321⟩ 114
def rootRLLLLL : Tree :=
  Tree.fork ⟨383,1404,-7475,-6064⟩ (Tree.fork ⟨507,1404,-7475,-6898⟩ (Tree.fork ⟨1403,1404,-7475,-7474⟩ (rootRLLLLLLLL) (rootRLLLLLLLR)) (Tree.fork ⟨507,1342,-7218,-6898⟩ (rootRLLLLLLRL) (rootRLLLLLLRR))) (Tree.fork ⟨383,1280,-6641,-6064⟩ (Tree.fork ⟨445,446,-6641,-6640⟩ (rootRLLLLLRLL) (rootRLLLLLRLR)) (Tree.fork ⟨383,1280,-6322,-6064⟩ (rootRLLLLLRRL) (rootRLLLLLRRR)))
def rootRLLLLRLLL : Tree :=
  Tree.leaf ⟨321,322,-5489,-5488⟩ 103
def rootRLLLLRLLR : Tree :=
  Tree.leaf ⟨321,322,-5489,-5488⟩ 103
def rootRLLLLRLRL : Tree :=
  Tree.leaf ⟨259,260,-4913,-4912⟩ 99
def rootRLLLLRLRR : Tree :=
  Tree.leaf ⟨1155,1156,-5170,-5169⟩ 102
def rootRLLLLRRLL : Tree :=
  Tree.leaf ⟨1217,1218,-5746,-5745⟩ 109
def rootRLLLLRRLR : Tree :=
  Tree.leaf ⟨1217,1218,-5746,-5745⟩ 109
def rootRLLLLRRRL : Tree :=
  Tree.leaf ⟨2050,2051,-5427,-5426⟩ 108
def rootRLLLLRRRR : Tree :=
  Tree.leaf ⟨1988,1989,-4851,-4850⟩ 101
def rootRLLLLR : Tree :=
  Tree.fork ⟨259,2051,-5746,-4850⟩ (Tree.fork ⟨259,1156,-5489,-4912⟩ (Tree.fork ⟨321,322,-5489,-5488⟩ (rootRLLLLRLLL) (rootRLLLLRLLR)) (Tree.fork ⟨259,1156,-5170,-4912⟩ (rootRLLLLRLRL) (rootRLLLLRLRR))) (Tree.fork ⟨1217,2051,-5746,-4850⟩ (Tree.fork ⟨1217,1218,-5746,-5745⟩ (rootRLLLLRRLL) (rootRLLLLRRLR)) (Tree.fork ⟨1988,2051,-5427,-4850⟩ (rootRLLLLRRRL) (rootRLLLLRRRR)))
def rootRLLLRLLLL : Tree :=
  Tree.leaf ⟨2236,2237,-7156,-7155⟩ 122
def rootRLLLRLLLR : Tree :=
  Tree.leaf ⟨2236,2237,-7156,-7155⟩ 122
def rootRLLLRLLRL : Tree :=
  Tree.leaf ⟨2174,2175,-6579,-6578⟩ 118
def rootRLLLRLLRR : Tree :=
  Tree.leaf ⟨3007,3008,-6260,-6259⟩ 117
def rootRLLLRLRLL : Tree :=
  Tree.leaf ⟨3069,3070,-6836,-6835⟩ 121
def rootRLLLRLRLR : Tree :=
  Tree.leaf ⟨3069,3070,-6836,-6835⟩ 121
def rootRLLLRLRRL : Tree :=
  Tree.leaf ⟨3903,3904,-6517,-6516⟩ 124
def rootRLLLRLRRR : Tree :=
  Tree.leaf ⟨4891,4892,-6607,-6606⟩ 129
def rootRLLLRL : Tree :=
  Tree.fork ⟨2174,4892,-7156,-6259⟩ (Tree.fork ⟨2174,3008,-7156,-6259⟩ (Tree.fork ⟨2236,2237,-7156,-7155⟩ (rootRLLLRLLLL) (rootRLLLRLLLR)) (Tree.fork ⟨2174,3008,-6579,-6259⟩ (rootRLLLRLLRL) (rootRLLLRLLRR))) (Tree.fork ⟨3069,4892,-6836,-6516⟩ (Tree.fork ⟨3069,3070,-6836,-6835⟩ (rootRLLLRLRLL) (rootRLLLRLRLR)) (Tree.fork ⟨3903,4892,-6607,-6516⟩ (rootRLLLRLRRL) (rootRLLLRLRRR)))
def rootRLLLRRLLL : Tree :=
  Tree.leaf ⟨2112,2113,-6003,-6002⟩ 113
def rootRLLLRRLLR : Tree :=
  Tree.leaf ⟨2112,2113,-6003,-6002⟩ 113
def rootRLLLRRLRL : Tree :=
  Tree.leaf ⟨2945,2946,-5684,-5683⟩ 112
def rootRLLLRRLRR : Tree :=
  Tree.leaf ⟨2883,2884,-5108,-5107⟩ 107
def rootRLLLRRRLL : Tree :=
  Tree.leaf ⟨4531,4532,-6068,-6067⟩ 128
def rootRLLLRRRLR : Tree :=
  Tree.leaf ⟨5159,5160,-5619,-5618⟩ 130
def rootRLLLRRRRL : Tree :=
  Tree.leaf ⟨3717,3718,-4789,-4788⟩ 106
def rootRLLLRRRRR : Tree :=
  Tree.leaf ⟨4818,4819,-5026,-5025⟩ 132
def rootRLLLRR : Tree :=
  Tree.fork ⟨2112,5160,-6068,-4788⟩ (Tree.fork ⟨2112,2946,-6003,-5107⟩ (Tree.fork ⟨2112,2113,-6003,-6002⟩ (rootRLLLRRLLL) (rootRLLLRRLLR)) (Tree.fork ⟨2883,2946,-5684,-5107⟩ (rootRLLLRRLRL) (rootRLLLRRLRR))) (Tree.fork ⟨3717,5160,-6068,-4788⟩ (Tree.fork ⟨4531,5160,-6068,-5618⟩ (rootRLLLRRRLL) (rootRLLLRRRLR)) (Tree.fork ⟨3717,4819,-5026,-4788⟩ (rootRLLLRRRRL) (rootRLLLRRRRR)))
def rootRLLRLLLLL : Tree :=
  Tree.leaf ⟨1093,1094,-4594,-4593⟩ 98
def rootRLLRLLLLR : Tree :=
  Tree.leaf ⟨1093,1094,-4594,-4593⟩ 98
def rootRLLRLLLRL : Tree :=
  Tree.leaf ⟨1926,1927,-4274,-4273⟩ 97
def rootRLLRLLLRR : Tree :=
  Tree.leaf ⟨2155,2156,-3712,-3711⟩ 0
def rootRLLRLLRLL : Tree :=
  Tree.leaf ⟨1155,1156,-2712,-2711⟩ 7
def rootRLLRLLRLR : Tree :=
  Tree.leaf ⟨1155,1156,-2712,-2711⟩ 7
def rootRLLRLLRRL : Tree :=
  Tree.leaf ⟨1655,1656,-3212,-3211⟩ 3
def rootRLLRLLRRR : Tree :=
  Tree.leaf ⟨2655,2656,-3212,-3211⟩ 4
def rootRLLRLL : Tree :=
  Tree.fork ⟨1093,2656,-4594,-2711⟩ (Tree.fork ⟨1093,2156,-4594,-3711⟩ (Tree.fork ⟨1093,1094,-4594,-4593⟩ (rootRLLRLLLLL) (rootRLLRLLLLR)) (Tree.fork ⟨1926,2156,-4274,-3711⟩ (rootRLLRLLLRL) (rootRLLRLLLRR))) (Tree.fork ⟨1155,2656,-3212,-2711⟩ (Tree.fork ⟨1155,1156,-2712,-2711⟩ (rootRLLRLLRLL) (rootRLLRLLRLR)) (Tree.fork ⟨1655,2656,-3212,-3211⟩ (rootRLLRLLRRL) (rootRLLRLLRRR)))
def rootRLLRLRLLL : Tree :=
  Tree.leaf ⟨155,156,-1712,-1711⟩ 393
def rootRLLRLRLLR : Tree :=
  Tree.leaf ⟨155,156,-1712,-1711⟩ 393
def rootRLLRLRLRL : Tree :=
  Tree.leaf ⟨655,656,-2212,-2211⟩ 12
def rootRLLRLRLRR : Tree :=
  Tree.leaf ⟨1155,1156,-1712,-1711⟩ 18
def rootRLLRLRRLL : Tree :=
  Tree.leaf ⟨2155,2156,-2712,-2711⟩ 8
def rootRLLRLRRLR : Tree :=
  Tree.leaf ⟨1655,1656,-2212,-2211⟩ 13
def rootRLLRLRRRL : Tree :=
  Tree.leaf ⟨2655,2656,-2212,-2211⟩ 14
def rootRLLRLRRRR : Tree :=
  Tree.leaf ⟨2155,2156,-1712,-1711⟩ 19
def rootRLLRLR : Tree :=
  Tree.fork ⟨155,2656,-2712,-1711⟩ (Tree.fork ⟨155,1156,-2212,-1711⟩ (Tree.fork ⟨155,156,-1712,-1711⟩ (rootRLLRLRLLL) (rootRLLRLRLLR)) (Tree.fork ⟨655,1156,-2212,-1711⟩ (rootRLLRLRLRL) (rootRLLRLRLRR))) (Tree.fork ⟨1655,2656,-2712,-1711⟩ (Tree.fork ⟨1655,2156,-2712,-2211⟩ (rootRLLRLRRLL) (rootRLLRLRRLR)) (Tree.fork ⟨2155,2656,-2212,-1711⟩ (rootRLLRLRRRL) (rootRLLRLRRRR)))
def rootRLLRRLLLL : Tree :=
  Tree.leaf ⟨2821,2822,-4532,-4531⟩ 100
def rootRLLRRLLLR : Tree :=
  Tree.leaf ⟨2821,2822,-4532,-4531⟩ 100
def rootRLLRRLLRL : Tree :=
  Tree.leaf ⟨3655,3656,-4212,-4211⟩ 394
def rootRLLRRLLRR : Tree :=
  Tree.leaf ⟨3155,3156,-3712,-3711⟩ 1
def rootRLLRRLRLL : Tree :=
  Tree.leaf ⟨5518,5519,-4613,-4612⟩ 133
def rootRLLRRLRLR : Tree :=
  Tree.leaf ⟨5518,5519,-4613,-4612⟩ 133
def rootRLLRRLRRL : Tree :=
  Tree.leaf ⟨4550,4551,-4469,-4468⟩ 127
def rootRLLRRLRRR : Tree :=
  Tree.leaf ⟨4155,4156,-3712,-3711⟩ 2
def rootRLLRRL : Tree :=
  Tree.fork ⟨2821,5519,-4613,-3711⟩ (Tree.fork ⟨2821,3656,-4532,-3711⟩ (Tree.fork ⟨2821,2822,-4532,-4531⟩ (rootRLLRRLLLL) (rootRLLRRLLLR)) (Tree.fork ⟨3155,3656,-4212,-3711⟩ (rootRLLRRLLRL) (rootRLLRRLLRR))) (Tree.fork ⟨4155,5519,-4613,-3711⟩ (Tree.fork ⟨5518,5519,-4613,-4612⟩ (rootRLLRRLRLL) (rootRLLRRLRLR)) (Tree.fork ⟨4155,4551,-4469,-3711⟩ (rootRLLRRLRRL) (rootRLLRRLRRR)))
def rootRLLRRRLLL : Tree :=
  Tree.leaf ⟨3655,3656,-3212,-3211⟩ 5
def rootRLLRRRLLR : Tree :=
  Tree.leaf ⟨3655,3656,-3212,-3211⟩ 5
def rootRLLRRRLRL : Tree :=
  Tree.leaf ⟨3155,3156,-2712,-2711⟩ 9
def rootRLLRRRLRR : Tree :=
  Tree.leaf ⟨3655,3656,-2212,-2211⟩ 15
def rootRLLRRRRLL : Tree :=
  Tree.leaf ⟨4655,4656,-3212,-3211⟩ 6
def rootRLLRRRRLR : Tree :=
  Tree.leaf ⟨4155,4156,-2712,-2711⟩ 10
def rootRLLRRRRRL : Tree :=
  Tree.leaf ⟨5155,5156,-2712,-2711⟩ 11
def rootRLLRRRRRR : Tree :=
  Tree.leaf ⟨4655,4656,-2212,-2211⟩ 16
def rootRLLRRR : Tree :=
  Tree.fork ⟨3155,5156,-3212,-2211⟩ (Tree.fork ⟨3155,3656,-3212,-2211⟩ (Tree.fork ⟨3655,3656,-3212,-3211⟩ (rootRLLRRRLLL) (rootRLLRRRLLR)) (Tree.fork ⟨3155,3656,-2712,-2211⟩ (rootRLLRRRLRL) (rootRLLRRRLRR))) (Tree.fork ⟨4155,5156,-3212,-2211⟩ (Tree.fork ⟨4155,4656,-3212,-2711⟩ (rootRLLRRRRLL) (rootRLLRRRRLR)) (Tree.fork ⟨4655,5156,-2712,-2211⟩ (rootRLLRRRRRL) (rootRLLRRRRRR)))
def rootRLL : Tree :=
  Tree.fork ⟨155,5519,-7475,-1711⟩ (Tree.fork ⟨259,5160,-7475,-4788⟩ (Tree.fork ⟨259,2051,-7475,-4850⟩ (rootRLLLLL) (rootRLLLLR)) (Tree.fork ⟨2112,5160,-7156,-4788⟩ (rootRLLLRL) (rootRLLLRR))) (Tree.fork ⟨155,5519,-4613,-1711⟩ (Tree.fork ⟨155,2656,-4594,-1711⟩ (rootRLLRLL) (rootRLLRLR)) (Tree.fork ⟨2821,5519,-4613,-2211⟩ (rootRLLRRL) (rootRLLRRR)))
def rootRLRLLLLLL : Tree :=
  Tree.leaf ⟨5519,5520,-6157,-6156⟩ 125
def rootRLRLLLLLR : Tree :=
  Tree.leaf ⟨5519,5520,-6157,-6156⟩ 125
def rootRLRLLLLRL : Tree :=
  Tree.leaf ⟨6147,6148,-5708,-5707⟩ 131
def rootRLRLLLLRR : Tree :=
  Tree.leaf ⟨5787,5788,-5169,-5168⟩ 126
def rootRLRLLLRLL : Tree :=
  Tree.leaf ⟨8441,8442,-4723,-4722⟩ 298
def rootRLRLLLRLR : Tree :=
  Tree.leaf ⟨8441,8442,-4723,-4722⟩ 298
def rootRLRLLLRRL : Tree :=
  Tree.leaf ⟨9414,9415,-4856,-4855⟩ 291
def rootRLRLLLRRR : Tree :=
  Tree.leaf ⟨9128,9129,-4303,-4302⟩ 297
def rootRLRLLL : Tree :=
  Tree.fork ⟨5519,9415,-6157,-4302⟩ (Tree.fork ⟨5519,6148,-6157,-5168⟩ (Tree.fork ⟨5519,5520,-6157,-6156⟩ (rootRLRLLLLLL) (rootRLRLLLLLR)) (Tree.fork ⟨5787,6148,-5708,-5168⟩ (rootRLRLLLLRL) (rootRLRLLLLRR))) (Tree.fork ⟨8441,9415,-4856,-4302⟩ (Tree.fork ⟨8441,8442,-4723,-4722⟩ (rootRLRLLLRLL) (rootRLRLLLRLR)) (Tree.fork ⟨9128,9415,-4856,-4302⟩ (rootRLRLLLRRL) (rootRLRLLLRRR)))
def rootRLRLLRLLL : Tree :=
  Tree.leaf ⟨7321,7322,-3851,-3850⟩ 271
def rootRLRLLRLLR : Tree :=
  Tree.leaf ⟨7321,7322,-3851,-3850⟩ 271
def rootRLRLLRLRL : Tree :=
  Tree.leaf ⟨6488,6489,-3532,-3531⟩ 268
def rootRLRLLRLRR : Tree :=
  Tree.leaf ⟨7383,7384,-3274,-3273⟩ 272
def rootRLRLLRRLL : Tree :=
  Tree.leaf ⟨8155,8156,-4170,-4169⟩ 292
def rootRLRLLRRLR : Tree :=
  Tree.leaf ⟨8155,8156,-4170,-4169⟩ 292
def rootRLRLLRRRL : Tree :=
  Tree.leaf ⟨8217,8218,-3594,-3593⟩ 275
def rootRLRLLRRRR : Tree :=
  Tree.leaf ⟨9112,9113,-3336,-3335⟩ 279
def rootRLRLLR : Tree :=
  Tree.fork ⟨6488,9113,-4170,-3273⟩ (Tree.fork ⟨6488,7384,-3851,-3273⟩ (Tree.fork ⟨7321,7322,-3851,-3850⟩ (rootRLRLLRLLL) (rootRLRLLRLLR)) (Tree.fork ⟨6488,7384,-3532,-3273⟩ (rootRLRLLRLRL) (rootRLRLLRLRR))) (Tree.fork ⟨8155,9113,-4170,-3335⟩ (Tree.fork ⟨8155,8156,-4170,-4169⟩ (rootRLRLLRRLL) (rootRLRLLRRLR)) (Tree.fork ⟨8217,9113,-3594,-3335⟩ (rootRLRLLRRRL) (rootRLRLLRRRR)))
def rootRLRLRLLLL : Tree :=
  Tree.leaf ⟨5655,5656,-3212,-3211⟩ 395
def rootRLRLRLLLR : Tree :=
  Tree.leaf ⟨5655,5656,-3212,-3211⟩ 395
def rootRLRLRLLRL : Tree :=
  Tree.leaf ⟨6550,6551,-2955,-2954⟩ 269
def rootRLRLRLLRR : Tree :=
  Tree.leaf ⟨7445,7446,-2698,-2697⟩ 273
def rootRLRLRLRLL : Tree :=
  Tree.leaf ⟨5655,5656,-2212,-2211⟩ 17
def rootRLRLRLRLR : Tree :=
  Tree.leaf ⟨5655,5656,-2212,-2211⟩ 17
def rootRLRLRLRRL : Tree :=
  Tree.leaf ⟨6612,6613,-2379,-2378⟩ 270
def rootRLRLRLRRR : Tree :=
  Tree.leaf ⟨7507,7508,-2122,-2121⟩ 274
def rootRLRLRL : Tree :=
  Tree.fork ⟨5655,7508,-3212,-2121⟩ (Tree.fork ⟨5655,7446,-3212,-2697⟩ (Tree.fork ⟨5655,5656,-3212,-3211⟩ (rootRLRLRLLLL) (rootRLRLRLLLR)) (Tree.fork ⟨6550,7446,-2955,-2697⟩ (rootRLRLRLLRL) (rootRLRLRLLRR))) (Tree.fork ⟨5655,7508,-2379,-2121⟩ (Tree.fork ⟨5655,5656,-2212,-2211⟩ (rootRLRLRLRLL) (rootRLRLRLRLR)) (Tree.fork ⟨6612,7508,-2379,-2121⟩ (rootRLRLRLRRL) (rootRLRLRLRRR)))
def rootRLRLRRLLL : Tree :=
  Tree.leaf ⟨8279,8280,-3017,-3016⟩ 276
def rootRLRLRRLLR : Tree :=
  Tree.leaf ⟨8279,8280,-3017,-3016⟩ 276
def rootRLRLRRLRL : Tree :=
  Tree.leaf ⟨9174,9175,-2760,-2759⟩ 280
def rootRLRLRRLRR : Tree :=
  Tree.leaf ⟨10007,10008,-3079,-3078⟩ 283
def rootRLRLRRRLL : Tree :=
  Tree.leaf ⟨8341,8342,-2441,-2440⟩ 277
def rootRLRLRRRLR : Tree :=
  Tree.leaf ⟨8403,8404,-1865,-1864⟩ 278
def rootRLRLRRRRL : Tree :=
  Tree.leaf ⟨9236,9237,-2184,-2183⟩ 281
def rootRLRLRRRRR : Tree :=
  Tree.leaf ⟨10069,10070,-2503,-2502⟩ 284
def rootRLRLRR : Tree :=
  Tree.fork ⟨8279,10070,-3079,-1864⟩ (Tree.fork ⟨8279,10008,-3079,-2759⟩ (Tree.fork ⟨8279,8280,-3017,-3016⟩ (rootRLRLRRLLL) (rootRLRLRRLLR)) (Tree.fork ⟨9174,10008,-3079,-2759⟩ (rootRLRLRRLRL) (rootRLRLRRLRR))) (Tree.fork ⟨8341,10070,-2503,-1864⟩ (Tree.fork ⟨8341,8404,-2441,-1864⟩ (rootRLRLRRRLL) (rootRLRLRRRLR)) (Tree.fork ⟨9236,10070,-2503,-2183⟩ (rootRLRLRRRRL) (rootRLRLRRRRR)))
def rootRLRRLLLLL : Tree :=
  Tree.leaf ⟨10360,10361,-5043,-5042⟩ 296
def rootRLRRLLLLR : Tree :=
  Tree.leaf ⟨10360,10361,-5043,-5042⟩ 296
def rootRLRRLLLRL : Tree :=
  Tree.leaf ⟨10167,10168,-4477,-4476⟩ 295
def rootRLRRLLLRR : Tree :=
  Tree.leaf ⟨11113,11114,-4664,-4663⟩ 290
def rootRLRRLLRLL : Tree :=
  Tree.leaf ⟨11867,11868,-4284,-4283⟩ 294
def rootRLRRLLRLR : Tree :=
  Tree.leaf ⟨11867,11868,-4284,-4283⟩ 294
def rootRLRRLLRRL : Tree :=
  Tree.leaf ⟨10921,10922,-4097,-4096⟩ 293
def rootRLRRLLRRR : Tree :=
  Tree.leaf ⟨11674,11675,-3718,-3717⟩ 289
def rootRLRRLL : Tree :=
  Tree.fork ⟨10167,11868,-5043,-3717⟩ (Tree.fork ⟨10167,11114,-5043,-4476⟩ (Tree.fork ⟨10360,10361,-5043,-5042⟩ (rootRLRRLLLLL) (rootRLRRLLLLR)) (Tree.fork ⟨10167,11114,-4664,-4476⟩ (rootRLRRLLLRL) (rootRLRRLLLRR))) (Tree.fork ⟨10921,11868,-4284,-3717⟩ (Tree.fork ⟨11867,11868,-4284,-4283⟩ (rootRLRRLLRLL) (rootRLRRLLRLR)) (Tree.fork ⟨10921,11675,-4097,-3717⟩ (rootRLRRLLRRL) (rootRLRRLLRRR)))
def rootRLRRLRLLL : Tree :=
  Tree.leaf ⟨10841,10842,-3399,-3398⟩ 286
def rootRLRRLRLLR : Tree :=
  Tree.leaf ⟨10841,10842,-3399,-3398⟩ 286
def rootRLRRLRLRL : Tree :=
  Tree.leaf ⟨10903,10904,-2822,-2821⟩ 287
def rootRLRRLRLRR : Tree :=
  Tree.leaf ⟨11736,11737,-3141,-3140⟩ 288
def rootRLRRLRRLL : Tree :=
  Tree.leaf ⟨10132,10133,-1927,-1926⟩ 285
def rootRLRRLRRLR : Tree :=
  Tree.leaf ⟨10965,10966,-2246,-2245⟩ 408
def rootRLRRLRRRL : Tree :=
  Tree.leaf ⟨11965,11966,-2246,-2245⟩ 300
def rootRLRRLRRRR : Tree :=
  Tree.leaf ⟨11465,11466,-1746,-1745⟩ 299
def rootRLRRLR : Tree :=
  Tree.fork ⟨10132,11966,-3399,-1745⟩ (Tree.fork ⟨10841,11737,-3399,-2821⟩ (Tree.fork ⟨10841,10842,-3399,-3398⟩ (rootRLRRLRLLL) (rootRLRRLRLLR)) (Tree.fork ⟨10903,11737,-3141,-2821⟩ (rootRLRRLRLRL) (rootRLRRLRLRR))) (Tree.fork ⟨10132,11966,-2246,-1745⟩ (Tree.fork ⟨10132,10966,-2246,-1926⟩ (rootRLRRLRRLL) (rootRLRRLRRLR)) (Tree.fork ⟨11465,11966,-2246,-1745⟩ (rootRLRRLRRRL) (rootRLRRLRRRR)))
def rootRLRRRLLLL : Tree :=
  Tree.leaf ⟨12465,12466,-2746,-2745⟩ 301
def rootRLRRRLLLR : Tree :=
  Tree.leaf ⟨12465,12466,-2746,-2745⟩ 301
def rootRLRRRLLRL : Tree :=
  Tree.leaf ⟨13465,13466,-2746,-2745⟩ 305
def rootRLRRRLLRR : Tree :=
  Tree.leaf ⟨12965,12966,-2246,-2245⟩ 304
def rootRLRRRLRLL : Tree :=
  Tree.leaf ⟨12465,12466,-1746,-1745⟩ 303
def rootRLRRRLRLR : Tree :=
  Tree.leaf ⟨12465,12466,-1746,-1745⟩ 303
def rootRLRRRLRRL : Tree :=
  Tree.leaf ⟨13965,13966,-2246,-2245⟩ 308
def rootRLRRRLRRR : Tree :=
  Tree.leaf ⟨13465,13466,-1746,-1745⟩ 307
def rootRLRRRL : Tree :=
  Tree.fork ⟨12465,13966,-2746,-1745⟩ (Tree.fork ⟨12465,13466,-2746,-2245⟩ (Tree.fork ⟨12465,12466,-2746,-2745⟩ (rootRLRRRLLLL) (rootRLRRRLLLR)) (Tree.fork ⟨12965,13466,-2746,-2245⟩ (rootRLRRRLLRL) (rootRLRRRLLRR))) (Tree.fork ⟨12465,13966,-2246,-1745⟩ (Tree.fork ⟨12465,12466,-1746,-1745⟩ (rootRLRRRLRLL) (rootRLRRRLRLR)) (Tree.fork ⟨13465,13966,-2246,-1745⟩ (rootRLRRRLRRL) (rootRLRRRLRRR)))
def rootRLRRRRLLL : Tree :=
  Tree.leaf ⟨14465,14466,-2746,-2745⟩ 309
def rootRLRRRRLLR : Tree :=
  Tree.leaf ⟨14465,14466,-2746,-2745⟩ 309
def rootRLRRRRLRL : Tree :=
  Tree.leaf ⟨14965,14966,-2246,-2245⟩ 312
def rootRLRRRRLRR : Tree :=
  Tree.leaf ⟨14465,14466,-1746,-1745⟩ 311
def rootRLRRRRRLL : Tree :=
  Tree.leaf ⟨15465,15466,-2746,-2745⟩ 313
def rootRLRRRRRLR : Tree :=
  Tree.leaf ⟨15965,15966,-2246,-2245⟩ 316
def rootRLRRRRRRL : Tree :=
  Tree.leaf ⟨15465,15466,-1746,-1745⟩ 315
def rootRLRRRRRRR : Tree :=
  Tree.leaf ⟨16465,16466,-1746,-1745⟩ 319
def rootRLRRRR : Tree :=
  Tree.fork ⟨14465,16466,-2746,-1745⟩ (Tree.fork ⟨14465,14966,-2746,-1745⟩ (Tree.fork ⟨14465,14466,-2746,-2745⟩ (rootRLRRRRLLL) (rootRLRRRRLLR)) (Tree.fork ⟨14465,14966,-2246,-1745⟩ (rootRLRRRRLRL) (rootRLRRRRLRR))) (Tree.fork ⟨15465,16466,-2746,-1745⟩ (Tree.fork ⟨15465,15966,-2746,-2245⟩ (rootRLRRRRRLL) (rootRLRRRRRLR)) (Tree.fork ⟨15465,16466,-1746,-1745⟩ (rootRLRRRRRRL) (rootRLRRRRRRR)))
def rootRLR : Tree :=
  Tree.fork ⟨5519,16466,-6157,-1745⟩ (Tree.fork ⟨5519,10070,-6157,-1864⟩ (Tree.fork ⟨5519,9415,-6157,-3273⟩ (rootRLRLLL) (rootRLRLLR)) (Tree.fork ⟨5655,10070,-3212,-1864⟩ (rootRLRLRL) (rootRLRLRR))) (Tree.fork ⟨10132,16466,-5043,-1745⟩ (Tree.fork ⟨10132,11966,-5043,-1745⟩ (rootRLRRLL) (rootRLRRLR)) (Tree.fork ⟨12465,16466,-2746,-1745⟩ (rootRLRRRL) (rootRLRRRR)))
def rootRRLLLLLLL : Tree :=
  Tree.leaf ⟨93,94,-1136,-1135⟩ 39
def rootRRLLLLLLR : Tree :=
  Tree.leaf ⟨93,94,-1136,-1135⟩ 39
def rootRRLLLLLRL : Tree :=
  Tree.leaf ⟨926,927,-817,-816⟩ 33
def rootRRLLLLLRR : Tree :=
  Tree.leaf ⟨1655,1656,-1212,-1211⟩ 23
def rootRRLLLLRLL : Tree :=
  Tree.leaf ⟨3155,3156,-1712,-1711⟩ 20
def rootRRLLLLRLR : Tree :=
  Tree.leaf ⟨3155,3156,-1712,-1711⟩ 20
def rootRRLLLLRRL : Tree :=
  Tree.leaf ⟨2655,2656,-1212,-1211⟩ 24
def rootRRLLLLRRR : Tree :=
  Tree.leaf ⟨2155,2156,-712,-711⟩ 27
def rootRRLLLL : Tree :=
  Tree.fork ⟨93,3156,-1712,-711⟩ (Tree.fork ⟨93,1656,-1212,-816⟩ (Tree.fork ⟨93,94,-1136,-1135⟩ (rootRRLLLLLLL) (rootRRLLLLLLR)) (Tree.fork ⟨926,1656,-1212,-816⟩ (rootRRLLLLLRL) (rootRRLLLLLRR))) (Tree.fork ⟨2155,3156,-1712,-711⟩ (Tree.fork ⟨3155,3156,-1712,-1711⟩ (rootRRLLLLRLL) (rootRRLLLLRLR)) (Tree.fork ⟨2155,2656,-1212,-711⟩ (rootRRLLLLRRL) (rootRRLLLLRRR)))
def rootRRLLLRLLL : Tree :=
  Tree.leaf ⟨31,32,-560,-559⟩ 32
def rootRRLLLRLLR : Tree :=
  Tree.leaf ⟨31,32,-560,-559⟩ 32
def rootRRLLLRLRL : Tree :=
  Tree.leaf ⟨864,865,302,303⟩ 165
def rootRRLLLRLRR : Tree :=
  Tree.leaf ⟨1759,1760,45,46⟩ 164
def rootRRLLLRRLL : Tree :=
  Tree.leaf ⟨3155,3156,-712,-711⟩ 28
def rootRRLLLRRLR : Tree :=
  Tree.leaf ⟨3155,3156,-712,-711⟩ 28
def rootRRLLLRRRL : Tree :=
  Tree.leaf ⟨2655,2656,-212,-211⟩ 392
def rootRRLLLRRRR : Tree :=
  Tree.leaf ⟨3488,3489,107,108⟩ 169
def rootRRLLLR : Tree :=
  Tree.fork ⟨31,3489,-712,303⟩ (Tree.fork ⟨31,1760,-560,303⟩ (Tree.fork ⟨31,32,-560,-559⟩ (rootRRLLLRLLL) (rootRRLLLRLLR)) (Tree.fork ⟨864,1760,45,303⟩ (rootRRLLLRLRL) (rootRRLLLRLRR))) (Tree.fork ⟨2655,3489,-712,108⟩ (Tree.fork ⟨3155,3156,-712,-711⟩ (rootRRLLLRRLL) (rootRRLLLRRLR)) (Tree.fork ⟨2655,3489,-212,108⟩ (rootRRLLLRRRL) (rootRRLLLRRRR)))
def rootRRLLRLLLL : Tree :=
  Tree.leaf ⟨-32,-31,559,560⟩ 166
def rootRRLLRLLLR : Tree :=
  Tree.leaf ⟨-32,-31,559,560⟩ 166
def rootRRLLRLLRL : Tree :=
  Tree.leaf ⟨802,803,878,879⟩ 172
def rootRRLLRLLRR : Tree :=
  Tree.leaf ⟨1635,1636,1197,1198⟩ 178
def rootRRLLRLRLL : Tree :=
  Tree.leaf ⟨740,741,1454,1455⟩ 179
def rootRRLLRLRLR : Tree :=
  Tree.leaf ⟨740,741,1454,1455⟩ 179
def rootRRLLRLRRL : Tree :=
  Tree.leaf ⟨678,679,2031,2032⟩ 185
def rootRRLLRLRRR : Tree :=
  Tree.leaf ⟨1573,1574,1773,1774⟩ 184
def rootRRLLRL : Tree :=
  Tree.fork ⟨-32,1636,559,2032⟩ (Tree.fork ⟨-32,1636,559,1198⟩ (Tree.fork ⟨-32,-31,559,560⟩ (rootRRLLRLLLL) (rootRRLLRLLLR)) (Tree.fork ⟨802,1636,878,1198⟩ (rootRRLLRLLRL) (rootRRLLRLLRR))) (Tree.fork ⟨678,1574,1454,2032⟩ (Tree.fork ⟨740,741,1454,1455⟩ (rootRRLLRLRLL) (rootRRLLRLRLR)) (Tree.fork ⟨678,1574,1773,2032⟩ (rootRRLLRLRRL) (rootRRLLRLRRR)))
def rootRRLLRRLLL : Tree :=
  Tree.leaf ⟨1697,1698,621,622⟩ 171
def rootRRLLRRLLR : Tree :=
  Tree.leaf ⟨1697,1698,621,622⟩ 171
def rootRRLLRRLRL : Tree :=
  Tree.leaf ⟨2593,2594,364,365⟩ 170
def rootRRLLRRLRR : Tree :=
  Tree.leaf ⟨3426,3427,683,684⟩ 176
def rootRRLLRRRLL : Tree :=
  Tree.leaf ⟨2531,2532,940,941⟩ 177
def rootRRLLRRRLR : Tree :=
  Tree.leaf ⟨3364,3365,1259,1260⟩ 182
def rootRRLLRRRRL : Tree :=
  Tree.leaf ⟨2468,2469,1516,1517⟩ 183
def rootRRLLRRRRR : Tree :=
  Tree.leaf ⟨3302,3303,1835,1836⟩ 188
def rootRRLLRR : Tree :=
  Tree.fork ⟨1697,3427,364,1836⟩ (Tree.fork ⟨1697,3427,364,684⟩ (Tree.fork ⟨1697,1698,621,622⟩ (rootRRLLRRLLL) (rootRRLLRRLLR)) (Tree.fork ⟨2593,3427,364,684⟩ (rootRRLLRRLRL) (rootRRLLRRLRR))) (Tree.fork ⟨2468,3365,940,1836⟩ (Tree.fork ⟨2531,3365,940,1260⟩ (rootRRLLRRRLL) (rootRRLLRRRLR)) (Tree.fork ⟨2468,3303,1516,1836⟩ (rootRRLLRRRRL) (rootRRLLRRRRR)))
def rootRRLRLLLLL : Tree :=
  Tree.leaf ⟨2406,2407,2093,2094⟩ 189
def rootRRLRLLLLR : Tree :=
  Tree.leaf ⟨2406,2407,2093,2094⟩ 189
def rootRRLRLLLRL : Tree :=
  Tree.leaf ⟨1511,1512,2350,2351⟩ 190
def rootRRLRLLLRR : Tree :=
  Tree.leaf ⟨2344,2345,2669,2670⟩ 193
def rootRRLRLLRLL : Tree :=
  Tree.leaf ⟨3240,3241,2412,2413⟩ 192
def rootRRLRLLRLR : Tree :=
  Tree.leaf ⟨3240,3241,2412,2413⟩ 192
def rootRRLRLLRRL : Tree :=
  Tree.leaf ⟨2573,2574,3231,3232⟩ 194
def rootRRLRLLRRR : Tree :=
  Tree.leaf ⟨3573,3574,3231,3232⟩ 198
def rootRRLRLL : Tree :=
  Tree.fork ⟨1511,3574,2093,3232⟩ (Tree.fork ⟨1511,2407,2093,2670⟩ (Tree.fork ⟨2406,2407,2093,2094⟩ (rootRRLRLLLLL) (rootRRLRLLLLR)) (Tree.fork ⟨1511,2345,2350,2670⟩ (rootRRLRLLLRL) (rootRRLRLLLRR))) (Tree.fork ⟨2573,3574,2412,3232⟩ (Tree.fork ⟨3240,3241,2412,2413⟩ (rootRRLRLLRLL) (rootRRLRLLRLR)) (Tree.fork ⟨2573,3574,3231,3232⟩ (rootRRLRLLRRL) (rootRRLRLLRRR)))
def rootRRLRLRLLL : Tree :=
  Tree.leaf ⟨2073,2074,3731,3732⟩ 195
def rootRRLRLRLLR : Tree :=
  Tree.leaf ⟨2073,2074,3731,3732⟩ 195
def rootRRLRLRLRL : Tree :=
  Tree.leaf ⟨1573,1574,4231,4232⟩ 196
def rootRRLRLRLRR : Tree :=
  Tree.leaf ⟨1073,1074,4731,4732⟩ 197
def rootRRLRLRRLL : Tree :=
  Tree.leaf ⟨3073,3074,3731,3732⟩ 199
def rootRRLRLRRLR : Tree :=
  Tree.leaf ⟨2573,2574,4231,4232⟩ 200
def rootRRLRLRRRL : Tree :=
  Tree.leaf ⟨2073,2074,4731,4732⟩ 201
def rootRRLRLRRRR : Tree :=
  Tree.leaf ⟨3573,3574,4231,4232⟩ 205
def rootRRLRLR : Tree :=
  Tree.fork ⟨1073,3574,3731,4732⟩ (Tree.fork ⟨1073,2074,3731,4732⟩ (Tree.fork ⟨2073,2074,3731,3732⟩ (rootRRLRLRLLL) (rootRRLRLRLLR)) (Tree.fork ⟨1073,1574,4231,4732⟩ (rootRRLRLRLRL) (rootRRLRLRLRR))) (Tree.fork ⟨2073,3574,3731,4732⟩ (Tree.fork ⟨2573,3074,3731,4232⟩ (rootRRLRLRRLL) (rootRRLRLRRLR)) (Tree.fork ⟨2073,3574,4231,4732⟩ (rootRRLRLRRRL) (rootRRLRLRRRR)))
def rootRRLRRLLLL : Tree :=
  Tree.leaf ⟨573,574,5231,5232⟩ 407
def rootRRLRRLLLR : Tree :=
  Tree.leaf ⟨573,574,5231,5232⟩ 407
def rootRRLRRLLRL : Tree :=
  Tree.leaf ⟨1573,1574,5231,5232⟩ 202
def rootRRLRRLLRR : Tree :=
  Tree.leaf ⟨2073,2074,5731,5732⟩ 208
def rootRRLRRLRLL : Tree :=
  Tree.leaf ⟨2573,2574,5231,5232⟩ 207
def rootRRLRRLRLR : Tree :=
  Tree.leaf ⟨2573,2574,5231,5232⟩ 207
def rootRRLRRLRRL : Tree :=
  Tree.leaf ⟨3073,3074,4731,4732⟩ 206
def rootRRLRRLRRR : Tree :=
  Tree.leaf ⟨3573,3574,5231,5232⟩ 211
def rootRRLRRL : Tree :=
  Tree.fork ⟨573,3574,4731,5732⟩ (Tree.fork ⟨573,2074,5231,5732⟩ (Tree.fork ⟨573,574,5231,5232⟩ (rootRRLRRLLLL) (rootRRLRRLLLR)) (Tree.fork ⟨1573,2074,5231,5732⟩ (rootRRLRRLLRL) (rootRRLRRLLRR))) (Tree.fork ⟨2573,3574,4731,5232⟩ (Tree.fork ⟨2573,2574,5231,5232⟩ (rootRRLRRLRLL) (rootRRLRRLRLR)) (Tree.fork ⟨3073,3574,4731,5232⟩ (rootRRLRRLRRL) (rootRRLRRLRRR)))
def rootRRLRRRLLL : Tree :=
  Tree.leaf ⟨511,512,5807,5808⟩ 238
def rootRRLRRRLLR : Tree :=
  Tree.leaf ⟨511,512,5807,5808⟩ 238
def rootRRLRRRLRL : Tree :=
  Tree.leaf ⟨449,450,6383,6384⟩ 245
def rootRRLRRRLRR : Tree :=
  Tree.leaf ⟨387,388,6960,6961⟩ 250
def rootRRLRRRRLL : Tree :=
  Tree.leaf ⟨1344,1345,6126,6127⟩ 239
def rootRRLRRRRLR : Tree :=
  Tree.leaf ⟨2573,2574,6231,6232⟩ 213
def rootRRLRRRRRL : Tree :=
  Tree.leaf ⟨3073,3074,5731,5732⟩ 212
def rootRRLRRRRRR : Tree :=
  Tree.leaf ⟨3573,3574,6231,6232⟩ 217
def rootRRLRRR : Tree :=
  Tree.fork ⟨387,3574,5731,6961⟩ (Tree.fork ⟨387,512,5807,6961⟩ (Tree.fork ⟨511,512,5807,5808⟩ (rootRRLRRRLLL) (rootRRLRRRLLR)) (Tree.fork ⟨387,450,6383,6961⟩ (rootRRLRRRLRL) (rootRRLRRRLRR))) (Tree.fork ⟨1344,3574,5731,6232⟩ (Tree.fork ⟨1344,2574,6126,6232⟩ (rootRRLRRRRLL) (rootRRLRRRRLR)) (Tree.fork ⟨3073,3574,5731,6232⟩ (rootRRLRRRRRL) (rootRRLRRRRRR)))
def rootRRL : Tree :=
  Tree.fork ⟨-32,3574,-1712,6961⟩ (Tree.fork ⟨-32,3489,-1712,2032⟩ (Tree.fork ⟨31,3489,-1712,303⟩ (rootRRLLLL) (rootRRLLLR)) (Tree.fork ⟨-32,3427,364,2032⟩ (rootRRLLRL) (rootRRLLRR))) (Tree.fork ⟨387,3574,2093,6961⟩ (Tree.fork ⟨1073,3574,2093,4732⟩ (rootRRLRLL) (rootRRLRLR)) (Tree.fork ⟨387,3574,4731,6961⟩ (rootRRLRRL) (rootRRLRRR)))
def rootRRRLLLLLL : Tree :=
  Tree.leaf ⟨3655,3656,-1212,-1211⟩ 25
def rootRRRLLLLLR : Tree :=
  Tree.leaf ⟨3655,3656,-1212,-1211⟩ 25
def rootRRRLLLLRL : Tree :=
  Tree.leaf ⟨4155,4156,-1712,-1711⟩ 21
def rootRRRLLLLRR : Tree :=
  Tree.leaf ⟨4655,4656,-1212,-1211⟩ 26
def rootRRRLLLRLL : Tree :=
  Tree.leaf ⟨4155,4156,-712,-711⟩ 29
def rootRRRLLLRLR : Tree :=
  Tree.leaf ⟨4155,4156,-712,-711⟩ 29
def rootRRRLLLRRL : Tree :=
  Tree.leaf ⟨4383,4384,-150,-149⟩ 168
def rootRRRLLLRRR : Tree :=
  Tree.leaf ⟨4321,4322,426,427⟩ 175
def rootRRRLLL : Tree :=
  Tree.fork ⟨3655,4656,-1712,427⟩ (Tree.fork ⟨3655,4656,-1712,-1211⟩ (Tree.fork ⟨3655,3656,-1212,-1211⟩ (rootRRRLLLLLL) (rootRRRLLLLLR)) (Tree.fork ⟨4155,4656,-1712,-1211⟩ (rootRRRLLLLRL) (rootRRRLLLLRR))) (Tree.fork ⟨4155,4384,-712,427⟩ (Tree.fork ⟨4155,4156,-712,-711⟩ (rootRRRLLLRLL) (rootRRRLLLRLR)) (Tree.fork ⟨4321,4384,-150,427⟩ (rootRRRLLLRRL) (rootRRRLLLRRR)))
def rootRRRLLRLLL : Tree :=
  Tree.leaf ⟨5155,5156,-1712,-1711⟩ 22
def rootRRRLLRLLR : Tree :=
  Tree.leaf ⟨5155,5156,-1712,-1711⟩ 22
def rootRRRLLRLRL : Tree :=
  Tree.leaf ⟨5217,5218,169,170⟩ 174
def rootRRRLLRLRR : Tree :=
  Tree.leaf ⟨6050,6051,488,489⟩ 406
def rootRRRLLRRLL : Tree :=
  Tree.leaf ⟨9298,9299,-1608,-1607⟩ 282
def rootRRRLLRRLR : Tree :=
  Tree.leaf ⟨11965,11966,-1246,-1245⟩ 302
def rootRRRLLRRRL : Tree :=
  Tree.leaf ⟨12465,12466,-746,-745⟩ 320
def rootRRRLLRRRR : Tree :=
  Tree.leaf ⟨12249,12250,-182,-181⟩ 325
def rootRRRLLR : Tree :=
  Tree.fork ⟨5155,12466,-1712,489⟩ (Tree.fork ⟨5155,6051,-1712,489⟩ (Tree.fork ⟨5155,5156,-1712,-1711⟩ (rootRRRLLRLLL) (rootRRRLLRLLR)) (Tree.fork ⟨5217,6051,169,489⟩ (rootRRRLLRLRL) (rootRRRLLRLRR))) (Tree.fork ⟨9298,12466,-1608,-181⟩ (Tree.fork ⟨9298,11966,-1608,-1245⟩ (rootRRRLLRRLL) (rootRRRLLRRLR)) (Tree.fork ⟨12249,12466,-746,-181⟩ (rootRRRLLRRRL) (rootRRRLLRRRR)))
def rootRRRLRLLLL : Tree :=
  Tree.leaf ⟨12965,12966,-1246,-1245⟩ 306
def rootRRRLRLLLR : Tree :=
  Tree.leaf ⟨12965,12966,-1246,-1245⟩ 306
def rootRRRLRLLRL : Tree :=
  Tree.leaf ⟨13965,13966,-1246,-1245⟩ 310
def rootRRRLRLLRR : Tree :=
  Tree.leaf ⟨13203,13204,-356,-355⟩ 324
def rootRRRLRLRLL : Tree :=
  Tree.leaf ⟨14965,14966,-1246,-1245⟩ 314
def rootRRRLRLRLR : Tree :=
  Tree.leaf ⟨14965,14966,-1246,-1245⟩ 314
def rootRRRLRLRRL : Tree :=
  Tree.leaf ⟨15965,15966,-1246,-1245⟩ 318
def rootRRRLRLRRR : Tree :=
  Tree.leaf ⟨15465,15466,-746,-745⟩ 317
def rootRRRLRL : Tree :=
  Tree.fork ⟨12965,15966,-1246,-355⟩ (Tree.fork ⟨12965,13966,-1246,-355⟩ (Tree.fork ⟨12965,12966,-1246,-1245⟩ (rootRRRLRLLLL) (rootRRRLRLLLR)) (Tree.fork ⟨13203,13966,-1246,-355⟩ (rootRRRLRLLRL) (rootRRRLRLLRR))) (Tree.fork ⟨14965,15966,-1246,-745⟩ (Tree.fork ⟨14965,14966,-1246,-1245⟩ (rootRRRLRLRLL) (rootRRRLRLRLR)) (Tree.fork ⟨15465,15966,-1246,-745⟩ (rootRRRLRLRRL) (rootRRRLRLRRR)))
def rootRRRLRRLLL : Tree :=
  Tree.leaf ⟨13940,13941,34,35⟩ 326
def rootRRRLRRLLR : Tree :=
  Tree.leaf ⟨13940,13941,34,35⟩ 326
def rootRRRLRRLRL : Tree :=
  Tree.leaf ⟨12987,12988,207,208⟩ 321
def rootRRRLRRLRR : Tree :=
  Tree.leaf ⟨13724,13725,597,598⟩ 327
def rootRRRLRRRLL : Tree :=
  Tree.leaf ⟨14987,14988,-126,-125⟩ 328
def rootRRRLRRRLR : Tree :=
  Tree.leaf ⟨14678,14679,423,424⟩ 322
def rootRRRLRRRRL : Tree :=
  Tree.leaf ⟨15965,15966,-246,-245⟩ 323
def rootRRRLRRRRR : Tree :=
  Tree.leaf ⟨15656,15657,303,304⟩ 329
def rootRRRLRR : Tree :=
  Tree.fork ⟨12987,15966,-246,598⟩ (Tree.fork ⟨12987,13941,34,598⟩ (Tree.fork ⟨13940,13941,34,35⟩ (rootRRRLRRLLL) (rootRRRLRRLLR)) (Tree.fork ⟨12987,13725,207,598⟩ (rootRRRLRRLRL) (rootRRRLRRLRR))) (Tree.fork ⟨14678,15966,-246,424⟩ (Tree.fork ⟨14678,14988,-126,424⟩ (rootRRRLRRRLL) (rootRRRLRRRLR)) (Tree.fork ⟨15656,15966,-246,304⟩ (rootRRRLRRRRL) (rootRRRLRRRRR)))
def rootRRRRLLLLL : Tree :=
  Tree.leaf ⟨5155,5156,745,746⟩ 180
def rootRRRRLLLLR : Tree :=
  Tree.leaf ⟨5155,5156,745,746⟩ 180
def rootRRRRLLLRL : Tree :=
  Tree.leaf ⟨4259,4260,1002,1003⟩ 181
def rootRRRRLLLRR : Tree :=
  Tree.leaf ⟨5093,5094,1321,1322⟩ 186
def rootRRRRLLRLL : Tree :=
  Tree.leaf ⟨4135,4136,2155,2156⟩ 191
def rootRRRRLLRLR : Tree :=
  Tree.leaf ⟨4135,4136,2155,2156⟩ 191
def rootRRRRLLRRL : Tree :=
  Tree.leaf ⟨4197,4198,1578,1579⟩ 187
def rootRRRRLLRRR : Tree :=
  Tree.leaf ⟨6051,6052,2611,2612⟩ 230
def rootRRRRLL : Tree :=
  Tree.fork ⟨4135,6052,745,2612⟩ (Tree.fork ⟨4259,5156,745,1322⟩ (Tree.fork ⟨5155,5156,745,746⟩ (rootRRRRLLLLL) (rootRRRRLLLLR)) (Tree.fork ⟨4259,5094,1002,1322⟩ (rootRRRRLLLRL) (rootRRRRLLLRR))) (Tree.fork ⟨4135,6052,1578,2612⟩ (Tree.fork ⟨4135,4136,2155,2156⟩ (rootRRRRLLRLL) (rootRRRRLLRLR)) (Tree.fork ⟨4197,6052,1578,2612⟩ (rootRRRRLLRRL) (rootRRRRLLRRR)))
def rootRRRRLRLLL : Tree :=
  Tree.leaf ⟨4073,4074,2731,2732⟩ 405
def rootRRRRLRLLR : Tree :=
  Tree.leaf ⟨4073,4074,2731,2732⟩ 405
def rootRRRRLRLRL : Tree :=
  Tree.leaf ⟨5073,5074,2731,2732⟩ 224
def rootRRRRLRLRR : Tree :=
  Tree.leaf ⟨4573,4574,3231,3232⟩ 203
def rootRRRRLRRLL : Tree :=
  Tree.leaf ⟨5742,5743,3160,3161⟩ 229
def rootRRRRLRRLR : Tree :=
  Tree.leaf ⟨6505,6506,3603,3604⟩ 227
def rootRRRRLRRRL : Tree :=
  Tree.leaf ⟨6721,6722,3040,3041⟩ 223
def rootRRRRLRRRR : Tree :=
  Tree.leaf ⟨7458,7459,3429,3430⟩ 228
def rootRRRRLR : Tree :=
  Tree.fork ⟨4073,7459,2731,3604⟩ (Tree.fork ⟨4073,5074,2731,3232⟩ (Tree.fork ⟨4073,4074,2731,2732⟩ (rootRRRRLRLLL) (rootRRRRLRLLR)) (Tree.fork ⟨4573,5074,2731,3232⟩ (rootRRRRLRLRL) (rootRRRRLRLRR))) (Tree.fork ⟨5742,7459,3040,3604⟩ (Tree.fork ⟨5742,6506,3160,3604⟩ (rootRRRRLRRLL) (rootRRRRLRRLR)) (Tree.fork ⟨6721,7459,3040,3430⟩ (rootRRRRLRRRL) (rootRRRRLRRRR)))
def rootRRRRRLLLL : Tree :=
  Tree.leaf ⟨4073,4074,3731,3732⟩ 204
def rootRRRRRLLLR : Tree :=
  Tree.leaf ⟨4073,4074,3731,3732⟩ 204
def rootRRRRRLLRL : Tree :=
  Tree.leaf ⟨4573,4574,4231,4232⟩ 209
def rootRRRRRLLRR : Tree :=
  Tree.leaf ⟨4073,4074,4731,4732⟩ 210
def rootRRRRRLRLL : Tree :=
  Tree.leaf ⟨7242,7243,3993,3994⟩ 222
def rootRRRRRLRLR : Tree :=
  Tree.leaf ⟨7242,7243,3993,3994⟩ 222
def rootRRRRRLRRL : Tree :=
  Tree.leaf ⟨6289,6290,4167,4168⟩ 225
def rootRRRRRLRRR : Tree :=
  Tree.leaf ⟨7027,7028,4557,4558⟩ 226
def rootRRRRRL : Tree :=
  Tree.fork ⟨4073,7243,3731,4732⟩ (Tree.fork ⟨4073,4574,3731,4732⟩ (Tree.fork ⟨4073,4074,3731,3732⟩ (rootRRRRRLLLL) (rootRRRRRLLLR)) (Tree.fork ⟨4073,4574,4231,4732⟩ (rootRRRRRLLRL) (rootRRRRRLLRR))) (Tree.fork ⟨6289,7243,3993,4558⟩ (Tree.fork ⟨7242,7243,3993,3994⟩ (rootRRRRRLRLL) (rootRRRRRLRLR)) (Tree.fork ⟨6289,7028,4167,4558⟩ (rootRRRRRLRRL) (rootRRRRRLRRR)))
def rootRRRRRRLLL : Tree :=
  Tree.leaf ⟨4573,4574,5231,5232⟩ 215
def rootRRRRRRLLR : Tree :=
  Tree.leaf ⟨4573,4574,5231,5232⟩ 215
def rootRRRRRRLRL : Tree :=
  Tree.leaf ⟨5073,5074,4731,4732⟩ 214
def rootRRRRRRLRR : Tree :=
  Tree.leaf ⟨6073,6074,4731,4732⟩ 221
def rootRRRRRRRLL : Tree :=
  Tree.leaf ⟨4073,4074,5731,5732⟩ 216
def rootRRRRRRRLR : Tree :=
  Tree.leaf ⟨5573,5574,5231,5232⟩ 218
def rootRRRRRRRRL : Tree :=
  Tree.leaf ⟨5073,5074,5731,5732⟩ 219
def rootRRRRRRRRR : Tree :=
  Tree.leaf ⟨4573,4574,6231,6232⟩ 220
def rootRRRRRR : Tree :=
  Tree.fork ⟨4073,6074,4731,6232⟩ (Tree.fork ⟨4573,6074,4731,5232⟩ (Tree.fork ⟨4573,4574,5231,5232⟩ (rootRRRRRRLLL) (rootRRRRRRLLR)) (Tree.fork ⟨5073,6074,4731,4732⟩ (rootRRRRRRLRL) (rootRRRRRRLRR))) (Tree.fork ⟨4073,5574,5231,6232⟩ (Tree.fork ⟨4073,5574,5231,5732⟩ (rootRRRRRRRLL) (rootRRRRRRRLR)) (Tree.fork ⟨4573,5074,5731,6232⟩ (rootRRRRRRRRL) (rootRRRRRRRRR)))
def rootRRR : Tree :=
  Tree.fork ⟨3655,15966,-1712,6232⟩ (Tree.fork ⟨3655,15966,-1712,598⟩ (Tree.fork ⟨3655,12466,-1712,489⟩ (rootRRRLLL) (rootRRRLLR)) (Tree.fork ⟨12965,15966,-1246,598⟩ (rootRRRLRL) (rootRRRLRR))) (Tree.fork ⟨4073,7459,745,6232⟩ (Tree.fork ⟨4073,7459,745,3604⟩ (rootRRRRLL) (rootRRRRLR)) (Tree.fork ⟨4073,7243,3731,6232⟩ (rootRRRRRL) (rootRRRRRR)))
def root : Tree :=
  Tree.fork ⟨-16466,16466,-7537,7475⟩ (Tree.fork ⟨-16466,-93,-7537,7475⟩ (Tree.fork ⟨-15966,-93,-7537,1712⟩ (rootLLL) (rootLLR)) (Tree.fork ⟨-16466,-155,1711,7475⟩ (rootLRL) (rootLRR))) (Tree.fork ⟨-32,16466,-7475,6961⟩ (Tree.fork ⟨155,16466,-7475,-1711⟩ (rootRLL) (rootRLR)) (Tree.fork ⟨-32,15966,-1712,6961⟩ (rootRRL) (rootRRR)))
def path (i : ℕ) : ℕ :=
  (if i < 205 then (if i < 102 then (if i < 51 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 393 else (if i < 2 then 409 else 473)) else (if i < 4 then 201 else (if i < 5 then 457 else 313))) else (if i < 9 then (if i < 7 then 121 else (if i < 8 then 329 else 105)) else (if i < 10 then 185 else (if i < 11 then 377 else 249)))) else (if i < 18 then (if i < 15 then (if i < 13 then 169 else (if i < 14 then 361 else 233)) else (if i < 16 then 441 else (if i < 17 then 505 else 341))) else (if i < 21 then (if i < 19 then 425 else (if i < 20 then 489 else 323)) else (if i < 23 then (if i < 22 then 135 else 295) else (if i < 24 then 387 else 195))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then 263 else (if i < 27 then 391 else 451)) else (if i < 29 then 355 else (if i < 30 then 327 else 188))) else (if i < 34 then (if i < 32 then 316 else (if i < 33 then 291 else 131)) else (if i < 36 then (if i < 35 then 372 else 156) else (if i < 37 then 460 else 364)))) else (if i < 44 then (if i < 41 then (if i < 39 then 492 else (if i < 40 then 259 else 116)) else (if i < 42 then 436 else (if i < 43 then 204 else 108))) else (if i < 47 then (if i < 45 then 236 else (if i < 46 then 428 else 180)) else (if i < 49 then (if i < 48 then 332 else 396) else (if i < 50 then 300 else 172)))))) else (if i < 76 then (if i < 63 then (if i < 57 then (if i < 54 then (if i < 52 then 504 else (if i < 53 then 308 else 140)) else (if i < 55 then 268 else (if i < 56 then 376 else 248))) else (if i < 60 then (if i < 58 then 488 else (if i < 59 then 440 else 120)) else (if i < 61 then 184 else (if i < 62 then 472 else 216)))) else (if i < 69 then (if i < 66 then (if i < 64 then 496 else (if i < 65 then 408 else 152)) else (if i < 67 then 344 else (if i < 68 then 368 else 112))) else (if i < 72 then (if i < 70 then 360 else (if i < 71 then 456 else 280)) else (if i < 74 then (if i < 73 then 432 else 176) else (if i < 75 then 304 else 200))))) else (if i < 89 then (if i < 82 then (if i < 79 then (if i < 77 then 480 else (if i < 78 then 224 else 448)) else (if i < 80 then 336 else (if i < 81 then 416 else 352))) else (if i < 85 then (if i < 83 then 384 else (if i < 84 then 192 else 160)) else (if i < 87 then (if i < 86 then 256 else 128) else (if i < 88 then 288 else 136)))) else (if i < 95 then (if i < 92 then (if i < 90 then 168 else (if i < 91 then 232 else 328)) else (if i < 93 then 264 else (if i < 94 then 392 else 296))) else (if i < 98 then (if i < 96 then 104 else (if i < 97 then 424 else 137)) else (if i < 100 then (if i < 99 then 265 else 161) else (if i < 101 then 281 else 481))))))) else (if i < 153 then (if i < 127 then (if i < 114 then (if i < 108 then (if i < 105 then (if i < 103 then 417 else (if i < 104 then 289 else 464)) else (if i < 106 then 208 else (if i < 107 then 241 else 433))) else (if i < 111 then (if i < 109 then 225 else (if i < 110 then 353 else 193)) else (if i < 112 then 400 else (if i < 113 then 177 else 305)))) else (if i < 120 then (if i < 117 then (if i < 115 then 449 else (if i < 116 then 321 else 144)) else (if i < 118 then 401 else (if i < 119 then 145 else 385))) else (if i < 123 then (if i < 121 then 129 else (if i < 122 then 337 else 273)) else (if i < 125 then (if i < 124 then 257 else 209) else (if i < 126 then 261 else 389))))) else (if i < 140 then (if i < 133 then (if i < 130 then (if i < 128 then 217 else (if i < 129 then 113 else 465)) else (if i < 131 then 369 else (if i < 132 then 133 else 497))) else (if i < 136 then (if i < 134 then 345 else (if i < 135 then 374 else 230)) else (if i < 138 then (if i < 137 then 422 else 118) else (if i < 139 then 310 else 166)))) else (if i < 146 then (if i < 143 then (if i < 141 then 294 else (if i < 142 then 438 else 182)) else (if i < 144 then 454 else (if i < 145 then 390 else 262))) else (if i < 149 then (if i < 147 then 470 else (if i < 148 then 406 else 278)) else (if i < 151 then (if i < 150 then 198 else 134) else (if i < 152 then 234 else 342)))))) else (if i < 179 then (if i < 166 then (if i < 159 then (if i < 156 then (if i < 154 then 150 else (if i < 155 then 326 else 476)) else (if i < 157 then 500 else (if i < 158 then 380 else 124))) else (if i < 162 then (if i < 160 then 220 else (if i < 161 then 244 else 444)) else (if i < 164 then (if i < 163 then 348 else 284) else (if i < 165 then 419 else 163)))) else (if i < 172 then (if i < 169 then (if i < 167 then 275 else (if i < 168 then 252 else 199)) else (if i < 170 then 483 else (if i < 171 then 179 else 307))) else (if i < 175 then (if i < 173 then 147 else (if i < 174 then 508 else 167)) else (if i < 177 then (if i < 176 then 455 else 435) else (if i < 178 then 115 else 403))))) else (if i < 192 then (if i < 185 then (if i < 182 then (if i < 180 then 339 else (if i < 181 then 271 else 143)) else (if i < 183 then 371 else (if i < 184 then 243 else 467))) else (if i < 188 then (if i < 186 then 211 else (if i < 187 then 399 else 207)) else (if i < 190 then (if i < 189 then 499 else 267) else (if i < 191 then 139 else 335)))) else (if i < 198 then (if i < 195 then (if i < 193 then 331 else (if i < 194 then 395 else 203)) else (if i < 196 then 299 else (if i < 197 then 171 else 427))) else (if i < 201 then (if i < 199 then 459 else (if i < 200 then 107 else 363)) else (if i < 203 then (if i < 202 then 235 else 155) else (if i < 204 then 431 else 287)))))))) else (if i < 307 then (if i < 256 then (if i < 230 then (if i < 217 then (if i < 211 then (if i < 208 then (if i < 206 then 491 else (if i < 207 then 219 else 347)) else (if i < 209 then 411 else (if i < 210 then 159 else 415))) else (if i < 214 then (if i < 212 then 475 else (if i < 213 then 251 else 379)) else (if i < 215 then 191 else (if i < 216 then 319 else 127)))) else (if i < 223 then (if i < 220 then (if i < 218 then 507 else (if i < 219 then 383 else 255)) else (if i < 221 then 511 else (if i < 222 then 447 else 351))) else (if i < 226 then (if i < 224 then 239 else (if i < 225 then 175 else 223)) else (if i < 228 then (if i < 227 then 479 else 367) else (if i < 229 then 495 else 111))))) else (if i < 243 then (if i < 236 then (if i < 233 then (if i < 231 then 463 else (if i < 232 then 246 else 502)) else (if i < 234 then 350 else (if i < 235 then 486 else 286))) else (if i < 239 then (if i < 237 then 222 else (if i < 238 then 478 else 315)) else (if i < 241 then (if i < 240 then 123 else 334) else (if i < 242 then 206 else 158)))) else (if i < 249 then (if i < 246 then (if i < 244 then 414 else (if i < 245 then 446 else 187)) else (if i < 247 then 462 else (if i < 248 then 318 else 190))) else (if i < 252 then (if i < 250 then 382 else (if i < 251 then 443 else 110)) else (if i < 254 then (if i < 253 then 366 else 126) else (if i < 255 then 510 else 238)))))) else (if i < 281 then (if i < 268 then (if i < 262 then (if i < 259 then (if i < 257 then 494 else (if i < 258 then 254 else 430)) else (if i < 260 then 506 else (if i < 261 then 378 else 102))) else (if i < 265 then (if i < 263 then 174 else (if i < 264 then 302 else 398)) else (if i < 266 then 250 else (if i < 267 then 142 else 270)))) else (if i < 274 then (if i < 271 then (if i < 269 then 165 else (if i < 270 then 149 else 213)) else (if i < 272 then 293 else (if i < 273 then 421 else 405))) else (if i < 277 then (if i < 275 then 469 else (if i < 276 then 229 else 309)) else (if i < 279 then (if i < 278 then 117 else 373) else (if i < 280 then 485 else 181))))) else (if i < 294 then (if i < 287 then (if i < 284 then (if i < 282 then 245 else (if i < 283 then 103 else 437)) else (if i < 285 then 501 else (if i < 286 then 109 else 301))) else (if i < 290 then (if i < 288 then 173 else (if i < 289 then 429 else 461)) else (if i < 292 then (if i < 291 then 397 else 197) else (if i < 293 then 357 else 205)))) else (if i < 300 then (if i < 297 then (if i < 295 then 333 else (if i < 296 then 141 else 269)) else (if i < 298 then 453 else (if i < 299 then 325 else 493))) else (if i < 303 then (if i < 301 then 237 else (if i < 302 then 285 else 359)) else (if i < 305 then (if i < 304 then 349 else 413) else (if i < 306 then 157 else 279))))))) else (if i < 358 then (if i < 332 then (if i < 319 then (if i < 313 then (if i < 310 then (if i < 308 then 477 else (if i < 309 then 221 else 317)) else (if i < 311 then 151 else (if i < 312 then 445 else 189))) else (if i < 316 then (if i < 314 then 125 else (if i < 315 then 343 else 253)) else (if i < 317 then 381 else (if i < 318 then 471 else 215)))) else (if i < 325 then (if i < 322 then (if i < 320 then 509 else (if i < 321 then 231 else 183)) else (if i < 323 then 375 else (if i < 324 then 247 else 407))) else (if i < 328 then (if i < 326 then 487 else (if i < 327 then 311 else 439)) else (if i < 330 then (if i < 329 then 119 else 503) else (if i < 331 then 218 else 490))))) else (if i < 345 then (if i < 338 then (if i < 335 then (if i < 333 then 362 else (if i < 334 then 346 else 410)) else (if i < 336 then 106 else (if i < 337 then 298 else 154))) else (if i < 341 then (if i < 339 then 426 else (if i < 340 then 170 else 394)) else (if i < 343 then (if i < 342 then 282 else 458) else (if i < 344 then 138 else 468)))) else (if i < 351 then (if i < 348 then (if i < 346 then 202 else (if i < 347 then 330 else 266)) else (if i < 349 then 306 else (if i < 350 then 466 else 210))) else (if i < 354 then (if i < 352 then 178 else (if i < 353 then 370 else 314)) else (if i < 356 then (if i < 355 then 122 else 434) else (if i < 357 then 114 else 242)))))) else (if i < 384 then (if i < 371 then (if i < 364 then (if i < 361 then (if i < 359 then 498 else (if i < 360 then 186 else 442)) else (if i < 362 then 146 else (if i < 363 then 274 else 338))) else (if i < 367 then (if i < 365 then 340 else (if i < 366 then 354 else 226)) else (if i < 369 then (if i < 368 then 482 else 404) else (if i < 370 then 290 else 162)))) else (if i < 377 then (if i < 374 then (if i < 372 then 418 else (if i < 373 then 484 else 322)) else (if i < 375 then 194 else (if i < 376 then 450 else 356))) else (if i < 380 then (if i < 378 then 130 else (if i < 379 then 386 else 164)) else (if i < 382 then (if i < 381 then 420 else 258) else (if i < 383 then 148 else 452))))) else (if i < 397 then (if i < 390 then (if i < 387 then (if i < 385 then 132 else (if i < 386 then 292 else 228)) else (if i < 388 then 276 else (if i < 389 then 196 else 324))) else (if i < 393 then (if i < 391 then 388 else (if i < 392 then 260 else 227)) else (if i < 395 then (if i < 394 then 297 else 153) else (if i < 396 then 277 else 312)))) else (if i < 403 then (if i < 400 then (if i < 398 then 212 else (if i < 399 then 412 else 240)) else (if i < 401 then 320 else (if i < 402 then 272 else 214))) else (if i < 406 then (if i < 404 then 358 else (if i < 405 then 474 else 303)) else (if i < 408 then (if i < 407 then 423 else 283) else (if i < 409 then 365 else 402)))))))))
def s0 : Cell := (0,1)
def b0 : Box := ⟨-3400,-3399,-14268,-14267⟩
def s1 : Cell := (1,-1)
def b1 : Box := ⟨25914,25915,14010,14011⟩
def s2 : Cell := (1,0)
def b2 : Box := ⟨22515,22516,-258,-257⟩
def s3 : Cell := (1,1)
def b3 : Box := ⟨19116,19117,-14525,-14524⟩

end Coin.Data
end

/- Component PennyGeometry -/
section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Coin.Data
open Tree

theorem covered : covers root path = true := by decide
theorem enclosed : valid pt root = true := by decide
theorem framed : root.box.sub frame = true := by decide

theorem ok0 : within pt mark root = true := by decide
theorem ok1 : cross pt mark s0 b0 root root = true := by decide
theorem ok2 : cross pt mark s1 b1 root root = true := by decide
theorem ok3 : cross pt mark s2 b2 root root = true := by decide
theorem ok4 : cross pt mark s3 b3 root root = true := by decide

theorem separated : Safe pt mark := by
  have lab := Tree.covered covered
  apply reduce_shifts
  · intro i hi
    exact Box.sub_sound framed (valid_spec enclosed (lab i hi))
  intro z hz i j hi hj
  have pi := lab i hi
  have pj := lab j hj
  simp only [near,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact within_spec enclosed pi pj ok0
  · exact cross_spec (by decide : b0.fits (step s0) = true) enclosed enclosed pi pj ok1
  · exact cross_spec (by decide : b1.fits (step s1) = true) enclosed enclosed pi pj ok2
  · exact cross_spec (by decide : b2.fits (step s2) = true) enclosed enclosed pi pj ok3
  · exact cross_spec (by decide : b3.fits (step s3) = true) enclosed enclosed pi pj ok4

#print axioms separated
end Coin.Data

end

/- Component PennyCap -/
section

/- A graph certificate eliminates a clique at cost one or splits on a
   vertex. The graph need not be symmetric or complete for this proof. -/
namespace Coin

abbrev Graph := ℕ → ℕ
def Stable (G : Graph) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (G i).testBit j = false
def Active (a : ℕ) (s : Finset ℕ) : Prop := ∀ i ∈ s, a.testBit i = true

theorem Stable.subset {G : Graph} {s t : Finset ℕ} (h : Stable G s)
    (ht : t ⊆ s) : Stable G t :=
  fun i hi j hj => h i (ht hi) j (ht hj)

def clearBits (a b : ℕ) : ℕ := a ^^^ (a &&& b)

theorem clearBits_mem {a b i : ℕ} (ha : a.testBit i = true)
    (hb : b.testBit i = false) : (clearBits a b).testBit i = true := by
  rw [clearBits,Nat.testBit_xor,Nat.testBit_and,ha,hb]
  rfl

def encode : List ℕ → ℕ
  | [] => 0
  | i::xs => 2^i ||| encode xs

theorem encode_mem (i : ℕ) (xs : List ℕ) : (encode xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons j xs ih =>
    rw [encode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ih,List.mem_cons,eq_comm (a:=j)]

def clique (G : Graph) (xs : List ℕ) : Bool :=
  xs.all fun i => xs.all fun j => decide (i = j) || (G i).testBit j

theorem clique_le {G : Graph} {s : Finset ℕ} {xs : List ℕ}
    (hs : Stable G s) (h : clique G xs = true) :
    (s.filter fun i => i ∈ xs).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨hi,ui⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,uj⟩ := Finset.mem_filter.mp hj
  have e := List.all_eq_true.mp (List.all_eq_true.mp h i ui) j uj
  rcases (Bool.or_eq_true _ _).mp e with e|e
  · exact of_decide_eq_true e
  · by_contra hn
    simp [hs i hi j hj hn] at e

inductive Cert where
  | stop
  | take : List ℕ → Cert → Cert
  | split : ℕ → Cert → Cert → Cert

def Cert.check (G : Graph) (a k : ℕ) : Cert → Bool
  | stop => decide (a = 0)
  | take c t => decide (0 < k) && clique G c &&
      check G (clearBits a (encode c)) (k-1) t
  | split i u v => decide (0 < k) && check G (clearBits a (2^i)) k u &&
      check G (clearBits a (G i)) (k-1) v

theorem Cert.sound {G : Graph} {a k : ℕ} {c : Cert} {s : Finset ℕ}
    (h : c.check G a k = true) (hs : Stable G s) (ha : Active a s) : s.card ≤ k := by
  induction c generalizing a k s with
  | stop =>
    simp only [check,decide_eq_true_eq] at h
    have hz : s = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      have hh := ha i hi
      simp only [h,Nat.zero_testBit,Bool.false_eq_true] at hh
    simp [hz]
  | take c t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    let u := s.filter (fun i => i ∈ c)
    have hu : u.card ≤ 1 := clique_le hs h.1.2
    have hv : Active (clearBits a (encode c)) (s \ u) := by
      intro i hi
      obtain ⟨his,hno⟩ := Finset.mem_sdiff.mp hi
      refine clearBits_mem (ha i his) (Bool.not_eq_true _ ▸ ?_)
      exact fun he => hno (Finset.mem_filter.mpr ⟨his,(encode_mem i c).mp he⟩)
    have ht := ih h.2 (hs.subset (Finset.sdiff_subset _ _)) hv
    have eq := Finset.card_sdiff_add_card_eq_card (show u ⊆ s from Finset.filter_subset _ _)
    omega
  | split i u v hn hy =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hi : i ∈ s
    · have he : Active (clearBits a (G i)) (s.erase i) := by
        intro j hj
        obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
        exact clearBits_mem (ha j hjs) (hs i hi j hjs hne.symm)
      have ht := hy h.2 (hs.subset (Finset.erase_subset _ _)) he
      have eq := Finset.card_erase_add_one hi
      omega
    · apply hn h.1.2 hs
      intro j hj
      apply clearBits_mem (ha j hj)
      rw [← Bool.not_eq_true,Nat.testBit_two_pow]
      exact fun h => hi (h.symm ▸ hj)

theorem Cert.bound {G : Graph} {n k : ℕ} {c : Cert} {s : Finset ℕ}
    (h : c.check G (2^n-1) k = true) (hs : Stable G s) (ha : ∀ i ∈ s, i < n) :
    s.card ≤ k := by
  apply Cert.sound h hs
  intro i hi
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (ha i hi)

end Coin
end

/- Component PennyBlock -/
section

namespace Coin

def Free (T : Table) (A : Finset Site) : Prop :=
  ∀ s ∈ A, ∀ t ∈ A, s ≠ t → 1 < dist (realSite T s) (realSite T t)

theorem dist_self (x : Plane) : dist x x = 0 := by
  simp [dist,sqDist]

theorem Free.no_unit {T : Table} {A : Finset Site} (h : Free T A)
    {s t : Site} (hs : s ∈ A) (ht : t ∈ A) (hu : dist (realSite T s) (realSite T t) = 1) :
    False := by
  by_cases e : s = t
  · rw [e,dist_self] at hu
    exact zero_ne_one hu
  · exact (h s hs t ht e).ne hu.symm

inductive Token where
  | inner : ℕ → Token
  | port : ℕ → Cell → ℕ → Token
  deriving DecidableEq

namespace Token
def loc : Token → Site
  | inner i => (0,i)
  | port i d _ => (d,i)

def forbids (w : Token) : Token → Bool
  | inner _ => false
  | port _ _ l => decide (w.loc = (0,l))

def eligible (A : Finset Site) (z : Cell) (v : Token) : Prop :=
  push z v.loc ∈ A ∧ match v with
    | inner _ => True
    | port _ _ l => (z,l) ∉ A

theorem cannot_forbid {A : Finset Site} {z : Cell} {v w : Token}
    (hv : eligible A z v) (hw : eligible A z w) (h : forbids w v = true) : False := by
  cases v with
  | inner => simp [forbids] at h
  | port i d l =>
    have e : w.loc = (0,l) := of_decide_eq_true h
    have hh := hw.1
    rw [e,push] at hh
    simp only [add_zero] at hh
    exact hv.2 hh

def conflict (T : Table) (v w : Token) : Bool :=
  forbids w v || forbids v w || isUnit (pos T v.loc) (pos T w.loc)

theorem compatible {T : Table} {A : Finset Site} (h : Free T A)
    {z : Cell} {v w : Token} (hv : eligible A z v) (hw : eligible A z w) :
    conflict T v w = false := by
  rw [← Bool.not_eq_true]
  intro e
  simp only [conflict,Bool.or_eq_true] at e
  rcases e with (e|e)|e
  · exact cannot_forbid hv hw e
  · exact cannot_forbid hw hv e
  · exact h.no_unit hv.1 hw.1 (unit_push T z v.loc w.loc e)

end Token

structure Block where
  n : ℕ
  cap : ℕ
  item : ℕ → Token
  adj : Graph
  cert : Cert

namespace Block

def graphOK (T : Table) (b : Block) : Bool :=
  (List.range b.n).all fun i => (List.range b.n).all fun j =>
    decide (i = j) || !(b.adj i).testBit j || Token.conflict T (b.item i) (b.item j)

def valid (T : Table) (b : Block) : Bool :=
  b.graphOK T && b.cert.check b.adj (2^b.n-1) b.cap

noncomputable def eligibleIndices (b : Block) (A : Finset Site) (z : Cell) : Finset ℕ := by
  classical
  exact (Finset.range b.n).filter fun i => (b.item i).eligible A z

theorem mem_indices {b : Block} {A : Finset Site} {z : Cell} {i : ℕ} :
    i ∈ b.eligibleIndices A z ↔ i < b.n ∧ (b.item i).eligible A z := by
  classical
  rw [eligibleIndices,Finset.mem_filter,Finset.mem_range]

noncomputable def charges (b : Block) (A : Finset Site) (z : Cell) : Finset Site :=
  (b.eligibleIndices A z).image fun i => push z (b.item i).loc

theorem charge {b : Block} {A : Finset Site} {z : Cell} {i : ℕ}
    (h : i < b.n) (he : (b.item i).eligible A z) :
    push z (b.item i).loc ∈ b.charges A z :=
  Finset.mem_image.mpr ⟨i,mem_indices.mpr ⟨h,he⟩,rfl⟩

theorem bound {T : Table} {b : Block} {A : Finset Site} (z : Cell)
    (hb : b.valid T = true) (h : Free T A) :
    (b.charges A z).card ≤ b.cap := by
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp hb
  apply Finset.card_image_le.trans
  apply Cert.bound h₂ _ (fun i hi => (mem_indices.mp hi).1)
  intro i hi j hj hn
  obtain ⟨hi,fi⟩ := mem_indices.mp hi
  obtain ⟨hj,fj⟩ := mem_indices.mp hj
  have he := List.all_eq_true.mp (List.all_eq_true.mp h₁ i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp [hn,Token.compatible h fi fj] at he
  exact he

end Block

abbrev Layout := ℕ → Block
def layoutOK (T : Table) (L : Layout) : Bool :=
  (List.range 12).all fun i => (L i).valid T

noncomputable def inCell (L : Layout) (A : Finset Site) (z : Cell) : Finset Site :=
  (Finset.range 12).biUnion fun i => (L i).charges A z

def budget (L : Layout) : ℕ := ((List.range 12).map fun i => (L i).cap).sum

theorem cell_bound {T : Table} {L : Layout} {A : Finset Site} (z : Cell)
    (hb : layoutOK T L = true) (h : Free T A) : (inCell L A z).card ≤ budget L := by
  apply Finset.card_biUnion_le.trans
  have e : budget L = ∑ i ∈ Finset.range 12, (L i).cap := by
    unfold budget
    have hx : (List.range 12).toFinset = Finset.range 12 := by ext; simp
    rw [← List.sum_toFinset _ (List.nodup_range 12), hx]
  rw [e]
  apply Finset.sum_le_sum
  intro i hi
  exact Block.bound z (List.all_eq_true.mp hb i (List.mem_range.mpr (Finset.mem_range.mp hi))) h

end Coin
end

/- Component PennyPieces -/
section

/- Generated from the integer cell data. -/
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Coin.Data

def t0 (i : ℕ) : Token := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 0 else Token.inner 1) else (if i < 3 then Token.inner 2 else Token.inner 3)) else (if i < 6 then (if i < 5 then Token.inner 4 else Token.inner 5) else (if i < 7 then Token.inner 6 else Token.inner 7))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 8 else Token.inner 9) else (if i < 11 then Token.inner 10 else Token.inner 11)) else (if i < 14 then (if i < 13 then Token.inner 12 else Token.inner 13) else (if i < 15 then Token.inner 14 else (if i < 16 then Token.inner 15 else Token.inner 16))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then Token.inner 17 else Token.inner 18) else (if i < 20 then Token.inner 19 else Token.inner 20)) else (if i < 23 then (if i < 22 then Token.inner 21 else Token.inner 22) else (if i < 24 then Token.inner 23 else Token.inner 24))) else (if i < 29 then (if i < 27 then (if i < 26 then Token.inner 25 else Token.inner 26) else (if i < 28 then Token.inner 27 else Token.inner 28)) else (if i < 31 then (if i < 30 then Token.inner 29 else Token.port 392 (0,0) 29) else (if i < 32 then Token.port 393 (0,0) 23 else (if i < 33 then Token.port 394 (0,0) 0 else Token.port 395 (0,0) 17))))))
def g0 (i : ℕ) : ℕ := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967323 else 4294967351) else (if i < 3 then 4294967398 else 409)) else (if i < 6 then (if i < 5 then 827 else 1654) else (if i < 7 then 8589937764 else 12680))) else (if i < 12 then (if i < 10 then (if i < 9 then 25496 else 50992) else (if i < 11 then 101984 else 8590134336)) else (if i < 14 then (if i < 13 then 2147758208 else 815488) else (if i < 15 then 1630976 else (if i < 16 then 3261952 else 6523904))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then 8594327552 else 2156670976) else (if i < 20 then 27025408 else 54050816)) else (if i < 23 then (if i < 22 then 108101632 else 73596928) else (if i < 24 then 2307653632 else 462946304))) else (if i < 29 then (if i < 27 then (if i < 26 then 925892608 else 643825664) else (if i < 28 then 1501560832 else 2063597568)) else (if i < 31 then (if i < 30 then 1979711488 else 2013265920) else (if i < 32 then 2156138496 else (if i < 33 then 4294967303 else 8590067776))))))
def c0 : Cert := (Cert.split 4 (Cert.split 10 (Cert.split 13 (Cert.split 20 (Cert.split 16 (Cert.split 23 (Cert.take [12,18,31] (Cert.take [3,7,8] (Cert.take [0,1,32] (Cert.take [2,5,6] (Cert.take [9,14,15] (Cert.take [19,24] (Cert.take [11,17,33] (Cert.take [21,22,26] (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop)))))))))) (Cert.take [7,12] (Cert.take [28,29,30] (Cert.take [21,25,26] (Cert.take [17,22] (Cert.take [6,11,33] (Cert.take [9,14,15] (Cert.take [3,8] (Cert.take [0,1,32] (Cert.take [2,5] Cert.stop)))))))))) (Cert.take [6,33] (Cert.take [25,26,29] (Cert.take [27,28,30] (Cert.take [19,23,24] (Cert.take [8,9,14] (Cert.take [1,2,5] (Cert.take [0,32] (Cert.take [3,7] (Cert.take [12,18,31] Cert.stop)))))))))) (Cert.split 5 (Cert.take [8,9] (Cert.split 3 (Cert.take [7,12] (Cert.take [0,1,32] (Cert.take [2,6] (Cert.take [18,23,31] (Cert.take [27,28,30] (Cert.take [26,29] (Cert.take [16,17,22] (Cert.take [11,33] Cert.stop)))))))) (Cert.take [1,2,32] (Cert.take [6,11,33] (Cert.take [12,18,31] (Cert.take [23,27] (Cert.take [16,17,22] (Cert.take [26,29] (Cert.take [28,30] Cert.stop))))))))) (Cert.take [0,32] (Cert.take [3,7,8] (Cert.take [12,18,31] (Cert.take [23,27] (Cert.take [28,29,30] (Cert.take [22,26] (Cert.take [11,16,17] (Cert.take [33] Cert.stop)))))))))) (Cert.take [0,3] (Cert.take [23,31] (Cert.take [1,2,32] (Cert.split 5 (Cert.take [9,15] (Cert.take [6,11,33] (Cert.take [16,17,22] (Cert.split 25 (Cert.split 21 (Cert.take [20,24] (Cert.take [26,29] (Cert.take [27,28,30] Cert.stop))) (Cert.take [24,27,28] (Cert.take [29,30] Cert.stop))) (Cert.take [27,30] Cert.stop))))) (Cert.take [11,17,33] (Cert.split 21 (Cert.split 16 (Cert.take [15,20] (Cert.take [22,26] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))) (Cert.take [20,24,25] (Cert.take [26,29] (Cert.take [27,28,30] Cert.stop)))) (Cert.take [24,27,28] (Cert.take [29,30] Cert.stop))))))))) (Cert.take [17,33] (Cert.take [1,2,32] (Cert.take [0,3] (Cert.take [21,22,26] (Cert.split 13 (Cert.split 7 (Cert.take [8,14] (Cert.take [12,18,31] (Cert.split 24 (Cert.split 19 (Cert.take [20,25] (Cert.take [23,27] (Cert.take [28,29,30] Cert.stop))) (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop))) (Cert.take [29,30] Cert.stop)))) (Cert.take [14,19,20] (Cert.take [18,23,31] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop)))) (Cert.take [23,31] (Cert.take [20,24,25] (Cert.take [27,28,30] (Cert.take [29] Cert.stop)))))))))) (Cert.take [2,32] (Cert.take [7,12,13] (Cert.take [18,23,31] (Cert.split 16 (Cert.split 20 (Cert.split 14 (Cert.take [19,24] (Cert.take [27,28,30] (Cert.take [25,26,29] (Cert.split 21 (Cert.take [10,15] (Cert.take [17,22] (Cert.take [6,11,33] Cert.stop))) (Cert.take [6,10,11] (Cert.take [17,33] Cert.stop)))))) (Cert.take [6,10,11] (Cert.take [17,33] (Cert.take [21,22,26] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))))) (Cert.take [6,10,11] (Cert.take [17,33] (Cert.take [22,26] (Cert.take [27,28,30] (Cert.take [29] Cert.stop)))))) (Cert.take [6,33] (Cert.take [14,19,20] (Cert.take [25,26,29] (Cert.take [24,27,28] (Cert.take [30] Cert.stop))))))))))
def block0 : Block := ⟨34,10,t0,g0,c0⟩
def t1 (i : ℕ) : Token := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 30 else Token.inner 31) else (if i < 3 then Token.inner 32 else Token.inner 33)) else (if i < 6 then (if i < 5 then Token.inner 34 else Token.inner 35) else (if i < 7 then Token.inner 36 else Token.inner 37))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 38 else Token.inner 39) else (if i < 11 then Token.inner 40 else Token.inner 41)) else (if i < 14 then (if i < 13 then Token.inner 42 else Token.inner 43) else (if i < 15 then Token.inner 44 else (if i < 16 then Token.inner 45 else Token.inner 46))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then Token.inner 47 else Token.inner 48) else (if i < 20 then Token.inner 49 else Token.inner 50)) else (if i < 23 then (if i < 22 then Token.inner 51 else Token.inner 52) else (if i < 24 then Token.inner 53 else Token.inner 54))) else (if i < 29 then (if i < 27 then (if i < 26 then Token.inner 55 else Token.inner 56) else (if i < 28 then Token.inner 57 else Token.inner 58)) else (if i < 31 then (if i < 30 then Token.inner 59 else Token.port 396 (0,0) 59) else (if i < 32 then Token.port 397 (0,0) 52 else (if i < 33 then Token.port 398 (0,0) 34 else Token.port 393 (0,0) 33))))))
def g1 (i : ℕ) : ℕ := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967491 else 391) else (if i < 3 then 782 else 8589935116)) else (if i < 6 then (if i < 5 then 4294970416 else 4294973552) else (if i < 7 then 4294979809 else 25027))) else (if i < 12 then (if i < 10 then (if i < 9 then 50054 else 8589968140) else (if i < 11 then 2147552272 else 203824)) else (if i < 14 then (if i < 13 then 407648 else 815296) else (if i < 15 then 1630592 else (if i < 16 then 8593130240 else 2151877632))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then 13047808 else 26095616) else (if i < 20 then 52191232 else 104382464)) else (if i < 23 then (if i < 22 then 8660221952 else 2160263168) else (if i < 24 then 163971072 else 462159872))) else (if i < 29 then (if i < 27 then (if i < 26 then 924319744 else 640679936) else (if i < 28 then 1501560832 else 2063597568)) else (if i < 31 then (if i < 30 then 1979711488 else 2013265920) else (if i < 32 then 2151744512 else (if i < 33 then 4294967409 else 8592065032))))))
def c1 : Cert := (Cert.split 6 (Cert.split 8 (Cert.split 11 (Cert.split 18 (Cert.split 20 (Cert.split 24 (Cert.split 7 (Cert.split 0 (Cert.take [1,2] (Cert.take [3,9,33] (Cert.take [4,5,32] (Cert.take [10,16,31] (Cert.take [17,22,23] (Cert.take [12,13] (Cert.take [27,28,30] (Cert.take [25,26,29] (Cert.take [14,19] (Cert.take [15,21] Cert.stop)))))))))) (Cert.take [2,3,9] (Cert.take [15,21,33] (Cert.take [13,14,19] (Cert.take [25,26,29] (Cert.take [27,28,30] (Cert.take [17,22,23] (Cert.take [5,12] (Cert.take [4,10] (Cert.take [16,31] Cert.stop)))))))))) (Cert.take [19,25] (Cert.take [2,3,9] (Cert.take [15,21,33] (Cert.take [26,29] (Cert.take [27,28,30] (Cert.take [17,22,23] (Cert.take [5,12] (Cert.take [4,32] (Cert.take [10,16,31] Cert.stop)))))))))) (Cert.take [29,30] (Cert.take [21,26] (Cert.split 7 (Cert.split 0 (Cert.take [1,2] (Cert.take [3,9,33] (Cert.take [14,15] (Cert.take [12,13] (Cert.take [4,5,32] (Cert.take [10,16,31] (Cert.take [17,22] Cert.stop))))))) (Cert.take [2,3,9] (Cert.take [15,33] (Cert.take [13,14] (Cert.split 5 (Cert.take [4,10] (Cert.take [12,17] (Cert.take [16,22,31] Cert.stop))) (Cert.take [10,16,31] (Cert.take [17,22] Cert.stop))))))) (Cert.take [2,3,9] (Cert.take [15,33] (Cert.take [4,5,32] (Cert.take [12,17] (Cert.take [10,16,31] (Cert.take [22] Cert.stop)))))))))) (Cert.take [28,29,30] (Cert.take [23,24,27] (Cert.take [3,9,33] (Cert.take [1,2] (Cert.split 7 (Cert.take [0,32] (Cert.take [12,13] (Cert.take [4,5] (Cert.take [10,16,31] (Cert.take [17,22] Cert.stop))))) (Cert.take [4,5,32] (Cert.take [12,17] (Cert.take [10,16,31] (Cert.take [22] Cert.stop)))))))))) (Cert.take [4,5,32] (Cert.take [0,1,7] (Cert.take [2,3,9] (Cert.take [10,16,31] (Cert.take [22] (Cert.take [14,15,20] (Cert.take [21,33] (Cert.take [25,26,29] (Cert.take [27,28,30] Cert.stop)))))))))) (Cert.take [22,31] (Cert.take [0,32] (Cert.split 2 (Cert.take [1,7] (Cert.take [3,9,33] (Cert.split 19 (Cert.split 14 (Cert.take [13,18] (Cert.take [15,20,21] (Cert.take [23,24,27] (Cert.take [25,26,29] (Cert.take [28,30] Cert.stop))))) (Cert.take [21,26] (Cert.take [18,23,24] (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop))))) (Cert.take [15,21] (Cert.take [23,27] (Cert.take [26,29] (Cert.take [28,30] Cert.stop))))))) (Cert.take [7,13,14] (Cert.take [15,21,33] (Cert.split 24 (Cert.split 18 (Cert.take [23,27] (Cert.take [19,20,25] (Cert.take [26,29] (Cert.take [28,30] Cert.stop)))) (Cert.take [20,25,26] (Cert.take [27,28,30] (Cert.take [29] Cert.stop)))) (Cert.take [20,26] (Cert.take [29,30] Cert.stop))))))))) (Cert.take [0,32] (Cert.take [3,33] (Cert.take [20,21,26] (Cert.split 11 (Cert.split 4 (Cert.take [5,12] (Cert.take [10,16,31] (Cert.take [13,18,19] (Cert.take [17,22,23] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))))) (Cert.take [16,22,31] (Cert.split 18 (Cert.split 12 (Cert.take [13,19] (Cert.take [17,23] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))) (Cert.take [19,24,25] (Cert.take [23,27] (Cert.take [28,29,30] Cert.stop)))) (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop))))) (Cert.take [22,31] (Cert.take [13,18,19] (Cert.take [23,24,27] (Cert.take [25,28,29] (Cert.take [30] Cert.stop)))))))))) (Cert.take [1,2,8] (Cert.take [3,9,33] (Cert.take [4,10,11] (Cert.take [16,22,31] (Cert.take [17,18,23] (Cert.split 20 (Cert.split 15 (Cert.take [14,19] (Cert.take [21,26] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))) (Cert.take [19,24,25] (Cert.take [26,29] (Cert.take [27,28,30] Cert.stop)))) (Cert.take [24,27,28] (Cert.take [29,30] Cert.stop)))))))))
def block1 : Block := ⟨34,10,t1,g1,c1⟩
def t2 (i : ℕ) : Token := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then Token.inner 60 else Token.inner 61) else (if i < 3 then Token.inner 62 else (if i < 4 then Token.inner 63 else Token.inner 64))) else (if i < 7 then (if i < 6 then Token.inner 65 else Token.inner 66) else (if i < 8 then Token.inner 67 else (if i < 9 then Token.inner 68 else Token.inner 69)))) else (if i < 15 then (if i < 12 then (if i < 11 then Token.inner 70 else Token.inner 71) else (if i < 13 then Token.inner 72 else (if i < 14 then Token.inner 73 else Token.inner 74))) else (if i < 17 then (if i < 16 then Token.inner 75 else Token.inner 76) else (if i < 18 then Token.inner 77 else (if i < 19 then Token.inner 78 else Token.inner 79))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then Token.inner 80 else Token.inner 81) else (if i < 23 then Token.inner 82 else (if i < 24 then Token.inner 83 else Token.inner 84))) else (if i < 27 then (if i < 26 then Token.inner 85 else Token.inner 86) else (if i < 28 then Token.inner 87 else (if i < 29 then Token.inner 88 else Token.inner 89)))) else (if i < 35 then (if i < 32 then (if i < 31 then Token.inner 90 else Token.inner 91) else (if i < 33 then Token.inner 92 else (if i < 34 then Token.inner 93 else Token.inner 94))) else (if i < 37 then (if i < 36 then Token.inner 95 else Token.inner 96) else (if i < 38 then Token.port 396 (0,0) 60 else (if i < 39 then Token.port 399 (0,0) 74 else Token.port 400 (0,0) 86))))))
def g2 (i : ℕ) : ℕ := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 137438953523 else 103) else (if i < 3 then 206 else (if i < 4 then 274877907340 else 137438955057))) else (if i < 7 then (if i < 6 then 3187 else 6374) else (if i < 8 then 12748 else (if i < 9 then 274877931912 else 138512696848)))) else (if i < 15 then (if i < 12 then (if i < 11 then 36400 else 105568) else (if i < 13 then 211136 else (if i < 14 then 422272 else 274878718208))) else (if i < 17 then (if i < 16 then 1149952 else 3381248) else (if i < 18 then 6762496 else (if i < 19 then 13524992 else 549765005312))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then 154238976 else 57868288) else (if i < 23 then 115736576 else (if i < 24 then 549836292096 else 187695104))) else (if i < 27 then (if i < 26 then 123731968 else 549869060096) else (if i < 28 then 6594494464 else (if i < 29 then 32480690176 else 129385889792)))) else (if i < 35 then (if i < 32 then (if i < 31 then 241591910912 else 15435038720) else (if i < 33 then 6845104128 else (if i < 34 then 28722593792 else 26575110144))) else (if i < 37 then (if i < 36 then 104689827840 else 104689827840) else (if i < 38 then 138512695825 else (if i < 39 then 274877923592 else 549831835648))))))
def c2 : Cert := (Cert.split 5 (Cert.split 7 (Cert.split 16 (Cert.split 18 (Cert.split 21 (Cert.split 4 (Cert.split 1 (Cert.take [0,37] (Cert.split 3 (Cert.take [2,6] (Cert.take [8,14,38] (Cert.take [12,13,17] (Cert.take [10,11,15] (Cert.take [9,30] (Cert.take [19,23,39] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))))) (Cert.take [6,11,12] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [24,25] (Cert.split 13 (Cert.take [14,19] (Cert.take [17,22] (Cert.take [23,26,39] Cert.stop))) (Cert.take [19,23,39] (Cert.take [22,26] Cert.stop))))))))) (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [13,17] (Cert.take [14,19] (Cert.take [23,39] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [3,8,38] (Cert.take [9,30,37] (Cert.take [10,11,15] (Cert.take [12,13,17] (Cert.take [14,19] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [23,39] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop)))))))))))) (Cert.take [1,2,6] (Cert.take [3,8,38] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] (Cert.take [20,24,27] (Cert.take [11,15] (Cert.take [12,13,17] (Cert.take [14,19] (Cert.take [22,25,26] (Cert.take [23,39] Cert.stop)))))))))))) (Cert.take [10,11,15] (Cert.take [23,26,39] (Cert.take [14,19] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] (Cert.take [9,30,37] (Cert.take [0,4] (Cert.take [1,2,6] (Cert.take [12,13] (Cert.take [3,8,38] Cert.stop)))))))))))) (Cert.take [26,39] (Cert.take [3,8,38] (Cert.take [1,2,6] (Cert.take [11,12] (Cert.take [0,4,37] (Cert.take [21,24,25] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))) (Cert.take [20,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [1,2,6] (Cert.take [0,4,37] (Cert.take [9,10] (Cert.take [3,8,38] (Cert.take [13,14,18] (Cert.take [19,23,39] (Cert.take [22,25,26] (Cert.take [24,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [0,1] (Cert.take [14,38] (Cert.split 21 (Cert.split 22 (Cert.split 16 (Cert.take [17,18] (Cert.take [10,11,15] (Cert.take [4,9,37] (Cert.take [19,23,39] (Cert.take [25,26] (Cert.take [20,24,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop))))))))) (Cert.take [4,9,10] (Cert.take [30,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [24,25] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))))))) (Cert.take [19,39] (Cert.take [20,24,27] (Cert.take [11,15,16] (Cert.take [4,9,10] (Cert.take [30,37] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))) (Cert.take [10,11,15] (Cert.take [4,9,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] (Cert.take [30] Cert.stop)))))))))))) (Cert.take [2,3,7] (Cert.take [9,30,37] (Cert.take [15,16,20] (Cert.take [12,13,17] (Cert.take [8,14,38] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [21,24,25] (Cert.split 23 (Cert.split 18 (Cert.take [19,39] (Cert.take [22,26] Cert.stop)) (Cert.take [26,39] Cert.stop)) Cert.stop)))))))))))
def block2 : Block := ⟨40,12,t2,g2,c2⟩
def t3 (i : ℕ) : Token := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then Token.inner 97 else Token.inner 98) else (if i < 3 then Token.inner 99 else (if i < 4 then Token.inner 100 else Token.inner 101))) else (if i < 7 then (if i < 6 then Token.inner 102 else Token.inner 103) else (if i < 8 then Token.inner 104 else (if i < 9 then Token.inner 105 else Token.inner 106)))) else (if i < 15 then (if i < 12 then (if i < 11 then Token.inner 107 else Token.inner 108) else (if i < 13 then Token.inner 109 else (if i < 14 then Token.inner 110 else Token.inner 111))) else (if i < 17 then (if i < 16 then Token.inner 112 else Token.inner 113) else (if i < 18 then Token.inner 114 else (if i < 19 then Token.inner 115 else Token.inner 116))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then Token.inner 117 else Token.inner 118) else (if i < 23 then Token.inner 119 else (if i < 24 then Token.inner 120 else Token.inner 121))) else (if i < 27 then (if i < 26 then Token.inner 122 else Token.inner 123) else (if i < 28 then Token.inner 124 else (if i < 29 then Token.inner 125 else Token.inner 126)))) else (if i < 35 then (if i < 32 then (if i < 31 then Token.inner 127 else Token.inner 128) else (if i < 33 then Token.inner 129 else (if i < 34 then Token.inner 130 else Token.inner 131))) else (if i < 37 then (if i < 36 then Token.inner 132 else Token.inner 133) else (if i < 38 then Token.port 394 (0,0) 97 else (if i < 39 then Token.port 399 (0,0) 105 else Token.port 401 (0,0) 123))))))
def g3 (i : ℕ) : ℕ := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 137438953499 else 55) else (if i < 3 then 274877907046 else (if i < 4 then 137438955033 else 3131))) else (if i < 7 then (if i < 6 then 6262 else 274877919460) else (if i < 8 then 274877931968 else (if i < 9 then 274877923712 else 138512696840)))) else (if i < 15 then (if i < 12 then (if i < 11 then 36376 else 105520) else (if i < 13 then 211040 else (if i < 14 then 422080 else 811392))) else (if i < 17 then (if i < 16 then 1149952 else 3381248) else (if i < 18 then 6762496 else (if i < 19 then 13524992 else 549765005312))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then 154238976 else 57868288) else (if i < 23 then 115736576 else (if i < 24 then 549836292096 else 187695104))) else (if i < 27 then (if i < 26 then 123731968 else 549869060096) else (if i < 28 then 6594494464 else (if i < 29 then 32480690176 else 129385889792)))) else (if i < 35 then (if i < 32 then (if i < 31 then 241591910912 else 15435038720) else (if i < 33 then 6845104128 else (if i < 34 then 28722593792 else 26575110144))) else (if i < 37 then (if i < 36 then 104689827840 else 104689827840) else (if i < 38 then 138512695817 else (if i < 39 then 274877907396 else 549831835648))))))
def c3 : Cert := (Cert.split 4 (Cert.split 6 (Cert.split 16 (Cert.split 18 (Cert.split 21 (Cert.split 3 (Cert.split 1 (Cert.take [0,37] (Cert.split 5 (Cert.take [2,38] (Cert.take [7,8,14] (Cert.take [12,13,17] (Cert.take [10,11,15] (Cert.take [9,30] (Cert.take [19,23,39] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))))) (Cert.take [7,8,38] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [24,25] (Cert.split 13 (Cert.take [14,19] (Cert.take [17,22] (Cert.take [23,26,39] Cert.stop))) (Cert.take [19,23,39] (Cert.take [22,26] Cert.stop))))))))) (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [13,17] (Cert.take [14,19] (Cert.take [23,39] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [9,30,37] (Cert.take [10,11,15] (Cert.take [12,13,17] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [19,23,39] (Cert.take [7,8,14] (Cert.take [38] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop)))))))))))) (Cert.take [1,2,5] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] (Cert.take [20,24,27] (Cert.take [11,15] (Cert.take [12,13,17] (Cert.take [22,25,26] (Cert.take [19,23,39] (Cert.take [7,8,14] (Cert.take [38] Cert.stop)))))))))))) (Cert.take [10,11,15] (Cert.take [23,26,39] (Cert.take [14,19] (Cert.take [7,8,38] (Cert.take [12,13] (Cert.take [1,2,5] (Cert.take [0,3,37] (Cert.take [9,30] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop)))))))))))) (Cert.take [26,39] (Cert.take [7,8,38] (Cert.take [1,2,5] (Cert.take [11,12] (Cert.take [0,3,37] (Cert.take [21,24,25] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))) (Cert.take [20,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [1,2,5] (Cert.take [0,3,37] (Cert.take [9,10] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] (Cert.take [24,27] (Cert.take [22,25,26] (Cert.take [7,8,38] (Cert.take [13,14,18] (Cert.take [19,23,39] Cert.stop)))))))))))) (Cert.take [0,1] (Cert.take [8,14] (Cert.split 21 (Cert.split 22 (Cert.split 16 (Cert.take [17,18] (Cert.take [10,11,15] (Cert.take [3,9,37] (Cert.take [19,23,39] (Cert.take [25,26] (Cert.take [20,24,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop))))))))) (Cert.take [3,9,10] (Cert.take [30,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [24,25] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))))))) (Cert.take [19,39] (Cert.take [20,24,27] (Cert.take [11,15,16] (Cert.take [3,9,10] (Cert.take [30,37] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))) (Cert.take [10,11,15] (Cert.take [3,9,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] (Cert.take [30] Cert.stop)))))))))))) (Cert.take [2,6,38] (Cert.take [7,8,14] (Cert.take [9,30,37] (Cert.take [15,16,20] (Cert.take [12,13,17] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [21,24,25] (Cert.split 23 (Cert.split 18 (Cert.take [19,39] (Cert.take [22,26] Cert.stop)) (Cert.take [26,39] Cert.stop)) Cert.stop)))))))))))
def block3 : Block := ⟨40,12,t3,g3,c3⟩
def t4 (i : ℕ) : Token := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 134 else Token.inner 135) else (if i < 3 then Token.inner 136 else Token.inner 137)) else (if i < 6 then (if i < 5 then Token.inner 138 else Token.inner 139) else (if i < 7 then Token.inner 140 else Token.inner 141))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 142 else Token.inner 143) else (if i < 11 then Token.inner 144 else Token.inner 145)) else (if i < 14 then (if i < 13 then Token.inner 146 else Token.inner 147) else (if i < 15 then Token.inner 148 else (if i < 16 then Token.inner 149 else Token.inner 150))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then Token.inner 151 else Token.inner 152) else (if i < 20 then Token.inner 153 else Token.inner 154)) else (if i < 23 then (if i < 22 then Token.inner 155 else Token.inner 156) else (if i < 24 then Token.inner 157 else Token.inner 158))) else (if i < 29 then (if i < 27 then (if i < 26 then Token.inner 159 else Token.inner 160) else (if i < 28 then Token.inner 161 else Token.inner 162)) else (if i < 31 then (if i < 30 then Token.inner 163 else Token.port 398 (0,0) 163) else (if i < 32 then Token.port 402 (0,0) 157 else (if i < 33 then Token.port 403 (0,0) 134 else Token.port 404 (0,0) 151))))))
def g4 (i : ℕ) : ℕ := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967323 else 4294967351) else (if i < 3 then 4294967398 else 409)) else (if i < 6 then (if i < 5 then 827 else 1654) else (if i < 7 then 8589937764 else 12680))) else (if i < 12 then (if i < 10 then (if i < 9 then 25496 else 50992) else (if i < 11 then 101984 else 8590134336)) else (if i < 14 then (if i < 13 then 2147758208 else 815488) else (if i < 15 then 1630976 else (if i < 16 then 3261952 else 6523904))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then 8594327552 else 2156670976) else (if i < 20 then 27025408 else 54050816)) else (if i < 23 then (if i < 22 then 108101632 else 73596928) else (if i < 24 then 2307653632 else 462946304))) else (if i < 29 then (if i < 27 then (if i < 26 then 925892608 else 643825664) else (if i < 28 then 1501560832 else 2063597568)) else (if i < 31 then (if i < 30 then 1979711488 else 2013265920) else (if i < 32 then 2156138496 else (if i < 33 then 4294967303 else 8590067776))))))
def c4 : Cert := (Cert.split 4 (Cert.split 10 (Cert.split 13 (Cert.split 20 (Cert.split 16 (Cert.split 23 (Cert.take [12,18,31] (Cert.take [3,7,8] (Cert.take [0,1,32] (Cert.take [2,5,6] (Cert.take [9,14,15] (Cert.take [19,24] (Cert.take [11,17,33] (Cert.take [21,22,26] (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop)))))))))) (Cert.take [7,12] (Cert.take [28,29,30] (Cert.take [21,25,26] (Cert.take [17,22] (Cert.take [6,11,33] (Cert.take [9,14,15] (Cert.take [3,8] (Cert.take [0,1,32] (Cert.take [2,5] Cert.stop)))))))))) (Cert.take [6,33] (Cert.take [25,26,29] (Cert.take [27,28,30] (Cert.take [19,23,24] (Cert.take [8,9,14] (Cert.take [1,2,5] (Cert.take [0,32] (Cert.take [3,7] (Cert.take [12,18,31] Cert.stop)))))))))) (Cert.split 5 (Cert.take [8,9] (Cert.split 3 (Cert.take [7,12] (Cert.take [0,1,32] (Cert.take [2,6] (Cert.take [18,23,31] (Cert.take [27,28,30] (Cert.take [26,29] (Cert.take [16,17,22] (Cert.take [11,33] Cert.stop)))))))) (Cert.take [1,2,32] (Cert.take [6,11,33] (Cert.take [12,18,31] (Cert.take [23,27] (Cert.take [16,17,22] (Cert.take [26,29] (Cert.take [28,30] Cert.stop))))))))) (Cert.take [0,32] (Cert.take [3,7,8] (Cert.take [12,18,31] (Cert.take [23,27] (Cert.take [28,29,30] (Cert.take [22,26] (Cert.take [11,16,17] (Cert.take [33] Cert.stop)))))))))) (Cert.take [0,3] (Cert.take [23,31] (Cert.take [1,2,32] (Cert.split 5 (Cert.take [9,15] (Cert.take [6,11,33] (Cert.take [16,17,22] (Cert.split 25 (Cert.split 21 (Cert.take [20,24] (Cert.take [26,29] (Cert.take [27,28,30] Cert.stop))) (Cert.take [24,27,28] (Cert.take [29,30] Cert.stop))) (Cert.take [27,30] Cert.stop))))) (Cert.take [11,17,33] (Cert.split 21 (Cert.split 16 (Cert.take [15,20] (Cert.take [22,26] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))) (Cert.take [20,24,25] (Cert.take [26,29] (Cert.take [27,28,30] Cert.stop)))) (Cert.take [24,27,28] (Cert.take [29,30] Cert.stop))))))))) (Cert.take [17,33] (Cert.take [1,2,32] (Cert.take [0,3] (Cert.take [21,22,26] (Cert.split 13 (Cert.split 7 (Cert.take [8,14] (Cert.take [12,18,31] (Cert.split 24 (Cert.split 19 (Cert.take [20,25] (Cert.take [23,27] (Cert.take [28,29,30] Cert.stop))) (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop))) (Cert.take [29,30] Cert.stop)))) (Cert.take [14,19,20] (Cert.take [18,23,31] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop)))) (Cert.take [23,31] (Cert.take [20,24,25] (Cert.take [27,28,30] (Cert.take [29] Cert.stop)))))))))) (Cert.take [2,32] (Cert.take [7,12,13] (Cert.take [18,23,31] (Cert.split 16 (Cert.split 20 (Cert.split 14 (Cert.take [19,24] (Cert.take [27,28,30] (Cert.take [25,26,29] (Cert.split 21 (Cert.take [10,15] (Cert.take [17,22] (Cert.take [6,11,33] Cert.stop))) (Cert.take [6,10,11] (Cert.take [17,33] Cert.stop)))))) (Cert.take [6,10,11] (Cert.take [17,33] (Cert.take [21,22,26] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))))) (Cert.take [6,10,11] (Cert.take [17,33] (Cert.take [22,26] (Cert.take [27,28,30] (Cert.take [29] Cert.stop)))))) (Cert.take [6,33] (Cert.take [14,19,20] (Cert.take [25,26,29] (Cert.take [24,27,28] (Cert.take [30] Cert.stop))))))))))
def block4 : Block := ⟨34,10,t4,g4,c4⟩
def t5 (i : ℕ) : Token := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 164 else Token.inner 165) else (if i < 3 then Token.inner 166 else Token.inner 167)) else (if i < 6 then (if i < 5 then Token.inner 168 else Token.inner 169) else (if i < 7 then Token.inner 170 else Token.inner 171))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 172 else Token.inner 173) else (if i < 11 then Token.inner 174 else Token.inner 175)) else (if i < 14 then (if i < 13 then Token.inner 176 else Token.inner 177) else (if i < 15 then Token.inner 178 else (if i < 16 then Token.inner 179 else Token.inner 180))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then Token.inner 181 else Token.inner 182) else (if i < 20 then Token.inner 183 else Token.inner 184)) else (if i < 23 then (if i < 22 then Token.inner 185 else Token.inner 186) else (if i < 24 then Token.inner 187 else Token.inner 188))) else (if i < 29 then (if i < 27 then (if i < 26 then Token.inner 189 else Token.inner 190) else (if i < 28 then Token.inner 191 else Token.inner 192)) else (if i < 31 then (if i < 30 then Token.inner 193 else Token.port 405 (0,0) 193) else (if i < 32 then Token.port 406 (0,0) 186 else (if i < 33 then Token.port 392 (0,0) 168 else Token.port 402 (0,0) 167))))))
def g5 (i : ℕ) : ℕ := (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967491 else 391) else (if i < 3 then 782 else 8589935116)) else (if i < 6 then (if i < 5 then 4294970416 else 4294973552) else (if i < 7 then 4294979809 else 25027))) else (if i < 12 then (if i < 10 then (if i < 9 then 50054 else 8589968140) else (if i < 11 then 2147552272 else 203824)) else (if i < 14 then (if i < 13 then 407648 else 815296) else (if i < 15 then 1630592 else (if i < 16 then 8593130240 else 2151877632))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then 13047808 else 26095616) else (if i < 20 then 52191232 else 104382464)) else (if i < 23 then (if i < 22 then 8660221952 else 2160263168) else (if i < 24 then 163971072 else 462159872))) else (if i < 29 then (if i < 27 then (if i < 26 then 924319744 else 640679936) else (if i < 28 then 1501560832 else 2063597568)) else (if i < 31 then (if i < 30 then 1979711488 else 2013265920) else (if i < 32 then 2151744512 else (if i < 33 then 4294967409 else 8592065032))))))
def c5 : Cert := (Cert.split 6 (Cert.split 8 (Cert.split 11 (Cert.split 18 (Cert.split 20 (Cert.split 24 (Cert.split 7 (Cert.split 0 (Cert.take [1,2] (Cert.take [3,9,33] (Cert.take [4,5,32] (Cert.take [10,16,31] (Cert.take [17,22,23] (Cert.take [12,13] (Cert.take [27,28,30] (Cert.take [25,26,29] (Cert.take [14,19] (Cert.take [15,21] Cert.stop)))))))))) (Cert.take [2,3,9] (Cert.take [15,21,33] (Cert.take [13,14,19] (Cert.take [25,26,29] (Cert.take [27,28,30] (Cert.take [17,22,23] (Cert.take [5,12] (Cert.take [4,10] (Cert.take [16,31] Cert.stop)))))))))) (Cert.take [19,25] (Cert.take [2,3,9] (Cert.take [15,21,33] (Cert.take [26,29] (Cert.take [27,28,30] (Cert.take [17,22,23] (Cert.take [5,12] (Cert.take [4,32] (Cert.take [10,16,31] Cert.stop)))))))))) (Cert.take [29,30] (Cert.take [21,26] (Cert.split 7 (Cert.split 0 (Cert.take [1,2] (Cert.take [3,9,33] (Cert.take [14,15] (Cert.take [12,13] (Cert.take [4,5,32] (Cert.take [10,16,31] (Cert.take [17,22] Cert.stop))))))) (Cert.take [2,3,9] (Cert.take [15,33] (Cert.take [13,14] (Cert.split 5 (Cert.take [4,10] (Cert.take [12,17] (Cert.take [16,22,31] Cert.stop))) (Cert.take [10,16,31] (Cert.take [17,22] Cert.stop))))))) (Cert.take [2,3,9] (Cert.take [15,33] (Cert.take [4,5,32] (Cert.take [12,17] (Cert.take [10,16,31] (Cert.take [22] Cert.stop)))))))))) (Cert.take [28,29,30] (Cert.take [23,24,27] (Cert.take [3,9,33] (Cert.take [1,2] (Cert.split 7 (Cert.take [0,32] (Cert.take [12,13] (Cert.take [4,5] (Cert.take [10,16,31] (Cert.take [17,22] Cert.stop))))) (Cert.take [4,5,32] (Cert.take [12,17] (Cert.take [10,16,31] (Cert.take [22] Cert.stop)))))))))) (Cert.take [4,5,32] (Cert.take [0,1,7] (Cert.take [2,3,9] (Cert.take [10,16,31] (Cert.take [22] (Cert.take [14,15,20] (Cert.take [21,33] (Cert.take [25,26,29] (Cert.take [27,28,30] Cert.stop)))))))))) (Cert.take [22,31] (Cert.take [0,32] (Cert.split 2 (Cert.take [1,7] (Cert.take [3,9,33] (Cert.split 19 (Cert.split 14 (Cert.take [13,18] (Cert.take [15,20,21] (Cert.take [23,24,27] (Cert.take [25,26,29] (Cert.take [28,30] Cert.stop))))) (Cert.take [21,26] (Cert.take [18,23,24] (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop))))) (Cert.take [15,21] (Cert.take [23,27] (Cert.take [26,29] (Cert.take [28,30] Cert.stop))))))) (Cert.take [7,13,14] (Cert.take [15,21,33] (Cert.split 24 (Cert.split 18 (Cert.take [23,27] (Cert.take [19,20,25] (Cert.take [26,29] (Cert.take [28,30] Cert.stop)))) (Cert.take [20,25,26] (Cert.take [27,28,30] (Cert.take [29] Cert.stop)))) (Cert.take [20,26] (Cert.take [29,30] Cert.stop))))))))) (Cert.take [0,32] (Cert.take [3,33] (Cert.take [20,21,26] (Cert.split 11 (Cert.split 4 (Cert.take [5,12] (Cert.take [10,16,31] (Cert.take [13,18,19] (Cert.take [17,22,23] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))))) (Cert.take [16,22,31] (Cert.split 18 (Cert.split 12 (Cert.take [13,19] (Cert.take [17,23] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))) (Cert.take [19,24,25] (Cert.take [23,27] (Cert.take [28,29,30] Cert.stop)))) (Cert.take [25,28,29] (Cert.take [27,30] Cert.stop))))) (Cert.take [22,31] (Cert.take [13,18,19] (Cert.take [23,24,27] (Cert.take [25,28,29] (Cert.take [30] Cert.stop)))))))))) (Cert.take [1,2,8] (Cert.take [3,9,33] (Cert.take [4,10,11] (Cert.take [16,22,31] (Cert.take [17,18,23] (Cert.split 20 (Cert.split 15 (Cert.take [14,19] (Cert.take [21,26] (Cert.split 28 (Cert.split 24 (Cert.take [25,29] (Cert.take [27,30] Cert.stop)) (Cert.take [29,30] Cert.stop)) Cert.stop))) (Cert.take [19,24,25] (Cert.take [26,29] (Cert.take [27,28,30] Cert.stop)))) (Cert.take [24,27,28] (Cert.take [29,30] Cert.stop)))))))))
def block5 : Block := ⟨34,10,t5,g5,c5⟩
def t6 (i : ℕ) : Token := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then Token.inner 194 else Token.inner 195) else (if i < 3 then Token.inner 196 else (if i < 4 then Token.inner 197 else Token.inner 198))) else (if i < 7 then (if i < 6 then Token.inner 199 else Token.inner 200) else (if i < 8 then Token.inner 201 else (if i < 9 then Token.inner 202 else Token.inner 203)))) else (if i < 15 then (if i < 12 then (if i < 11 then Token.inner 204 else Token.inner 205) else (if i < 13 then Token.inner 206 else (if i < 14 then Token.inner 207 else Token.inner 208))) else (if i < 17 then (if i < 16 then Token.inner 209 else Token.inner 210) else (if i < 18 then Token.inner 211 else (if i < 19 then Token.inner 212 else Token.inner 213))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then Token.inner 214 else Token.inner 215) else (if i < 23 then Token.inner 216 else (if i < 24 then Token.inner 217 else Token.inner 218))) else (if i < 27 then (if i < 26 then Token.inner 219 else Token.inner 220) else (if i < 28 then Token.inner 221 else (if i < 29 then Token.inner 222 else Token.inner 223)))) else (if i < 35 then (if i < 32 then (if i < 31 then Token.inner 224 else Token.inner 225) else (if i < 33 then Token.inner 226 else (if i < 34 then Token.inner 227 else Token.inner 228))) else (if i < 37 then (if i < 36 then Token.inner 229 else Token.inner 230) else (if i < 38 then Token.port 405 (0,0) 194 else (if i < 39 then Token.port 407 (0,0) 208 else Token.port 401 (0,-1) 220))))))
def g6 (i : ℕ) : ℕ := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 137438953523 else 103) else (if i < 3 then 206 else (if i < 4 then 274877907340 else 137438955057))) else (if i < 7 then (if i < 6 then 3187 else 6374) else (if i < 8 then 12748 else (if i < 9 then 274877931912 else 138512696848)))) else (if i < 15 then (if i < 12 then (if i < 11 then 36400 else 105568) else (if i < 13 then 211136 else (if i < 14 then 422272 else 274878718208))) else (if i < 17 then (if i < 16 then 1149952 else 3381248) else (if i < 18 then 6762496 else (if i < 19 then 13524992 else 549765005312))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then 154238976 else 57868288) else (if i < 23 then 115736576 else (if i < 24 then 549836292096 else 187695104))) else (if i < 27 then (if i < 26 then 123731968 else 549869060096) else (if i < 28 then 6594494464 else (if i < 29 then 32480690176 else 129385889792)))) else (if i < 35 then (if i < 32 then (if i < 31 then 241591910912 else 15435038720) else (if i < 33 then 6845104128 else (if i < 34 then 28722593792 else 26575110144))) else (if i < 37 then (if i < 36 then 104689827840 else 104689827840) else (if i < 38 then 138512695825 else (if i < 39 then 274877923592 else 549831835648))))))
def c6 : Cert := (Cert.split 5 (Cert.split 7 (Cert.split 16 (Cert.split 18 (Cert.split 21 (Cert.split 4 (Cert.split 1 (Cert.take [0,37] (Cert.split 3 (Cert.take [2,6] (Cert.take [8,14,38] (Cert.take [12,13,17] (Cert.take [10,11,15] (Cert.take [9,30] (Cert.take [19,23,39] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))))) (Cert.take [6,11,12] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [24,25] (Cert.split 13 (Cert.take [14,19] (Cert.take [17,22] (Cert.take [23,26,39] Cert.stop))) (Cert.take [19,23,39] (Cert.take [22,26] Cert.stop))))))))) (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [13,17] (Cert.take [14,19] (Cert.take [23,39] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [3,8,38] (Cert.take [9,30,37] (Cert.take [10,11,15] (Cert.take [12,13,17] (Cert.take [14,19] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [23,39] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop)))))))))))) (Cert.take [1,2,6] (Cert.take [3,8,38] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] (Cert.take [20,24,27] (Cert.take [11,15] (Cert.take [12,13,17] (Cert.take [14,19] (Cert.take [22,25,26] (Cert.take [23,39] Cert.stop)))))))))))) (Cert.take [10,11,15] (Cert.take [23,26,39] (Cert.take [14,19] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] (Cert.take [9,30,37] (Cert.take [0,4] (Cert.take [1,2,6] (Cert.take [12,13] (Cert.take [3,8,38] Cert.stop)))))))))))) (Cert.take [26,39] (Cert.take [3,8,38] (Cert.take [1,2,6] (Cert.take [11,12] (Cert.take [0,4,37] (Cert.take [21,24,25] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))) (Cert.take [20,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [1,2,6] (Cert.take [0,4,37] (Cert.take [9,10] (Cert.take [3,8,38] (Cert.take [13,14,18] (Cert.take [19,23,39] (Cert.take [22,25,26] (Cert.take [24,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [0,1] (Cert.take [14,38] (Cert.split 21 (Cert.split 22 (Cert.split 16 (Cert.take [17,18] (Cert.take [10,11,15] (Cert.take [4,9,37] (Cert.take [19,23,39] (Cert.take [25,26] (Cert.take [20,24,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop))))))))) (Cert.take [4,9,10] (Cert.take [30,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [24,25] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))))))) (Cert.take [19,39] (Cert.take [20,24,27] (Cert.take [11,15,16] (Cert.take [4,9,10] (Cert.take [30,37] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))) (Cert.take [10,11,15] (Cert.take [4,9,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] (Cert.take [30] Cert.stop)))))))))))) (Cert.take [2,3,7] (Cert.take [9,30,37] (Cert.take [15,16,20] (Cert.take [12,13,17] (Cert.take [8,14,38] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [21,24,25] (Cert.split 23 (Cert.split 18 (Cert.take [19,39] (Cert.take [22,26] Cert.stop)) (Cert.take [26,39] Cert.stop)) Cert.stop)))))))))))
def block6 : Block := ⟨40,12,t6,g6,c6⟩
def t7 (i : ℕ) : Token := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then Token.inner 231 else Token.inner 232) else (if i < 3 then Token.inner 233 else (if i < 4 then Token.inner 234 else Token.inner 235))) else (if i < 7 then (if i < 6 then Token.inner 236 else Token.inner 237) else (if i < 8 then Token.inner 238 else (if i < 9 then Token.inner 239 else Token.inner 240)))) else (if i < 15 then (if i < 12 then (if i < 11 then Token.inner 241 else Token.inner 242) else (if i < 13 then Token.inner 243 else (if i < 14 then Token.inner 244 else Token.inner 245))) else (if i < 17 then (if i < 16 then Token.inner 246 else Token.inner 247) else (if i < 18 then Token.inner 248 else (if i < 19 then Token.inner 249 else Token.inner 250))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then Token.inner 251 else Token.inner 252) else (if i < 23 then Token.inner 253 else (if i < 24 then Token.inner 254 else Token.inner 255))) else (if i < 27 then (if i < 26 then Token.inner 256 else Token.inner 257) else (if i < 28 then Token.inner 258 else (if i < 29 then Token.inner 259 else Token.inner 260)))) else (if i < 35 then (if i < 32 then (if i < 31 then Token.inner 261 else Token.inner 262) else (if i < 33 then Token.inner 263 else (if i < 34 then Token.inner 264 else Token.inner 265))) else (if i < 37 then (if i < 36 then Token.inner 266 else Token.inner 267) else (if i < 38 then Token.port 403 (0,0) 231 else (if i < 39 then Token.port 407 (0,0) 239 else Token.port 400 (0,-1) 257))))))
def g7 (i : ℕ) : ℕ := (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 137438953499 else 55) else (if i < 3 then 274877907046 else (if i < 4 then 137438955033 else 3131))) else (if i < 7 then (if i < 6 then 6262 else 274877919460) else (if i < 8 then 274877931968 else (if i < 9 then 274877923712 else 138512696840)))) else (if i < 15 then (if i < 12 then (if i < 11 then 36376 else 105520) else (if i < 13 then 211040 else (if i < 14 then 422080 else 811392))) else (if i < 17 then (if i < 16 then 1149952 else 3381248) else (if i < 18 then 6762496 else (if i < 19 then 13524992 else 549765005312))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then 154238976 else 57868288) else (if i < 23 then 115736576 else (if i < 24 then 549836292096 else 187695104))) else (if i < 27 then (if i < 26 then 123731968 else 549869060096) else (if i < 28 then 6594494464 else (if i < 29 then 32480690176 else 129385889792)))) else (if i < 35 then (if i < 32 then (if i < 31 then 241591910912 else 15435038720) else (if i < 33 then 6845104128 else (if i < 34 then 28722593792 else 26575110144))) else (if i < 37 then (if i < 36 then 104689827840 else 104689827840) else (if i < 38 then 138512695817 else (if i < 39 then 274877907396 else 549831835648))))))
def c7 : Cert := (Cert.split 4 (Cert.split 6 (Cert.split 16 (Cert.split 18 (Cert.split 21 (Cert.split 3 (Cert.split 1 (Cert.take [0,37] (Cert.split 5 (Cert.take [2,38] (Cert.take [7,8,14] (Cert.take [12,13,17] (Cert.take [10,11,15] (Cert.take [9,30] (Cert.take [19,23,39] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))))) (Cert.take [7,8,38] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [24,25] (Cert.split 13 (Cert.take [14,19] (Cert.take [17,22] (Cert.take [23,26,39] Cert.stop))) (Cert.take [19,23,39] (Cert.take [22,26] Cert.stop))))))))) (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [13,17] (Cert.take [14,19] (Cert.take [23,39] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [9,30,37] (Cert.take [10,11,15] (Cert.take [12,13,17] (Cert.take [20,24,27] (Cert.take [22,25,26] (Cert.take [19,23,39] (Cert.take [7,8,14] (Cert.take [38] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop)))))))))))) (Cert.take [1,2,5] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] (Cert.take [20,24,27] (Cert.take [11,15] (Cert.take [12,13,17] (Cert.take [22,25,26] (Cert.take [19,23,39] (Cert.take [7,8,14] (Cert.take [38] Cert.stop)))))))))))) (Cert.take [10,11,15] (Cert.take [23,26,39] (Cert.take [14,19] (Cert.take [7,8,38] (Cert.take [12,13] (Cert.take [1,2,5] (Cert.take [0,3,37] (Cert.take [9,30] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop)))))))))))) (Cert.take [26,39] (Cert.take [7,8,38] (Cert.take [1,2,5] (Cert.take [11,12] (Cert.take [0,3,37] (Cert.take [21,24,25] (Cert.split 10 (Cert.take [9,30] (Cert.take [15,20] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))) (Cert.take [20,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop)))))))))))) (Cert.take [1,2,5] (Cert.take [0,3,37] (Cert.take [9,10] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] (Cert.take [24,27] (Cert.take [22,25,26] (Cert.take [7,8,38] (Cert.take [13,14,18] (Cert.take [19,23,39] Cert.stop)))))))))))) (Cert.take [0,1] (Cert.take [8,14] (Cert.split 21 (Cert.split 22 (Cert.split 16 (Cert.take [17,18] (Cert.take [10,11,15] (Cert.take [3,9,37] (Cert.take [19,23,39] (Cert.take [25,26] (Cert.take [20,24,27] (Cert.take [30,35,36] (Cert.take [29,33,34] (Cert.take [28,31,32] Cert.stop))))))))) (Cert.take [3,9,10] (Cert.take [30,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [24,25] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] Cert.stop))))))))) (Cert.take [19,39] (Cert.take [20,24,27] (Cert.take [11,15,16] (Cert.take [3,9,10] (Cert.take [30,37] (Cert.take [28,31,32] (Cert.take [29,33,34] (Cert.take [35,36] Cert.stop))))))))) (Cert.take [10,11,15] (Cert.take [3,9,37] (Cert.take [18,19,23] (Cert.take [26,39] (Cert.take [27,31,32] (Cert.take [28,33,34] (Cert.take [29,35,36] (Cert.take [30] Cert.stop)))))))))))) (Cert.take [2,6,38] (Cert.take [7,8,14] (Cert.take [9,30,37] (Cert.take [15,16,20] (Cert.take [12,13,17] (Cert.take [29,35,36] (Cert.take [28,33,34] (Cert.take [27,31,32] (Cert.take [21,24,25] (Cert.split 23 (Cert.split 18 (Cert.take [19,39] (Cert.take [22,26] Cert.stop)) (Cert.take [26,39] Cert.stop)) Cert.stop)))))))))))
def block7 : Block := ⟨40,12,t7,g7,c7⟩
def t8 (i : ℕ) : Token := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 268 else Token.inner 269) else (if i < 3 then Token.inner 270 else Token.inner 271)) else (if i < 6 then (if i < 5 then Token.inner 272 else Token.inner 273) else (if i < 7 then Token.inner 274 else Token.inner 275))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 276 else Token.inner 277) else (if i < 11 then Token.inner 278 else Token.inner 279)) else (if i < 14 then (if i < 13 then Token.inner 280 else Token.inner 281) else (if i < 15 then Token.inner 282 else Token.inner 283)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then Token.inner 284 else Token.inner 285) else (if i < 19 then Token.inner 286 else Token.inner 287)) else (if i < 22 then (if i < 21 then Token.inner 288 else Token.inner 289) else (if i < 23 then Token.inner 290 else Token.inner 291))) else (if i < 28 then (if i < 26 then (if i < 25 then Token.inner 292 else Token.inner 293) else (if i < 27 then Token.inner 294 else Token.inner 295)) else (if i < 30 then (if i < 29 then Token.inner 296 else Token.inner 297) else (if i < 31 then Token.inner 298 else (if i < 32 then Token.port 408 (0,0) 288 else Token.port 395 (0,0) 270))))))
def g8 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967323 else 4294967351) else (if i < 3 then 4294967398 else 16777369)) else (if i < 6 then (if i < 5 then 443 else 886) else (if i < 7 then 1636 else 16779672))) else (if i < 12 then (if i < 10 then (if i < 9 then 7088 else 14176) else (if i < 11 then 26176 else 39296)) else (if i < 14 then (if i < 13 then 113408 else 226816) else (if i < 15 then 156672 else 890880)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 2148249600 else 2147704832) else (if i < 19 then 3964928 else 2149416960)) else (if i < 22 then (if i < 21 then 2151415808 else 104071168) else (if i < 23 then 507510784 else 2021654528))) else (if i < 28 then (if i < 26 then (if i < 25 then 1627390088 else 241172480) else (if i < 27 then 106954752 else 448790528)) else (if i < 30 then (if i < 29 then 415236096 else 1635778560) else (if i < 31 then 1635778560 else (if i < 32 then 2149253120 else 4294967303))))))
def c8 : Cert := (Cert.split 4 (Cert.split 9 (Cert.split 16 (Cert.split 1 (Cert.split 0 (Cert.take [2,32] (Cert.take [3,7,24] (Cert.take [23,29,30] (Cert.take [22,27,28] (Cert.take [21,25,26] (Cert.split 5 (Cert.take [6,10] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] Cert.stop))))) (Cert.take [10,13,14] (Cert.take [17,31] (Cert.take [11,12,15] (Cert.take [18,19,20] Cert.stop)))))))))) (Cert.take [2,5,6] (Cert.take [10,13,14] (Cert.take [17,31] (Cert.split 11 (Cert.split 8 (Cert.take [7,24] (Cert.take [12,15] (Cert.take [18,19,20] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))) (Cert.take [15,18,19] (Cert.take [20,21] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))) (Cert.take [18,19,20] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] (Cert.take [24] Cert.stop)))))))))) (Cert.take [6,10] (Cert.take [3,7,24] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))))))) (Cert.take [10,14] (Cert.take [2,5,6] (Cert.take [0,1,32] (Cert.take [3,7,24] (Cert.take [8,11] (Cert.take [18,20,21] (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [29,30] Cert.stop)))))))))) (Cert.take [14,17] (Cert.take [1,2,32] (Cert.take [0,3] (Cert.split 7 (Cert.take [11,15] (Cert.take [16,19,31] (Cert.take [18,20,21] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))) (Cert.take [23,29,30] (Cert.take [22,27,28] (Cert.take [21,25,26] (Cert.split 19 (Cert.split 15 (Cert.take [16,31] (Cert.take [18,20] Cert.stop)) (Cert.take [20,31] Cert.stop)) Cert.stop))))))))) (Cert.take [2,32] (Cert.take [6,9,10] (Cert.take [11,12,15] (Cert.take [13,14,17] (Cert.take [16,19,31] (Cert.take [18,20,21] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop))))))))))
def block8 : Block := ⟨33,10,t8,g8,c8⟩
def t9 (i : ℕ) : Token := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 299 else Token.inner 300) else (if i < 3 then Token.inner 301 else Token.inner 302)) else (if i < 6 then (if i < 5 then Token.inner 303 else Token.inner 304) else (if i < 7 then Token.inner 305 else Token.inner 306))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 307 else Token.inner 308) else (if i < 11 then Token.inner 309 else Token.inner 310)) else (if i < 14 then (if i < 13 then Token.inner 311 else Token.inner 312) else (if i < 15 then Token.inner 313 else Token.inner 314)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then Token.inner 315 else Token.inner 316) else (if i < 19 then Token.inner 317 else Token.inner 318)) else (if i < 22 then (if i < 21 then Token.inner 319 else Token.inner 320) else (if i < 23 then Token.inner 321 else Token.inner 322))) else (if i < 28 then (if i < 26 then (if i < 25 then Token.inner 323 else Token.inner 324) else (if i < 27 then Token.inner 325 else Token.inner 326)) else (if i < 30 then (if i < 29 then Token.inner 327 else Token.inner 328) else (if i < 31 then Token.inner 329 else (if i < 32 then Token.port 397 (1,0) 319 else Token.port 408 (0,0) 301))))))
def g9 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967323 else 4294967351) else (if i < 3 then 4294967398 else 2097305)) else (if i < 6 then (if i < 5 then 443 else 886) else (if i < 7 then 1636 else 2099608))) else (if i < 12 then (if i < 10 then (if i < 9 then 7088 else 14176) else (if i < 11 then 26176 else 39296)) else (if i < 14 then (if i < 13 then 113408 else 226816) else (if i < 15 then 156672 else 890880)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 1814528 else 1269760) else (if i < 19 then 2165080064 else 2149416960)) else (if i < 22 then (if i < 21 then 2149253120 else 102760584) else (if i < 23 then 507510784 else 2021654528))) else (if i < 28 then (if i < 26 then (if i < 25 then 3775135744 else 241172480) else (if i < 27 then 106954752 else 448790528)) else (if i < 30 then (if i < 29 then 415236096 else 1635778560) else (if i < 31 then 1635778560 else (if i < 32 then 2166095872 else 4294967303))))))
def c9 : Cert := (Cert.split 4 (Cert.split 9 (Cert.split 16 (Cert.split 1 (Cert.split 0 (Cert.take [2,32] (Cert.take [3,7,21] (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [24,29,30] (Cert.split 5 (Cert.take [6,10] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] Cert.stop))))) (Cert.take [10,13,14] (Cert.take [17,20] (Cert.take [11,12,15] (Cert.take [18,19,31] Cert.stop)))))))))) (Cert.take [2,5,6] (Cert.take [10,13,14] (Cert.take [17,20] (Cert.split 11 (Cert.split 8 (Cert.take [7,21] (Cert.take [12,15] (Cert.take [18,19,31] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))) (Cert.take [15,18,19] (Cert.take [24,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))) (Cert.take [18,19,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] (Cert.take [24] Cert.stop)))))))))) (Cert.take [6,10] (Cert.take [3,7,21] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))))))) (Cert.take [10,14] (Cert.take [2,5,6] (Cert.take [0,1,32] (Cert.take [3,7,21] (Cert.take [8,11] (Cert.take [18,24,31] (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [29,30] Cert.stop)))))))))) (Cert.take [14,17] (Cert.take [1,2,32] (Cert.take [0,3] (Cert.split 7 (Cert.take [11,15] (Cert.take [16,19,20] (Cert.take [18,24,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))) (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [24,29,30] (Cert.split 19 (Cert.split 15 (Cert.take [16,20] (Cert.take [18,31] Cert.stop)) (Cert.take [20,31] Cert.stop)) Cert.stop))))))))) (Cert.take [2,32] (Cert.take [6,9,10] (Cert.take [11,12,15] (Cert.take [13,14,17] (Cert.take [16,19,20] (Cert.take [18,24,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop))))))))))
def block9 : Block := ⟨33,10,t9,g9,c9⟩
def t10 (i : ℕ) : Token := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 330 else Token.inner 331) else (if i < 3 then Token.inner 332 else Token.inner 333)) else (if i < 6 then (if i < 5 then Token.inner 334 else Token.inner 335) else (if i < 7 then Token.inner 336 else Token.inner 337))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 338 else Token.inner 339) else (if i < 11 then Token.inner 340 else Token.inner 341)) else (if i < 14 then (if i < 13 then Token.inner 342 else Token.inner 343) else (if i < 15 then Token.inner 344 else Token.inner 345)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then Token.inner 346 else Token.inner 347) else (if i < 19 then Token.inner 348 else Token.inner 349)) else (if i < 22 then (if i < 21 then Token.inner 350 else Token.inner 351) else (if i < 23 then Token.inner 352 else Token.inner 353))) else (if i < 28 then (if i < 26 then (if i < 25 then Token.inner 354 else Token.inner 355) else (if i < 27 then Token.inner 356 else Token.inner 357)) else (if i < 30 then (if i < 29 then Token.inner 358 else Token.inner 359) else (if i < 31 then Token.inner 360 else (if i < 32 then Token.port 409 (0,0) 350 else Token.port 404 (0,0) 332))))))
def g10 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967323 else 4294967351) else (if i < 3 then 4294967398 else 16777369)) else (if i < 6 then (if i < 5 then 443 else 886) else (if i < 7 then 1636 else 16779672))) else (if i < 12 then (if i < 10 then (if i < 9 then 7088 else 14176) else (if i < 11 then 26176 else 39296)) else (if i < 14 then (if i < 13 then 113408 else 226816) else (if i < 15 then 156672 else 890880)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 2148249600 else 2147704832) else (if i < 19 then 3964928 else 2149416960)) else (if i < 22 then (if i < 21 then 2151415808 else 104071168) else (if i < 23 then 507510784 else 2021654528))) else (if i < 28 then (if i < 26 then (if i < 25 then 1627390088 else 241172480) else (if i < 27 then 106954752 else 448790528)) else (if i < 30 then (if i < 29 then 415236096 else 1635778560) else (if i < 31 then 1635778560 else (if i < 32 then 2149253120 else 4294967303))))))
def c10 : Cert := (Cert.split 4 (Cert.split 9 (Cert.split 16 (Cert.split 1 (Cert.split 0 (Cert.take [2,32] (Cert.take [3,7,24] (Cert.take [23,29,30] (Cert.take [22,27,28] (Cert.take [21,25,26] (Cert.split 5 (Cert.take [6,10] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] Cert.stop))))) (Cert.take [10,13,14] (Cert.take [17,31] (Cert.take [11,12,15] (Cert.take [18,19,20] Cert.stop)))))))))) (Cert.take [2,5,6] (Cert.take [10,13,14] (Cert.take [17,31] (Cert.split 11 (Cert.split 8 (Cert.take [7,24] (Cert.take [12,15] (Cert.take [18,19,20] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))) (Cert.take [15,18,19] (Cert.take [20,21] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))) (Cert.take [18,19,20] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] (Cert.take [24] Cert.stop)))))))))) (Cert.take [6,10] (Cert.take [3,7,24] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))))))) (Cert.take [10,14] (Cert.take [2,5,6] (Cert.take [0,1,32] (Cert.take [3,7,24] (Cert.take [8,11] (Cert.take [18,20,21] (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [29,30] Cert.stop)))))))))) (Cert.take [14,17] (Cert.take [1,2,32] (Cert.take [0,3] (Cert.split 7 (Cert.take [11,15] (Cert.take [16,19,31] (Cert.take [18,20,21] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))) (Cert.take [23,29,30] (Cert.take [22,27,28] (Cert.take [21,25,26] (Cert.split 19 (Cert.split 15 (Cert.take [16,31] (Cert.take [18,20] Cert.stop)) (Cert.take [20,31] Cert.stop)) Cert.stop))))))))) (Cert.take [2,32] (Cert.take [6,9,10] (Cert.take [11,12,15] (Cert.take [13,14,17] (Cert.take [16,19,31] (Cert.take [18,20,21] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop))))))))))
def block10 : Block := ⟨33,10,t10,g10,c10⟩
def t11 (i : ℕ) : Token := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then Token.inner 361 else Token.inner 362) else (if i < 3 then Token.inner 363 else Token.inner 364)) else (if i < 6 then (if i < 5 then Token.inner 365 else Token.inner 366) else (if i < 7 then Token.inner 367 else Token.inner 368))) else (if i < 12 then (if i < 10 then (if i < 9 then Token.inner 369 else Token.inner 370) else (if i < 11 then Token.inner 371 else Token.inner 372)) else (if i < 14 then (if i < 13 then Token.inner 373 else Token.inner 374) else (if i < 15 then Token.inner 375 else Token.inner 376)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then Token.inner 377 else Token.inner 378) else (if i < 19 then Token.inner 379 else Token.inner 380)) else (if i < 22 then (if i < 21 then Token.inner 381 else Token.inner 382) else (if i < 23 then Token.inner 383 else Token.inner 384))) else (if i < 28 then (if i < 26 then (if i < 25 then Token.inner 385 else Token.inner 386) else (if i < 27 then Token.inner 387 else Token.inner 388)) else (if i < 30 then (if i < 29 then Token.inner 389 else Token.inner 390) else (if i < 31 then Token.inner 391 else (if i < 32 then Token.port 406 (-1,0) 381 else Token.port 409 (0,0) 363))))))
def g11 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 4294967323 else 4294967351) else (if i < 3 then 4294967398 else 2097305)) else (if i < 6 then (if i < 5 then 443 else 886) else (if i < 7 then 1636 else 2099608))) else (if i < 12 then (if i < 10 then (if i < 9 then 7088 else 14176) else (if i < 11 then 26176 else 39296)) else (if i < 14 then (if i < 13 then 113408 else 226816) else (if i < 15 then 156672 else 890880)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 1814528 else 1269760) else (if i < 19 then 2165080064 else 2149416960)) else (if i < 22 then (if i < 21 then 2149253120 else 102760584) else (if i < 23 then 507510784 else 2021654528))) else (if i < 28 then (if i < 26 then (if i < 25 then 3775135744 else 241172480) else (if i < 27 then 106954752 else 448790528)) else (if i < 30 then (if i < 29 then 415236096 else 1635778560) else (if i < 31 then 1635778560 else (if i < 32 then 2166095872 else 4294967303))))))
def c11 : Cert := (Cert.split 4 (Cert.split 9 (Cert.split 16 (Cert.split 1 (Cert.split 0 (Cert.take [2,32] (Cert.take [3,7,21] (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [24,29,30] (Cert.split 5 (Cert.take [6,10] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] Cert.stop))))) (Cert.take [10,13,14] (Cert.take [17,20] (Cert.take [11,12,15] (Cert.take [18,19,31] Cert.stop)))))))))) (Cert.take [2,5,6] (Cert.take [10,13,14] (Cert.take [17,20] (Cert.split 11 (Cert.split 8 (Cert.take [7,21] (Cert.take [12,15] (Cert.take [18,19,31] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))) (Cert.take [15,18,19] (Cert.take [24,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))) (Cert.take [18,19,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] (Cert.take [24] Cert.stop)))))))))) (Cert.take [6,10] (Cert.take [3,7,21] (Cert.take [8,11,12] (Cert.take [13,14,17] (Cert.take [15,18,19] (Cert.take [20,31] (Cert.take [24,29,30] (Cert.take [23,27,28] (Cert.take [22,25,26] Cert.stop)))))))))) (Cert.take [10,14] (Cert.take [2,5,6] (Cert.take [0,1,32] (Cert.take [3,7,21] (Cert.take [8,11] (Cert.take [18,24,31] (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [29,30] Cert.stop)))))))))) (Cert.take [14,17] (Cert.take [1,2,32] (Cert.take [0,3] (Cert.split 7 (Cert.take [11,15] (Cert.take [16,19,20] (Cert.take [18,24,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop)))))) (Cert.take [22,25,26] (Cert.take [23,27,28] (Cert.take [24,29,30] (Cert.split 19 (Cert.split 15 (Cert.take [16,20] (Cert.take [18,31] Cert.stop)) (Cert.take [20,31] Cert.stop)) Cert.stop))))))))) (Cert.take [2,32] (Cert.take [6,9,10] (Cert.take [11,12,15] (Cert.take [13,14,17] (Cert.take [16,19,20] (Cert.take [18,24,31] (Cert.take [21,25,26] (Cert.take [22,27,28] (Cert.take [23,29,30] Cert.stop))))))))))
def block11 : Block := ⟨33,10,t11,g11,c11⟩
def layout (i : ℕ) : Block := (if i < 6 then (if i < 3 then (if i < 1 then block0 else (if i < 2 then block1 else block2)) else (if i < 4 then block3 else (if i < 5 then block4 else block5))) else (if i < 9 then (if i < 7 then block6 else (if i < 8 then block7 else block8)) else (if i < 10 then block9 else (if i < 11 then block10 else block11))))

end Coin.Data
end

/- Component PennyLocal -/
section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Coin.Data

theorem locOK : layoutOK pt layout = true := by decide
theorem cell_cost : budget layout = 128 := by decide

theorem cap128 {A : Finset Site} (z : Cell) (h : Free pt A) :
    (inCell layout A z).card ≤ 128 := by
  rw [← cell_cost]
  exact cell_bound z locOK h

#print axioms cap128
end Coin.Data
end

/- Component PennyPatch -/
section

/- Boundary rule: the block at z is always present. If the second offset
   is d, the other owner is at z-d. Both origins must belong to the array. -/
namespace Coin

def edgeShift (i : ℕ) : Cell :=
  if i = 397 then (1,0) else
  if i = 406 then (-1,0) else
  if i = 400 ∨ i = 401 then (0,-1) else 0

def active (F : Finset Cell) (i : ℕ) : Finset Cell :=
  F.filter fun z => z-edgeShift i ∈ F

def patch (F : Finset Cell) : Finset Site :=
  (Finset.range 410).biUnion fun i => (active F i).image fun z => (z,i)

theorem mem_patch {F : Finset Cell} {z : Cell} {i : ℕ} :
    (z,i) ∈ patch F ↔ i < 410 ∧ z ∈ F ∧ z-edgeShift i ∈ F := by
  simp only [patch,active,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter,
    Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,u,hu,rfl,rfl⟩
    exact ⟨hj,hu⟩
  · exact fun h => ⟨i,h.1,z,h.2,rfl,rfl⟩

theorem patch_card (F : Finset Cell) :
    (patch F).card = ∑ i ∈ Finset.range 410, (active F i).card := by
  unfold patch
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ =>
      Finset.card_image_of_injective _ (fun x y e => congrArg Prod.fst e)
  intro x _ y _ hn
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_,_,e⟩ := Finset.mem_image.mp hb
  exact hn (congrArg Prod.snd e.symm)

def axis (m : ℕ) : Finset ℤ := (Finset.range m).image Int.ofNat
def square (m : ℕ) : Finset Cell := axis m ×ˢ axis m
def strip (m : ℕ) (d : ℤ) := (axis m).filter fun z => z-d ∈ axis m

theorem mem_axis {m : ℕ} {a : ℤ} : a ∈ axis m ↔ 0 ≤ a ∧ a < (m:ℤ) := by
  rw [axis,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [Finset.mem_range] at hi
    rw [Int.ofNat_eq_coe]
    exact ⟨Int.ofNat_nonneg _,Int.ofNat_lt.mpr hi⟩
  · intro h
    have e := Int.toNat_of_nonneg h.1
    exact ⟨a.toNat,Finset.mem_range.mpr (Int.ofNat_lt.mp (by rw [e]; exact h.2)),e⟩

theorem axis_card (m : ℕ) : (axis m).card = m := by
  rw [axis,Finset.card_image_of_injective _ Int.ofNat_injective,Finset.card_range]

theorem square_card (m : ℕ) : (square m).card = m^2 := by
  rw [square,Finset.card_product,axis_card,pow_two]

theorem strip_zero (m : ℕ) : (strip m 0).card = m := by
  have e : strip m 0 = axis m := by ext; simp [strip]
  rw [e,axis_card]

theorem strip_down (m : ℕ) : (strip m (-1)).card = m-1 := by
  have e : strip m (-1) = axis (m-1) := by
    ext z
    simp only [strip,Finset.mem_filter,mem_axis]
    omega
  rw [e,axis_card]

theorem strip_up (m : ℕ) : (strip m 1).card = m-1 := by
  have e : strip m 1 = (axis (m-1)).image (fun x => x+1) := by
    ext z
    simp only [strip,Finset.mem_filter,Finset.mem_image,mem_axis]
    constructor
    · intro h
      exact ⟨z-1,by omega,by omega⟩
    · rintro ⟨x,h,rfl⟩
      omega
  rw [e,Finset.card_image_of_injective _ (by intro x y he; exact add_right_cancel he),axis_card]

theorem active_card (m i : ℕ) :
    (active (square m) i).card + (if edgeShift i ≠ 0 then m else 0) = m^2 := by
  have e : active (square m) i = strip m (edgeShift i).1 ×ˢ strip m (edgeShift i).2 := by
    ext z
    simp only [active,square,Finset.mem_filter,Finset.mem_product,strip,Prod.fst_sub,Prod.snd_sub]
    tauto
  have f : (m-1)*m + m = m^2 := by
    cases m with
    | zero => rfl
    | succ m => simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
  rw [e,Finset.card_product]
  have choices : edgeShift i = (1,0) ∨ edgeShift i = (-1,0) ∨
      edgeShift i = (0,-1) ∨ edgeShift i = 0 := by
    unfold edgeShift
    split_ifs <;> simp
  rcases choices with h|h|h|h
  · rw [h,strip_up,strip_zero,if_pos (by decide : ((1,0) : Cell) ≠ 0),f]
  · rw [h,strip_down,strip_zero,if_pos (by decide : ((-1,0) : Cell) ≠ 0),f]
  · rw [h,strip_zero,strip_down,if_pos (by decide : ((0,-1) : Cell) ≠ 0),mul_comm,f]
  · rw [h,if_neg (by simp)]
    change (strip m 0).card * (strip m 0).card + 0 = _
    rw [strip_zero,add_zero,pow_two]

theorem cut_count : ((Finset.range 410).filter fun i => edgeShift i ≠ 0).card = 4 := by
  decide

theorem square_add (m : ℕ) : (patch (square m)).card + 4*m = 410*m^2 := by
  have eq : ∑ i ∈ Finset.range 410,
      ((active (square m) i).card + (if edgeShift i ≠ 0 then m else 0)) =
      ∑ _i ∈ Finset.range 410, m^2 := Finset.sum_congr rfl (fun i _ => active_card m i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,cut_count,
      Finset.card_range,smul_eq_mul,smul_eq_mul,← patch_card] at eq
  exact eq

def size (m : ℕ) : ℕ := 410*m^2-4*m
def quota (m : ℕ) : ℕ := 128*m^2

theorem square_size (m : ℕ) : (patch (square m)).card = size m :=
  (Nat.sub_eq_of_eq_add (square_add m).symm).symm

end Coin
end

/- Component PennyCharge -/
section

/- A coverage certificate for arbitrary choices on arbitrary finite
   origin sets. Charging a point twice can only weaken the estimate. -/
namespace Coin

abbrev Ref := ℕ × ℕ
def found (L : Layout) (p : Ref) (v : Token) : Bool :=
  decide (p.1 < 12) && decide (p.2 < (L p.1).n) && decide ((L p.1).item p.2 = v)

theorem found_charge {L : Layout} {p : Ref} {v : Token} {z : Cell} {A : Finset Site}
    (h : found L p v = true) (hv : v.eligible A z) : push z v.loc ∈ inCell L A z := by
  simp only [found,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hi⟩,rfl⟩ := h
  exact Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_range.mpr hp,Block.charge hi hv⟩

inductive Owner where
  | one : Ref → Owner
  | two : Ref → ℕ → Ref → ℕ → Owner

def Owner.check (T : Table) (L : Layout) (i : ℕ) : Owner → Bool
  | one p => found L p (.inner i)
  | two p a q b =>
    found L p (.port i 0 a) && found L q (.port i (edgeShift i) b) &&
    isUnit (pos T (0,a)) (pos T (-edgeShift i,b))

def coveredBy (T : Table) (L : Layout) (W : ℕ → Owner) : Bool :=
  (List.range 410).all fun i => (W i).check T L i

theorem Owner.assign {T : Table} {L : Layout} {i : ℕ} {o : Owner}
    (h : o.check T L i = true) {z : Cell} {A : Finset Site} (ha : Free T A) (hs : (z,i) ∈ A) :
    (z,i) ∈ inCell L A z ∨ (z,i) ∈ inCell L A (z-edgeShift i) := by
  cases o with
  | one p =>
    left
    have e : (Token.inner i).eligible A z := ⟨by simpa [Token.loc,push] using hs,trivial⟩
    simpa [Token.loc,push] using found_charge (p := p) (L := L) h e
  | two p a q b =>
    simp only [Owner.check,Bool.and_eq_true] at h
    obtain ⟨⟨hp,hq⟩,hu⟩ := h
    by_cases haux : (z,a) ∈ A
    · right
      have u := unit_push T z (0,a) (-edgeShift i,b) hu
      simp only [push,add_zero,← sub_eq_add_neg] at u
      have absent : (z-edgeShift i,b) ∉ A := fun hb => ha.no_unit haux hb u
      have e : (Token.port i (edgeShift i) b).eligible A (z-edgeShift i) :=
        ⟨by simpa [Token.loc,push] using hs,absent⟩
      simpa [Token.loc,push] using found_charge hq e
    · left
      have e : (Token.port i 0 a).eligible A z :=
        ⟨by simpa [Token.loc,push] using hs,haux⟩
      simpa [Token.loc,push] using found_charge hp e

theorem assigned {T : Table} {L : Layout} {W : ℕ → Owner} {F : Finset Cell}
    (h : coveredBy T L W = true) {A : Finset Site} (hs : A ⊆ patch F) (ha : Free T A) :
    A ⊆ F.biUnion (inCell L A) := by
  rintro ⟨z,i⟩ hi
  obtain ⟨hn,hz,ho⟩ := mem_patch.mp (hs hi)
  have he := List.all_eq_true.mp h i (List.mem_range.mpr hn)
  apply Finset.mem_biUnion.mpr
  rcases Owner.assign he ha hi with e|e
  · exact ⟨z,hz,e⟩
  · exact ⟨z-edgeShift i,ho,e⟩

theorem cap_patch {T : Table} {L : Layout} {W : ℕ → Owner} {F : Finset Cell}
    (hl : layoutOK T L = true) (h : coveredBy T L W = true)
    {A : Finset Site} (hs : A ⊆ patch F) (ha : Free T A) :
    A.card ≤ F.card * budget L := by
  refine (Finset.card_le_card (assigned h hs ha)).trans ?_
  apply Finset.card_biUnion_le.trans
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun z _ => cell_bound z hl ha)

def labels (M : Marks) : Finset ℕ := (Finset.range 410).filter fun i => M i = true

theorem chosen_subset {M : Marks} {F : Finset Cell}
    (h : (List.range 410).all (fun i => !M i || decide (edgeShift i = 0)) = true) :
    F ×ˢ labels M ⊆ patch F := by
  rintro ⟨z,i⟩ hi
  obtain ⟨hz,he⟩ := Finset.mem_product.mp hi
  obtain ⟨hn,hm⟩ := Finset.mem_filter.mp he
  have hn' : i < 410 := Finset.mem_range.mp hn
  have e := List.all_eq_true.mp h i (List.mem_range.mpr hn')
  change M i = true at hm
  simp [hm] at e
  exact mem_patch.mpr ⟨hn',hz,by simpa [e] using hz⟩

theorem chosen_free {T : Table} {M : Marks} (F : Finset Cell)
    (h : Safe T M) : Free T (F ×ˢ labels M) := by
  intro s hs t ht hn
  obtain ⟨hs,ms⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hs).2
  obtain ⟨ht,mt⟩ := Finset.mem_filter.mp (Finset.mem_product.mp ht).2
  exact (h s t (Finset.mem_range.mp hs) (Finset.mem_range.mp ht) hn).2 ms mt

end Coin

end

/- Component PennyOwners -/
section

/- Generated from the integer cell data. -/
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Coin.Data

def owner (i : ℕ) : Owner := (if i < 205 then (if i < 102 then (if i < 51 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then Owner.one (0, 0) else (if i < 2 then Owner.one (0, 1) else Owner.one (0, 2))) else (if i < 4 then Owner.one (0, 3) else (if i < 5 then Owner.one (0, 4) else Owner.one (0, 5)))) else (if i < 9 then (if i < 7 then Owner.one (0, 6) else (if i < 8 then Owner.one (0, 7) else Owner.one (0, 8))) else (if i < 10 then Owner.one (0, 9) else (if i < 11 then Owner.one (0, 10) else Owner.one (0, 11))))) else (if i < 18 then (if i < 15 then (if i < 13 then Owner.one (0, 12) else (if i < 14 then Owner.one (0, 13) else Owner.one (0, 14))) else (if i < 16 then Owner.one (0, 15) else (if i < 17 then Owner.one (0, 16) else Owner.one (0, 17)))) else (if i < 21 then (if i < 19 then Owner.one (0, 18) else (if i < 20 then Owner.one (0, 19) else Owner.one (0, 20))) else (if i < 23 then (if i < 22 then Owner.one (0, 21) else Owner.one (0, 22)) else (if i < 24 then Owner.one (0, 23) else Owner.one (0, 24)))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then Owner.one (0, 25) else (if i < 27 then Owner.one (0, 26) else Owner.one (0, 27))) else (if i < 29 then Owner.one (0, 28) else (if i < 30 then Owner.one (0, 29) else Owner.one (1, 0)))) else (if i < 34 then (if i < 32 then Owner.one (1, 1) else (if i < 33 then Owner.one (1, 2) else Owner.one (1, 3))) else (if i < 36 then (if i < 35 then Owner.one (1, 4) else Owner.one (1, 5)) else (if i < 37 then Owner.one (1, 6) else Owner.one (1, 7))))) else (if i < 44 then (if i < 41 then (if i < 39 then Owner.one (1, 8) else (if i < 40 then Owner.one (1, 9) else Owner.one (1, 10))) else (if i < 42 then Owner.one (1, 11) else (if i < 43 then Owner.one (1, 12) else Owner.one (1, 13)))) else (if i < 47 then (if i < 45 then Owner.one (1, 14) else (if i < 46 then Owner.one (1, 15) else Owner.one (1, 16))) else (if i < 49 then (if i < 48 then Owner.one (1, 17) else Owner.one (1, 18)) else (if i < 50 then Owner.one (1, 19) else Owner.one (1, 20))))))) else (if i < 76 then (if i < 63 then (if i < 57 then (if i < 54 then (if i < 52 then Owner.one (1, 21) else (if i < 53 then Owner.one (1, 22) else Owner.one (1, 23))) else (if i < 55 then Owner.one (1, 24) else (if i < 56 then Owner.one (1, 25) else Owner.one (1, 26)))) else (if i < 60 then (if i < 58 then Owner.one (1, 27) else (if i < 59 then Owner.one (1, 28) else Owner.one (1, 29))) else (if i < 61 then Owner.one (2, 0) else (if i < 62 then Owner.one (2, 1) else Owner.one (2, 2))))) else (if i < 69 then (if i < 66 then (if i < 64 then Owner.one (2, 3) else (if i < 65 then Owner.one (2, 4) else Owner.one (2, 5))) else (if i < 67 then Owner.one (2, 6) else (if i < 68 then Owner.one (2, 7) else Owner.one (2, 8)))) else (if i < 72 then (if i < 70 then Owner.one (2, 9) else (if i < 71 then Owner.one (2, 10) else Owner.one (2, 11))) else (if i < 74 then (if i < 73 then Owner.one (2, 12) else Owner.one (2, 13)) else (if i < 75 then Owner.one (2, 14) else Owner.one (2, 15)))))) else (if i < 89 then (if i < 82 then (if i < 79 then (if i < 77 then Owner.one (2, 16) else (if i < 78 then Owner.one (2, 17) else Owner.one (2, 18))) else (if i < 80 then Owner.one (2, 19) else (if i < 81 then Owner.one (2, 20) else Owner.one (2, 21)))) else (if i < 85 then (if i < 83 then Owner.one (2, 22) else (if i < 84 then Owner.one (2, 23) else Owner.one (2, 24))) else (if i < 87 then (if i < 86 then Owner.one (2, 25) else Owner.one (2, 26)) else (if i < 88 then Owner.one (2, 27) else Owner.one (2, 28))))) else (if i < 95 then (if i < 92 then (if i < 90 then Owner.one (2, 29) else (if i < 91 then Owner.one (2, 30) else Owner.one (2, 31))) else (if i < 93 then Owner.one (2, 32) else (if i < 94 then Owner.one (2, 33) else Owner.one (2, 34)))) else (if i < 98 then (if i < 96 then Owner.one (2, 35) else (if i < 97 then Owner.one (2, 36) else Owner.one (3, 0))) else (if i < 100 then (if i < 99 then Owner.one (3, 1) else Owner.one (3, 2)) else (if i < 101 then Owner.one (3, 3) else Owner.one (3, 4)))))))) else (if i < 153 then (if i < 127 then (if i < 114 then (if i < 108 then (if i < 105 then (if i < 103 then Owner.one (3, 5) else (if i < 104 then Owner.one (3, 6) else Owner.one (3, 7))) else (if i < 106 then Owner.one (3, 8) else (if i < 107 then Owner.one (3, 9) else Owner.one (3, 10)))) else (if i < 111 then (if i < 109 then Owner.one (3, 11) else (if i < 110 then Owner.one (3, 12) else Owner.one (3, 13))) else (if i < 112 then Owner.one (3, 14) else (if i < 113 then Owner.one (3, 15) else Owner.one (3, 16))))) else (if i < 120 then (if i < 117 then (if i < 115 then Owner.one (3, 17) else (if i < 116 then Owner.one (3, 18) else Owner.one (3, 19))) else (if i < 118 then Owner.one (3, 20) else (if i < 119 then Owner.one (3, 21) else Owner.one (3, 22)))) else (if i < 123 then (if i < 121 then Owner.one (3, 23) else (if i < 122 then Owner.one (3, 24) else Owner.one (3, 25))) else (if i < 125 then (if i < 124 then Owner.one (3, 26) else Owner.one (3, 27)) else (if i < 126 then Owner.one (3, 28) else Owner.one (3, 29)))))) else (if i < 140 then (if i < 133 then (if i < 130 then (if i < 128 then Owner.one (3, 30) else (if i < 129 then Owner.one (3, 31) else Owner.one (3, 32))) else (if i < 131 then Owner.one (3, 33) else (if i < 132 then Owner.one (3, 34) else Owner.one (3, 35)))) else (if i < 136 then (if i < 134 then Owner.one (3, 36) else (if i < 135 then Owner.one (4, 0) else Owner.one (4, 1))) else (if i < 138 then (if i < 137 then Owner.one (4, 2) else Owner.one (4, 3)) else (if i < 139 then Owner.one (4, 4) else Owner.one (4, 5))))) else (if i < 146 then (if i < 143 then (if i < 141 then Owner.one (4, 6) else (if i < 142 then Owner.one (4, 7) else Owner.one (4, 8))) else (if i < 144 then Owner.one (4, 9) else (if i < 145 then Owner.one (4, 10) else Owner.one (4, 11)))) else (if i < 149 then (if i < 147 then Owner.one (4, 12) else (if i < 148 then Owner.one (4, 13) else Owner.one (4, 14))) else (if i < 151 then (if i < 150 then Owner.one (4, 15) else Owner.one (4, 16)) else (if i < 152 then Owner.one (4, 17) else Owner.one (4, 18))))))) else (if i < 179 then (if i < 166 then (if i < 159 then (if i < 156 then (if i < 154 then Owner.one (4, 19) else (if i < 155 then Owner.one (4, 20) else Owner.one (4, 21))) else (if i < 157 then Owner.one (4, 22) else (if i < 158 then Owner.one (4, 23) else Owner.one (4, 24)))) else (if i < 162 then (if i < 160 then Owner.one (4, 25) else (if i < 161 then Owner.one (4, 26) else Owner.one (4, 27))) else (if i < 164 then (if i < 163 then Owner.one (4, 28) else Owner.one (4, 29)) else (if i < 165 then Owner.one (5, 0) else Owner.one (5, 1))))) else (if i < 172 then (if i < 169 then (if i < 167 then Owner.one (5, 2) else (if i < 168 then Owner.one (5, 3) else Owner.one (5, 4))) else (if i < 170 then Owner.one (5, 5) else (if i < 171 then Owner.one (5, 6) else Owner.one (5, 7)))) else (if i < 175 then (if i < 173 then Owner.one (5, 8) else (if i < 174 then Owner.one (5, 9) else Owner.one (5, 10))) else (if i < 177 then (if i < 176 then Owner.one (5, 11) else Owner.one (5, 12)) else (if i < 178 then Owner.one (5, 13) else Owner.one (5, 14)))))) else (if i < 192 then (if i < 185 then (if i < 182 then (if i < 180 then Owner.one (5, 15) else (if i < 181 then Owner.one (5, 16) else Owner.one (5, 17))) else (if i < 183 then Owner.one (5, 18) else (if i < 184 then Owner.one (5, 19) else Owner.one (5, 20)))) else (if i < 188 then (if i < 186 then Owner.one (5, 21) else (if i < 187 then Owner.one (5, 22) else Owner.one (5, 23))) else (if i < 190 then (if i < 189 then Owner.one (5, 24) else Owner.one (5, 25)) else (if i < 191 then Owner.one (5, 26) else Owner.one (5, 27))))) else (if i < 198 then (if i < 195 then (if i < 193 then Owner.one (5, 28) else (if i < 194 then Owner.one (5, 29) else Owner.one (6, 0))) else (if i < 196 then Owner.one (6, 1) else (if i < 197 then Owner.one (6, 2) else Owner.one (6, 3)))) else (if i < 201 then (if i < 199 then Owner.one (6, 4) else (if i < 200 then Owner.one (6, 5) else Owner.one (6, 6))) else (if i < 203 then (if i < 202 then Owner.one (6, 7) else Owner.one (6, 8)) else (if i < 204 then Owner.one (6, 9) else Owner.one (6, 10))))))))) else (if i < 307 then (if i < 256 then (if i < 230 then (if i < 217 then (if i < 211 then (if i < 208 then (if i < 206 then Owner.one (6, 11) else (if i < 207 then Owner.one (6, 12) else Owner.one (6, 13))) else (if i < 209 then Owner.one (6, 14) else (if i < 210 then Owner.one (6, 15) else Owner.one (6, 16)))) else (if i < 214 then (if i < 212 then Owner.one (6, 17) else (if i < 213 then Owner.one (6, 18) else Owner.one (6, 19))) else (if i < 215 then Owner.one (6, 20) else (if i < 216 then Owner.one (6, 21) else Owner.one (6, 22))))) else (if i < 223 then (if i < 220 then (if i < 218 then Owner.one (6, 23) else (if i < 219 then Owner.one (6, 24) else Owner.one (6, 25))) else (if i < 221 then Owner.one (6, 26) else (if i < 222 then Owner.one (6, 27) else Owner.one (6, 28)))) else (if i < 226 then (if i < 224 then Owner.one (6, 29) else (if i < 225 then Owner.one (6, 30) else Owner.one (6, 31))) else (if i < 228 then (if i < 227 then Owner.one (6, 32) else Owner.one (6, 33)) else (if i < 229 then Owner.one (6, 34) else Owner.one (6, 35)))))) else (if i < 243 then (if i < 236 then (if i < 233 then (if i < 231 then Owner.one (6, 36) else (if i < 232 then Owner.one (7, 0) else Owner.one (7, 1))) else (if i < 234 then Owner.one (7, 2) else (if i < 235 then Owner.one (7, 3) else Owner.one (7, 4)))) else (if i < 239 then (if i < 237 then Owner.one (7, 5) else (if i < 238 then Owner.one (7, 6) else Owner.one (7, 7))) else (if i < 241 then (if i < 240 then Owner.one (7, 8) else Owner.one (7, 9)) else (if i < 242 then Owner.one (7, 10) else Owner.one (7, 11))))) else (if i < 249 then (if i < 246 then (if i < 244 then Owner.one (7, 12) else (if i < 245 then Owner.one (7, 13) else Owner.one (7, 14))) else (if i < 247 then Owner.one (7, 15) else (if i < 248 then Owner.one (7, 16) else Owner.one (7, 17)))) else (if i < 252 then (if i < 250 then Owner.one (7, 18) else (if i < 251 then Owner.one (7, 19) else Owner.one (7, 20))) else (if i < 254 then (if i < 253 then Owner.one (7, 21) else Owner.one (7, 22)) else (if i < 255 then Owner.one (7, 23) else Owner.one (7, 24))))))) else (if i < 281 then (if i < 268 then (if i < 262 then (if i < 259 then (if i < 257 then Owner.one (7, 25) else (if i < 258 then Owner.one (7, 26) else Owner.one (7, 27))) else (if i < 260 then Owner.one (7, 28) else (if i < 261 then Owner.one (7, 29) else Owner.one (7, 30)))) else (if i < 265 then (if i < 263 then Owner.one (7, 31) else (if i < 264 then Owner.one (7, 32) else Owner.one (7, 33))) else (if i < 266 then Owner.one (7, 34) else (if i < 267 then Owner.one (7, 35) else Owner.one (7, 36))))) else (if i < 274 then (if i < 271 then (if i < 269 then Owner.one (8, 0) else (if i < 270 then Owner.one (8, 1) else Owner.one (8, 2))) else (if i < 272 then Owner.one (8, 3) else (if i < 273 then Owner.one (8, 4) else Owner.one (8, 5)))) else (if i < 277 then (if i < 275 then Owner.one (8, 6) else (if i < 276 then Owner.one (8, 7) else Owner.one (8, 8))) else (if i < 279 then (if i < 278 then Owner.one (8, 9) else Owner.one (8, 10)) else (if i < 280 then Owner.one (8, 11) else Owner.one (8, 12)))))) else (if i < 294 then (if i < 287 then (if i < 284 then (if i < 282 then Owner.one (8, 13) else (if i < 283 then Owner.one (8, 14) else Owner.one (8, 15))) else (if i < 285 then Owner.one (8, 16) else (if i < 286 then Owner.one (8, 17) else Owner.one (8, 18)))) else (if i < 290 then (if i < 288 then Owner.one (8, 19) else (if i < 289 then Owner.one (8, 20) else Owner.one (8, 21))) else (if i < 292 then (if i < 291 then Owner.one (8, 22) else Owner.one (8, 23)) else (if i < 293 then Owner.one (8, 24) else Owner.one (8, 25))))) else (if i < 300 then (if i < 297 then (if i < 295 then Owner.one (8, 26) else (if i < 296 then Owner.one (8, 27) else Owner.one (8, 28))) else (if i < 298 then Owner.one (8, 29) else (if i < 299 then Owner.one (8, 30) else Owner.one (9, 0)))) else (if i < 303 then (if i < 301 then Owner.one (9, 1) else (if i < 302 then Owner.one (9, 2) else Owner.one (9, 3))) else (if i < 305 then (if i < 304 then Owner.one (9, 4) else Owner.one (9, 5)) else (if i < 306 then Owner.one (9, 6) else Owner.one (9, 7)))))))) else (if i < 358 then (if i < 332 then (if i < 319 then (if i < 313 then (if i < 310 then (if i < 308 then Owner.one (9, 8) else (if i < 309 then Owner.one (9, 9) else Owner.one (9, 10))) else (if i < 311 then Owner.one (9, 11) else (if i < 312 then Owner.one (9, 12) else Owner.one (9, 13)))) else (if i < 316 then (if i < 314 then Owner.one (9, 14) else (if i < 315 then Owner.one (9, 15) else Owner.one (9, 16))) else (if i < 317 then Owner.one (9, 17) else (if i < 318 then Owner.one (9, 18) else Owner.one (9, 19))))) else (if i < 325 then (if i < 322 then (if i < 320 then Owner.one (9, 20) else (if i < 321 then Owner.one (9, 21) else Owner.one (9, 22))) else (if i < 323 then Owner.one (9, 23) else (if i < 324 then Owner.one (9, 24) else Owner.one (9, 25)))) else (if i < 328 then (if i < 326 then Owner.one (9, 26) else (if i < 327 then Owner.one (9, 27) else Owner.one (9, 28))) else (if i < 330 then (if i < 329 then Owner.one (9, 29) else Owner.one (9, 30)) else (if i < 331 then Owner.one (10, 0) else Owner.one (10, 1)))))) else (if i < 345 then (if i < 338 then (if i < 335 then (if i < 333 then Owner.one (10, 2) else (if i < 334 then Owner.one (10, 3) else Owner.one (10, 4))) else (if i < 336 then Owner.one (10, 5) else (if i < 337 then Owner.one (10, 6) else Owner.one (10, 7)))) else (if i < 341 then (if i < 339 then Owner.one (10, 8) else (if i < 340 then Owner.one (10, 9) else Owner.one (10, 10))) else (if i < 343 then (if i < 342 then Owner.one (10, 11) else Owner.one (10, 12)) else (if i < 344 then Owner.one (10, 13) else Owner.one (10, 14))))) else (if i < 351 then (if i < 348 then (if i < 346 then Owner.one (10, 15) else (if i < 347 then Owner.one (10, 16) else Owner.one (10, 17))) else (if i < 349 then Owner.one (10, 18) else (if i < 350 then Owner.one (10, 19) else Owner.one (10, 20)))) else (if i < 354 then (if i < 352 then Owner.one (10, 21) else (if i < 353 then Owner.one (10, 22) else Owner.one (10, 23))) else (if i < 356 then (if i < 355 then Owner.one (10, 24) else Owner.one (10, 25)) else (if i < 357 then Owner.one (10, 26) else Owner.one (10, 27))))))) else (if i < 384 then (if i < 371 then (if i < 364 then (if i < 361 then (if i < 359 then Owner.one (10, 28) else (if i < 360 then Owner.one (10, 29) else Owner.one (10, 30))) else (if i < 362 then Owner.one (11, 0) else (if i < 363 then Owner.one (11, 1) else Owner.one (11, 2)))) else (if i < 367 then (if i < 365 then Owner.one (11, 3) else (if i < 366 then Owner.one (11, 4) else Owner.one (11, 5))) else (if i < 369 then (if i < 368 then Owner.one (11, 6) else Owner.one (11, 7)) else (if i < 370 then Owner.one (11, 8) else Owner.one (11, 9))))) else (if i < 377 then (if i < 374 then (if i < 372 then Owner.one (11, 10) else (if i < 373 then Owner.one (11, 11) else Owner.one (11, 12))) else (if i < 375 then Owner.one (11, 13) else (if i < 376 then Owner.one (11, 14) else Owner.one (11, 15)))) else (if i < 380 then (if i < 378 then Owner.one (11, 16) else (if i < 379 then Owner.one (11, 17) else Owner.one (11, 18))) else (if i < 382 then (if i < 381 then Owner.one (11, 19) else Owner.one (11, 20)) else (if i < 383 then Owner.one (11, 21) else Owner.one (11, 22)))))) else (if i < 397 then (if i < 390 then (if i < 387 then (if i < 385 then Owner.one (11, 23) else (if i < 386 then Owner.one (11, 24) else Owner.one (11, 25))) else (if i < 388 then Owner.one (11, 26) else (if i < 389 then Owner.one (11, 27) else Owner.one (11, 28)))) else (if i < 393 then (if i < 391 then Owner.one (11, 29) else (if i < 392 then Owner.one (11, 30) else Owner.two (0, 30) 29 (5, 32) 168)) else (if i < 395 then (if i < 394 then Owner.two (0, 31) 23 (1, 33) 33 else Owner.two (0, 32) 0 (3, 37) 97) else (if i < 396 then Owner.two (0, 33) 17 (8, 32) 270 else Owner.two (1, 30) 59 (2, 37) 60)))) else (if i < 403 then (if i < 400 then (if i < 398 then Owner.two (1, 31) 52 (9, 31) 319 else (if i < 399 then Owner.two (1, 32) 34 (4, 30) 163 else Owner.two (2, 38) 74 (3, 38) 105)) else (if i < 401 then Owner.two (2, 39) 86 (7, 39) 257 else (if i < 402 then Owner.two (3, 39) 123 (6, 39) 220 else Owner.two (4, 31) 157 (5, 33) 167))) else (if i < 406 then (if i < 404 then Owner.two (4, 32) 134 (7, 37) 231 else (if i < 405 then Owner.two (4, 33) 151 (10, 32) 332 else Owner.two (5, 30) 193 (6, 37) 194)) else (if i < 408 then (if i < 407 then Owner.two (5, 31) 186 (11, 31) 381 else Owner.two (6, 38) 208 (7, 38) 239) else (if i < 409 then Owner.two (8, 31) 288 (9, 32) 301 else Owner.two (10, 31) 350 (11, 32) 363)))))))))

end Coin.Data
end

/- Component PennySharp -/
section

/- The array counts and independence number hold simultaneously for
   every side length. The upper statement allows any finite origin set. -/
namespace Coin.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem coverage : coveredBy pt layout owner = true := by decide
theorem dots : (labels mark).card = 128 := by decide
theorem interior : (List.range 410).all
    (fun i => !mark i || decide (edgeShift i = 0)) = true := by decide

theorem sharp (F : Finset Cell) :
    (∀ A ⊆ patch F, Free pt A → A.card ≤ F.card * 128) ∧
    (∃ A ⊆ patch F, Free pt A ∧ A.card = F.card * 128) := by
  constructor
  · intro A hs ha
    simpa only [cell_cost] using cap_patch locOK coverage hs ha
  · exact ⟨F ×ˢ labels mark,chosen_subset interior,chosen_free F separated,
      by rw [Finset.card_product,dots]⟩

theorem safe_patch (F : Finset Cell) :
    ∀ s ∈ patch F, ∀ t ∈ patch F, s ≠ t → 1 ≤ dist (realSite pt s) (realSite pt t) := by
  rintro ⟨a,i⟩ hs ⟨b,j⟩ ht hne
  exact (separated (a,i) (b,j) (mem_patch.mp hs).1 (mem_patch.mp ht).1 hne).1

theorem exact_square (m : ℕ) :
    (patch (square m)).card = 410*m^2 - 4*m ∧
    (∀ s ∈ patch (square m), ∀ t ∈ patch (square m),
      s ≠ t → 1 ≤ dist (realSite pt s) (realSite pt t)) ∧
    (∀ A ⊆ patch (square m), Free pt A → A.card ≤ 128*m^2) ∧
    (∃ A ⊆ patch (square m), Free pt A ∧ A.card = 128*m^2) := by
  refine ⟨square_size m,safe_patch _,?_⟩
  rw [mul_comm (128:ℕ),← square_card]
  exact sharp _

#print axioms exact_square
end Coin.Data
end

/- Component PennyGuarantee -/
section

/- Standard guarantee over all Fin n → ℝ × ℝ, not restricted to
   periodic sets, to a lattice or to points with algebraic coordinates. -/
namespace Coin

def Packing {α : Type} (x : α → Plane) : Prop := ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)
def Loose {α : Type} (x : α → Plane) (s : Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 < dist (x i) (x j)

def Guaranteed (n k : ℕ) : Prop :=
  ∀ x : Fin n → Plane, Packing x → ∃ s : Finset (Fin n), k ≤ s.card ∧ Loose x s

noncomputable def g (n : ℕ) : ℕ := sSup {k | Guaranteed n k}

theorem g_definition (n : ℕ) :
    g n = sSup {k : ℕ | ∀ x : Fin n → ℝ × ℝ,
      (∀ i j, i ≠ j → 1 ≤ Real.sqrt (((x i).1-(x j).1)^2+((x i).2-(x j).2)^2)) →
      ∃ s : Finset (Fin n), k ≤ s.card ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        1 < Real.sqrt (((x i).1-(x j).1)^2+((x i).2-(x j).2)^2)} := rfl

theorem zero_guaranteed (n : ℕ) : Guaranteed n 0 := by
  intro x _
  refine ⟨∅,Nat.zero_le _,?_⟩
  simp [Loose]

-- An upper certificate can use any finite subset as its set of labels.
theorem example_bound {α : Type} {n k : ℕ} (s : Finset α) (x : α → Plane)
    (hc : s.card = n) (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (x i) (x j))
    (hk : ∀ t ⊆ s, Loose x t → t.card ≤ k) : g n ≤ k := by
  classical
  let e : Fin n ≃ ↥s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hc)).symm
  let f : Fin n → α := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have he : ∀ i, f i ∈ s := fun i => (e i).property
  have hp' : Packing (fun i => x (f i)) :=
    fun i j h => hp _ (he i) _ (he j) (hf.ne h)
  refine csSup_le ⟨0,zero_guaranteed n⟩ ?_
  intro m hm
  obtain ⟨a,ha,hl⟩ := hm _ hp'
  have sub : a.image f ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact he j
  have hfree : Loose x (a.image f) := by
    intro i hi j hj hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    exact hl u hu v hv (fun h => hn (congrArg f h))
  have h := hk _ sub hfree
  rw [Finset.card_image_of_injective a hf] at h
  exact ha.trans h

theorem line_pack (n : ℕ) : Packing (fun i : Fin n => ((i.val:ℝ), (0:ℝ))) := by
  intro i j h
  apply Real.one_le_sqrt.mpr
  have hh : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp only [sqDist,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  have a : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by
    rcases lt_or_gt_of_ne hh with h|h
    · have h' : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have h' : (j.val:ℝ) + 1 ≤ (i.val:ℝ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  simpa only [one_pow] using (sq_le_sq.mpr
    (by simpa using a : |(1:ℝ)| ≤ |(i.val:ℝ)-j.val|))

theorem guarantee_bound (n : ℕ) : ∀ k, Guaranteed n k → k ≤ n := by
  intro k hk
  obtain ⟨s,hs,_⟩ := hk _ (line_pack n)
  exact hs.trans (by simpa only [Fintype.card_fin] using Finset.card_le_univ s)

theorem g_le (n : ℕ) : g n ≤ n := csSup_le ⟨0,zero_guaranteed n⟩ (guarantee_bound n)

theorem minimizer (n : ℕ) : ∃ x : Fin n → Plane, Packing x ∧
    ∀ s : Finset (Fin n), Loose x s → s.card ≤ g n := by
  classical
  by_contra h
  have high : Guaranteed n (g n+1) := by
    intro x hp
    by_contra hn
    exact h ⟨x,hp,fun s hs => Nat.le_of_not_gt (fun e => hn ⟨s,e,hs⟩)⟩
  have e : g n + 1 ≤ g n := le_csSup ⟨n,guarantee_bound n⟩ high
  omega

theorem dist_symm (x y : Plane) : dist x y = dist y x := by
  unfold dist sqDist
  congr 1
  ring

theorem dist_translate (x y : Plane) (t : ℝ) :
    dist (x+(t,0)) (y+(t,0)) = dist x y := by
  simp only [dist,sqDist,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

private theorem far_enough {x y : Plane} {t : ℝ} (h : x.1 + 1 ≤ y.1+t) :
    1 ≤ dist x (y+(t,0)) := by
  apply Real.one_le_sqrt.mpr
  simp only [sqDist,Prod.fst_add,Prod.snd_add,add_zero]
  nlinarith [sq_nonneg (x.2-y.2)]

theorem join_pack {m n : ℕ} {x : Fin m → Plane} {y : Fin n → Plane}
    (hx : Packing x) (hy : Packing y) : ∃ t : ℝ,
    Packing (Sum.elim x (fun j => y j+(t,0))) := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => (x i).1)).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_range (fun j => (y j).1)).bddBelow
  let t := a+1-b
  have h : ∀ i j, 1 ≤ dist (x i) (y j+(t,0)) := by
    intro i j
    have hu : (x i).1 ≤ a := ha ⟨i,rfl⟩
    have hv : b ≤ (y j).1 := hb ⟨j,rfl⟩
    apply far_enough
    dsimp only [t]
    linarith
  refine ⟨t,?_⟩
  rintro (i|i) (j|j) hn
  · exact hx i j (fun e => hn (congrArg Sum.inl e))
  · exact h i j
  · rw [dist_symm]
    exact h j i
  · rw [Sum.elim_inr,Sum.elim_inr,dist_translate]
    exact hy i j (fun e => hn (congrArg Sum.inr e))

theorem subadditive (m n : ℕ) : g (m+n) ≤ g m + g n := by
  classical
  obtain ⟨x,hx,cx⟩ := minimizer m
  obtain ⟨y,hy,cy⟩ := minimizer n
  obtain ⟨t,hp⟩ := join_pack hx hy
  let p := Sum.elim x (fun j => y j+(t,0))
  apply example_bound (Finset.univ : Finset (Fin m ⊕ Fin n)) p
    (by simp) (fun i _ j _ => hp i j)
  intro s _ hs
  let u := Finset.univ.filter (fun i : Fin m => Sum.inl i ∈ s)
  let v := Finset.univ.filter (fun j : Fin n => Sum.inr j ∈ s)
  have e : u.disjSum v = s := by
    ext z
    cases z <;> simp [u,v]
  have hu : Loose x u := by
    intro i hi j hj hn
    have h := hs (Sum.inl i) (Finset.mem_filter.mp hi).2 (Sum.inl j) (Finset.mem_filter.mp hj).2
      (fun he => hn (Sum.inl.inj he))
    simpa only [p,Sum.elim_inl] using h
  have hv : Loose y v := by
    intro i hi j hj hn
    have h := hs (Sum.inr i) (Finset.mem_filter.mp hi).2 (Sum.inr j) (Finset.mem_filter.mp hj).2
      (fun he => hn (Sum.inr.inj he))
    simpa only [p,Sum.elim_inr,dist_translate] using h
  rw [← e,Finset.card_disjSum]
  exact Nat.add_le_add (cx u hu) (cy v hv)

end Coin
end

/- Component PennyLimit -/
section

/- A direct subadditive limit argument. -/
namespace Coin
open Filter Topology

theorem repeated (k t : ℕ) : g (k*t) ≤ k*g t := by
  induction k with
  | zero => simpa only [zero_mul] using g_le 0
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (subadditive _ _).trans (Nat.add_le_add_right ih _)

theorem split_bound (n t : ℕ) (ht : 0 < t) :
    g n ≤ (n/t)*g t + t := by
  have hn : n/t*t + n%t = n := by rw [mul_comm,Nat.div_add_mod]
  calc
    g n = g (n/t*t + n%t) := congrArg g hn.symm
    _ ≤ g (n/t*t) + g (n%t) := subadditive _ _
    _ ≤ (n/t)*g t + t := Nat.add_le_add (repeated _ _) ((g_le _).trans (Nat.mod_lt n ht).le)

noncomputable def ratio (t : ℕ) := (g t : ℝ) / t
def values : Set ℝ := {x | ∃ t : ℕ, 0 < t ∧ x = ratio t}
noncomputable def slope : ℝ := sInf values

theorem values_nonempty : values.Nonempty := ⟨ratio 1,1,by decide,rfl⟩
theorem values_lower : BddBelow values := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,_,rfl⟩
  unfold ratio
  positivity

theorem slope_le {t : ℕ} (ht : 0 < t) : slope ≤ ratio t :=
  csInf_le values_lower ⟨t,ht,rfl⟩

theorem estimate (n t : ℕ) (ht : 0 < t) : (g n:ℝ) ≤ ratio t * n + t := by
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have eq : ratio t * t = (g t:ℝ) := (eq_div_iff hp.ne').mp rfl
  have hn : ((n/t:ℕ):ℝ)*t ≤ (n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n t
  have he : (g n:ℝ) ≤ ((n/t:ℕ):ℝ)*(g t:ℝ) + t := by exact_mod_cast split_bound n t ht
  have hh : 0 ≤ ratio t := by unfold ratio; positivity
  calc
    (g n:ℝ) ≤ ((n/t:ℕ):ℝ)*(g t:ℝ) + t := he
    _ = ratio t * (((n/t:ℕ):ℝ) * t) + t := by rw [← eq]; ring
    _ ≤ ratio t * n + t := add_le_add_right (mul_le_mul_of_nonneg_left hn hh) _

theorem convergence : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 slope) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply eventually_atTop.mpr
    exact ⟨1,fun n hn => ha.trans_le (slope_le hn)⟩
  · intro b hb
    obtain ⟨r,⟨t,ht,rfl⟩,hr⟩ := exists_lt_of_csInf_lt values_nonempty hb
    have hp : 0 < b-ratio t := sub_pos.mpr hr
    obtain ⟨N,hN⟩ := exists_nat_gt ((t:ℝ)/(b-ratio t))
    refine eventually_atTop.mpr ⟨N+1,?_⟩
    intro n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (t:ℝ)/(b-ratio t) < (n:ℝ) :=
      hN.trans_le (Nat.cast_le.mpr (by omega))
    have hg := (div_lt_iff hp).mp hlt
    apply (div_lt_iff hn').mpr
    linarith [estimate n t ht]

end Coin
end

/- Component PennyResult -/
section

/- Statements for the asymptotic upper bound. The ratio is a guarantee
   for arbitrary plane configurations. No equality claim about its limit. -/
namespace Coin

open Filter Topology

theorem upper_squares (m : ℕ) : g (410*m^2 - 4*m) ≤ 128*m^2 := by
  obtain ⟨hc,hs,hb,_⟩ := Data.exact_square m
  exact example_bound (patch (square m)) (realSite Data.pt) hc hs hb

theorem finite_strict :
    g 7921054 ≤ 2473088 ∧ 221 * 2473088 + 278 = 69 * 7921054 ∧
    221 * g 7921054 < 69 * 7921054 := by
  have h : g 7921054 ≤ 2473088 := upper_squares 139
  exact ⟨h,by decide,by omega⟩

theorem square_positive {m : ℕ} (hm : 0 < m) : 0 < size m := by
  apply Nat.sub_pos_of_lt
  have e : m ≤ m^2 := by nlinarith
  omega

theorem slope_times {m : ℕ} (hm : 0 < m) :
    slope*(410*(m:ℝ)^2-4*m) ≤ 128*(m:ℝ)^2 := by
  have hp := square_positive hm
  have hh : slope * (size m:ℝ) ≤ (g (size m):ℝ) :=
    (le_div_iff (Nat.cast_pos.mpr hp)).mp (slope_le hp)
  have he : (size m:ℝ) + 4*(m:ℝ) = 410*(m:ℝ)^2 := by
    have e := square_add m
    rw [square_size] at e
    exact_mod_cast e
  have hu : (g (size m):ℝ) ≤ 128*(m:ℝ)^2 := by exact_mod_cast upper_squares m
  rw [← eq_sub_of_add_eq he]
  exact hh.trans hu

theorem slope_bound : slope ≤ 64/205 := by
  by_contra hn
  have hp : 0 < 410*slope-128 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (4*slope/(410*slope-128))
  have hg := (div_lt_iff hp).mp hm
  have hpos : (0:ℝ) < m := lt_trans (div_pos (by linarith) hp) hm
  have hlt := mul_lt_mul_of_pos_right hg hpos
  linarith [slope_times (Nat.cast_pos.mp hpos)]

theorem improved_upper :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 c) ∧
      c ≤ 64/205 ∧ (64:ℝ)/205 = 69/221 - 1/45305 ∧ (64:ℝ)/205 < 69/221 :=
  ⟨slope,convergence,slope_bound,by norm_num,by norm_num⟩

#print axioms g_definition
#print axioms upper_squares
#print axioms finite_strict
#print axioms convergence
#print axioms improved_upper

end Coin

end

/- Component PennyClaims -/
section

/- Additional interface checks. The local maxima below are for the
   full relation, without assuming the graph masks list every edge. -/
namespace Coin.Data

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem rank_two :
    (physical (flat U)).1 * (physical (flat V)).2 -
    (physical (flat V)).1 * (physical (flat U)).2 ≠ 0 := by
  have h₁ := mul_le_mul U_bounds.1 V_bounds.2 (by norm_num) (abs_nonneg _)
  have h₂ := mul_le_mul V_bounds.1 U_bounds.2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁ h₂
  have h : (flat U).1 * (flat V).2 ≠ (flat V).1 * (flat U).2 := by
    intro e
    rw [e] at h₁
    linarith
  simp only [physical]
  rw [show (flat U).1 * (Real.sqrt 3 * (flat V).2) -
       (flat V).1 * (Real.sqrt 3 * (flat U).2) =
       Real.sqrt 3 * ((flat U).1 * (flat V).2 - (flat V).1 * (flat U).2) by ring]
  exact mul_ne_zero (by positivity) (sub_ne_zero.mpr h)

def AugmentedFree (b : Block) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, i < b.n) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    Token.forbids (b.item j) (b.item i) = false ∧
    1 < dist (realSite pt (b.item i).loc) (realSite pt (b.item j).loc)

theorem local_max {b : Block} {s : Finset ℕ} (h : b.valid pt = true)
    (hs : AugmentedFree b s) : s.card ≤ b.cap := by
  obtain ⟨hg,hc⟩ := (Bool.and_eq_true _ _).mp h
  apply Cert.bound hc _ hs.1
  intro i hi j hj hn
  have hij := hs.2 i hi j hj hn
  have hji := hs.2 j hj i hi hn.symm
  have e := List.all_eq_true.mp (List.all_eq_true.mp hg i (List.mem_range.mpr (hs.1 i hi)))
    j (List.mem_range.mpr (hs.1 j hj))
  have no : isUnit (pos pt (b.item i).loc) (pos pt (b.item j).loc) = false := by
    rw [← Bool.not_eq_true]
    intro he
    have hu := isUnit_spec he
    have bad := hij.2
    simp only [dist,realSite,sq_physical,hu,Real.sqrt_one,lt_self_iff_false] at bad
  simpa [Token.conflict,hn,hij.1,hji.1,no] using e

def localMark : Token → Bool
  | .inner i => decide (i < 410) && mark i
  | .port _ _ _ => false

def localSet (b : Block) := (Finset.range b.n).filter fun i => localMark (b.item i) = true

def markOK (b : Block) : Bool :=
  decide ((localSet b).card = b.cap) &&
  (List.range b.n).all fun i => (List.range b.n).all fun j =>
     decide (i = j) || decide ((b.item i).loc ≠ (b.item j).loc)

theorem all_marks : (List.range 12).all (fun i => markOK (layout i)) = true := by decide

theorem marked_token {v : Token} (h : localMark v = true) :
    v.loc.2 < 410 ∧ mark v.loc.2 = true ∧ ∀ w, Token.forbids w v = false := by
  cases v with
  | inner i =>
    simp only [localMark,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,h.2,fun _ => rfl⟩
  | port => simp [localMark] at h

theorem local_lower {b : Block} (h : markOK b = true) :
    AugmentedFree b (localSet b) ∧ (localSet b).card = b.cap := by
  obtain ⟨hc,hd⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨⟨fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1,?_⟩,
    of_decide_eq_true hc⟩
  intro i hi j hj hn
  obtain ⟨hi,hmi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hmj⟩ := Finset.mem_filter.mp hj
  have a := marked_token hmi
  have c := marked_token hmj
  have e := List.all_eq_true.mp
    (List.all_eq_true.mp hd i (List.mem_range.mpr (Finset.mem_range.mp hi))) j
      (List.mem_range.mpr (Finset.mem_range.mp hj))
  have hne : (b.item i).loc ≠ (b.item j).loc := by simpa [hn] using e
  exact ⟨a.2.2 _,(separated _ _ a.1 c.1 hne).2 a.2.1 c.2.1⟩

theorem sharp_blocks (i : ℕ) (hi : i < 12) :
    (∀ s, AugmentedFree (layout i) s → s.card ≤ (layout i).cap) ∧
    (∃ s, AugmentedFree (layout i) s ∧ s.card = (layout i).cap) :=
  ⟨fun _ => local_max (List.all_eq_true.mp locOK i (List.mem_range.mpr hi)),
    _,local_lower (List.all_eq_true.mp all_marks i (List.mem_range.mpr hi))⟩

theorem contacts (i : ℕ) (hi : 392 ≤ i) (hj : i < 410) :
    ∃ (p : Ref) (a : ℕ) (q : Ref) (b : ℕ),
      found layout p (.port i 0 a) = true ∧
      found layout q (.port i (edgeShift i) b) = true ∧
      dist (realSite pt (0,a)) (realSite pt (-edgeShift i,b)) = 1 := by
  have e := List.all_eq_true.mp coverage i (List.mem_range.mpr hj)
  have ht : (List.range 410).all (fun n => decide (n < 392) ||
      match owner n with | .one _ => false | .two _ _ _ _ => true) = true := by decide
  have h := List.all_eq_true.mp ht i (List.mem_range.mpr hj)
  cases eq : owner i with
  | one => simp [eq,not_lt.mpr hi] at h
  | two p a q b =>
    simp only [eq,Owner.check,Bool.and_eq_true] at e
    exact ⟨p,a,q,b,e.1.1,e.1.2,by simp only [dist,realSite,sq_physical,isUnit_spec e.2,Real.sqrt_one]⟩

#print axioms rank_two
#print axioms sharp_blocks
#print axioms contacts

end Coin.Data
end

/- Component PennyInterface -/
section

/- Direct statement on Fin n and the real Euclidean plane. -/
namespace Coin

def Exact (n h : ℕ) : Prop :=
  ∃ x : Fin n → ℝ × ℝ, Packing x ∧
   (∀ s : Finset (Fin n), Loose x s → s.card ≤ h) ∧
   (∃ s : Finset (Fin n), Loose x s ∧ s.card = h)

theorem exact_relabel {α : Type} {n k : ℕ} (a : Finset α) (x : α → Plane)
    (hc : a.card = n) (hp : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → 1 ≤ dist (x i) (x j))
    (hk : ∀ t ⊆ a, Loose x t → t.card ≤ k)
    (hw : ∃ t ⊆ a, Loose x t ∧ t.card = k) : Exact n k := by
  classical
  let e : Fin n ≃ ↥a := (Fintype.equivFinOfCardEq ((Fintype.card_coe a).trans hc)).symm
  let f : Fin n → α := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have he : ∀ i, f i ∈ a := fun i => (e i).property
  refine ⟨fun i => x (f i),fun i j h => hp _ (he i) _ (he j) (hf.ne h),?_,?_⟩
  · intro s hs
    have sub : s.image f ⊆ a := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact he j
    have hfree : Loose x (s.image f) := by
      intro i hi j hj hn
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      exact hs u hu v hv (fun h => hn (congrArg f h))
    have h := hk _ sub hfree
    rw [Finset.card_image_of_injective s hf] at h
    exact h
  · obtain ⟨t,ht,hl,heq⟩ := hw
    let s := Finset.univ.filter (fun i => f i ∈ t)
    have h : s.image f = t := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hi).2
      · intro hz
        let i := e.symm ⟨z,ht hz⟩
        have hfi : f i = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,ht hz⟩)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hfi.symm ▸ hz⟩,hfi⟩
    refine ⟨s,?_,by rw [← Finset.card_image_of_injective s hf,h,heq]⟩
    intro i hi j hj hn
    exact hl (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2 (hf.ne hn)

theorem exact_family (m : ℕ) : Exact (410*m^2 - 4*m) (128*m^2) := by
  obtain ⟨hc,hp,hk,hw⟩ := Data.exact_square m
  exact exact_relabel (patch (square m)) (realSite Data.pt) hc hp hk hw

theorem finite_witness : Exact 7921054 2473088 ∧ 221 * 2473088 < 69 * 7921054 :=
  ⟨exact_family 139,by decide⟩

open Filter Topology

theorem public_form :
    ∃ c : ℝ, Tendsto (fun n : ℕ =>
      ((sSup {k : ℕ | ∀ x : Fin n → ℝ × ℝ,
        (∀ i j, i ≠ j → 1 ≤ Real.sqrt (((x i).1-(x j).1)^2+((x i).2-(x j).2)^2)) →
        ∃ s : Finset (Fin n), k ≤ s.card ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
          1 < Real.sqrt (((x i).1-(x j).1)^2+((x i).2-(x j).2)^2)} : ℕ):ℝ)/n)
      atTop (𝓝 c) ∧ c ≤ 64/205 ∧ (64:ℝ)/205 < 69/221 := by
  obtain ⟨c,hc,hu,_,hs⟩ := improved_upper
  exact ⟨c,hc,hu,hs⟩

#print axioms exact_family
#print axioms finite_witness
#print axioms public_form
end Coin

end
