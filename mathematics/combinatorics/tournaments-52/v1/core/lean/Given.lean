import Ranks
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

namespace Mask

-- Literal integer-mask system, plus facts from the complete schedule and
-- regularity proof. No use of the particular numerical search.
structure Instance where
  s : State
  d : Int
  r : Int
  c : Int
  a : Int
  b : Int
  K : Nat
  M : Mass
  ok : System11 s d r c a b K M
  km : K ∈ words
  reg : Regular s
  sched : scheduled d r c a b (weight K)

set_option maxHeartbeats 600000 in
theorem parameter_bounds {d r c a b h : Int} (o : scheduled d r c a b h) :
    (d=3 ∨ d=4 ∧ c=1 ∧ r=0) ∧ 0 ≤ r ∧ 1 ≤ h ∧ h ≤ 11 := by
  unfold scheduled at o
  omega

namespace Instance

variable (D : Instance) {m z i j k : Nat}

def f := 39-D.r-D.c-D.a-D.b
def drop := D.d-3
def n := 39-D.r-D.drop
def mu (m : Nat) := D.M m * I (D.d ≤ weight m)
def kept (z : Nat) := incidence words D.mu id z
def raw (z : Nat) := incidence words D.M id z
def core (z : Nat) := incidence cols (fun _ => 1) (wins D.s) z
def e (i : Nat) := D.kept i - 20
def x (p : Nat) := D.kept p + D.core p - 12
def t (u : Nat) := D.raw u + D.core u - 5

theorem mode : D.d=3 ∨ D.d=4 ∧ D.c=1 ∧ D.r=0 := (parameter_bounds D.sched).1
theorem shape : 0 ≤ D.r ∧ 1 ≤ weight D.K ∧ weight D.K ≤ 11 := (parameter_bounds D.sched).2
theorem du : D.drop=0 ∨ D.drop=1 := by
  have := D.mode
  unfold drop
  omega
theorem lo (h : m ∈ words) : 0 ≤ D.M m := (D.ok.domain m h).1
theorem mu_le (h : m ∈ words) : 0 ≤ D.mu m ∧ D.mu m ≤ D.M m := by
  have := D.lo h
  unfold mu
  rcases I01 (D.d ≤ weight m) with a|a <;> rw [a] <;> simp [*]

theorem length (h : m ∈ words) (p : 0 < D.M m) :
    weight m=3 ∨ weight m=4 ∨ weight m=5 ∨ weight m=6 := by
  have := D.ok.range _ h p
  omega

theorem n_kept (z : Nat) :
    D.kept z = sum D.M (fun m => D.d ≤ weight m ∧ sub z m) := by
  simp only [kept,incidence,mu,id_eq,sum,Iand,Int.mul_assoc]
theorem n_raw (z : Nat) :
    D.raw z = sum D.M (fun m => sub z m) := rfl
theorem n_core (z : Nat) :
    D.core z = cnt cols (fun m => sub z (wins D.s m)) := by
  simp only [core,incidence,Int.one_mul,cnt]

theorem one_core (h : weight z = 1) : D.core z = 5 := by
  obtain ⟨i,hi,a⟩ := single h
  rw [n_core,←D.reg.pre i hi]
  simp only [cnt,a,win_bit _ _ hi]

theorem core_decr (h : sub i z) : D.core z ≤ D.core i := by
  rw [n_core,n_core]
  unfold cnt
  exact tot_mono cols (fun _ _ => Imono h.chain)

theorem sub_top (h : 0 < weight z) : D.core z ≤ 5 := by
  obtain ⟨i,hi,u⟩ := nonzero h
  have q : sub (insert 0 i) z := by
    intro k hk a
    rcases (add_iff _ _ hk).mp a with a | rfl
    · simp [has] at a
    · exact u
  have b := D.core_decr q
  rw [D.one_core (z:=insert 0 i) (by rw [add_size hi (by simp [has]),zero];rfl)] at b
  exact b

theorem one_support (h : weight z = 1) :
    0 ≤ D.e z ∧ (sub z D.K ↔ 0 < D.e z) := by
  obtain ⟨i,hi,a⟩ := single h
  simp only [e,n_kept,a]
  exact D.ok.support i hi

theorem two_support (w : z ∈ words) (h : weight z = 2) :
    0 ≤ D.x z ∧ (0 < D.x z → sub z D.K) := by
  obtain ⟨i,hi,j,hj,ne,u⟩ := pair w h
  have q : D.x z = extra D.s D.M D.d i j := by
    simp only [x,n_kept,n_core,u,win_bit _ _ hi,win_bit _ _ hj,extra,paired]
  have r : extra D.s D.M D.d i j = extra D.s D.M D.d j i := by
    simp only [extra,paired,and_comm]
  have B := D.ok.pairs i hi j hj ne
  have C := D.ok.pairs j hj i hi (Ne.symm ne)
  rw [q,u]
  exact ⟨B.1,fun v => ⟨B.2 v,C.2 (r ▸ v)⟩⟩

theorem three_support (w : z ∈ words) (h : weight z = 3) : 0 ≤ D.t z := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ki,kj,u⟩ := triple w h
  have q : D.t z = slack D.s D.M i j k := by
    simp only [t,n_raw,n_core,u,win_bit _ _ hi,win_bit _ _ hj,win_bit _ _ hk,slack,joined3]
    rw [Int.add_comm]
  rw [q]
  exact D.ok.triples i hi j hj k hk ij ki kj

theorem raw_max (z : Nat) : D.raw z ≤ 39 := by
  have h : D.raw z ≤ tot words D.M := by
    unfold raw incidence
    apply tot_mono words
    intro m hm
    have := D.lo hm
    rcases I01 (sub z (id m)) with a|a <;> rw [a] <;> simp [*]
  rw [D.ok.count] at h
  have := D.shape
  omega
theorem kept_max (z : Nat) : D.kept z ≤ 39 := by
  apply Int.le_trans _ (D.raw_max z)
  unfold kept raw incidence
  apply tot_mono words
  intro m hm
  rcases I01 (sub z (id m)) with a|a <;> rw [a] <;> simp [(D.mu_le hm).2]

theorem two_max (h : weight z = 2) : D.x z ≤ 39 := by
  have := D.kept_max z
  have := D.sub_top (z:=z) (by omega)
  unfold x
  omega
theorem three_max (h : weight z = 3) : D.t z ≤ 39 := by
  have := D.raw_max z
  have := D.sub_top (z:=z) (by omega)
  unfold t
  omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.three_max
