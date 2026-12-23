import Losers
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j p u v y : V}

def Dist (i j p : V) := Quiet p ∧ (p ▷ i ∧ j ▷ p ∨ p ▷ j ∧ i ▷ p)
def Label (i j u : V) := Tight i j ∧ Q u ∧ R i j u
def Used (u : V) := ∃ i j, Label i j u
def free (u i : V) := D u i ∧ ¬Quiet i
def d (u : V) := num (free u)

theorem no_quiet_endpoint (h : Base V) (a : Tight i j) : ¬Quiet i :=
  fun q => (quiet_clean h q).2 j a

theorem dist_many (h : Base V) (a : Tight i j) : 5 ≤ num (Dist i j) := by
  have count : num (Quiet (V := V)) ≤ lows (R i j) + num (Victims i j) + num (Dist i j) := by
    unfold lows num
    rw [← addSum, ← addSum]
    apply monoSum
    intro k
    have cover : Quiet k → (R i j k ∧ Low k) ∨ Victims i j k ∨ Dist i j k := by
      intro q
      have ni : k ≠ i := fun e => no_quiet_endpoint h a (e ▸ q)
      have nj : k ≠ j := fun e => no_quiet_endpoint h a.symm (e ▸ q)
      rcases G.total ni with m|m <;> rcases G.total nj with n|n
      · exact .inl ⟨⟨m,n⟩,q.1⟩
      · exact .inr (.inr ⟨q,.inl ⟨m,n⟩⟩)
      · exact .inr (.inr ⟨q,.inr ⟨n,m⟩⟩)
      · exact .inr (.inl ⟨m,n⟩)
    unfold I
    grind
  rw [local_lows h a, common_out a.1, tightX a] at count
  have := h.mn i
  have := h.mn j
  have := H_range h a
  have := quiet_min h
  omega

theorem dist_three (h : Base V) (a : Tight i j) (dp : Dist i j p) :
    3 ≤ X p (R i j) := by
  rcases dp with ⟨q,b|b⟩
  · have := distinguish_X h.s a q.1 b.1 b.2
    have := (h.h i j a).1
    omega
  · have v := distinguish_X h.s a.symm q.1 b.1 b.2
    rw [flipR j i] at v
    have := (h.h j i a.symm).1
    omega

theorem has_label (h : Base V) (a : Tight i j) : ∃ u, Label i j u := by
  obtain ⟨p,dp⟩ := pick (P := Dist i j) (by have := dist_many h a; omega)
  apply byContradiction
  intro no
  have E : X p (R i j) ≤ num (R i j) * 0 := by
    apply wt_upper
    intro k hk
    apply byContradiction
    intro n
    exact no ⟨k,a,positive_Q h dp.1 (by omega),hk⟩
  rw [Int.mul_zero] at E
  have := dist_three h a dp
  omega

theorem label_unique (h : Base V) (a : Label i j u) (b : Label i j v) : u = v := by
  apply byContradiction
  intro ne
  have e := Q_com a.2.1 b.2.1
  have xs := xoff ne
  have px := local_pair_bound h.s a.1 a.2.2 b.2.2
  have py := local_pair_bound h.s a.1 b.2.2 a.2.2
  rw [xflip] at py
  have := bonus_two h ne
  have := active_bound h
  have := quiet_size h
  have := bonus_nn h
  omega

theorem label_row (h : Base V) (a : Label i j u) (q : Quiet p) :
    X p (R i j) = x p u := by
  apply wt_single (f := x p) a.2.2
  intro v hv ne
  have := quiet_nn h q v
  apply byContradiction
  intro n
  exact ne (label_unique h ⟨a.1,positive_Q h q (by omega),hv⟩ a)

theorem used_Q (a : Used u) : Q u := by
  obtain ⟨i,j,a⟩ := a; exact a.2.1

theorem free_size (h : Base V) (q : Q u) :
    d u = num (Active (V := V)) - bonus V - 1 + e u := by
  have E := split_num (D u) Quiet
  have z : num (fun i => D u i ∧ Quiet i) = num (Quiet (V := V)) :=
    num_congr (fun i => ⟨fun h => h.2,fun r => ⟨q i r,r⟩⟩)
  rw [z, degree, quiet_size h] at E
  change _ + d u = _ at E
  omega

theorem free_bound (h : Base V) (q : Q u) : d u ≤ num (Active (V := V)) := by
  rw [free_size h q]; have := bonus_one h u; omega

end EP
#print axioms EP.label_unique
#print axioms EP.free_bound
