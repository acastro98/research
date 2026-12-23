import Global
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}


theorem can_win (s : S4 V) (p : V) : 0 < num (D p) := by
  have b := pair_min s p p
  have d : R p p = D p := by funext; exact propext and_self_iff
  rw [d] at b; omega

theorem at_least_23 (s : S4 V) (p : V) : 23 ≤ num (D p) :=
  min_internal (d := 11) (can_win s p) (fun u _ => pair_min s p u)

theorem covered_degree (s : S4 V) (a : Tight i j) (r : R i j u) : 0 ≤ e u := by
  have nn : 0 ≤ X u (R i j) := wt_nn (fun _ q => local_nonneg s a r q)
  rw [row_local s a r] at nn
  have := L_nn s a u
  omega

theorem local_J (P : V → Prop) (p : V) :
    wt P (fun i => J i p) = wt (D p) (fun v => won P v * e v) := by
  have id (i : V) : J i p = wt (D p) (fun v => I (v ▷ i) * e v) := by
    unfold J
    rw [flipR]
    exact interWt (D p) (D i) e
  rw [wt_congr (P := P) (fun i _ => id i),
    wt_swap P (D p) (fun i v => I (v ▷ i) * e v)]
  apply wt_congr
  intro v _
  rw [wt_rmul, wt_I]
  rfl

theorem at_least_24 (s : S4 V) (hs : H V) (p : V) : 24 ≤ num (D p) := by
  have := at_least_23 s p
  by_cases a : num (D p) = 23
  · have reg (u : V) (hu : D p u) : inn (D p) u = 11 :=
      regular_internal (d := 11) a (fun j _ => pair_min s p j) hu
    have low (i : V) (hi : D p i) : 10 ≤ J i p :=
      (hs i p ⟨diff hi,by rw [flipR]; exact reg i hi⟩).1
    have b := wt_lower low
    rw [a,local_J] at b
    have out (i : V) (hi : D p i) : won (D p) i * e i = 11 * e i := by
      have x := won_identity (D p) i
      rw [Ipos hi,a,reg i hi] at x
      rw [show won (D p) i = 11 by omega]
    rw [wt_congr out,wt_mul] at b
    have lo : num (Out p) * (-1) ≤ X p (Out p) := wt_lower (fun v _ => xbound s p v)
    have ep : e p = -2 := by unfold e; omega
    rw [out_degree,ep] at lo
    have cnt := all_x p
    have u := weight_in p
    rw [x_parts,ep] at cnt
    rw [ep] at u
    omega
  · omega

def k (p i : V) := inn (D p) i - 11
def posK (p i : V) := D p i ∧ 0 < k p i
def front (p i : V) := D p i ∧ k p i = 0
def F (p : V) := wt (D p) e

structure Small (p : V) : Prop where
  s : S4 V
  h : H V
  size : num (D p) = 24

theorem Small.e (m : Small p) : EP.e p = -1 := by unfold EP.e; rw [m.size]; omega

theorem k_nn (s : S4 V) (p i : V) : 0 ≤ k p i := Int.sub_nonneg.mpr (pair_min s p i)
theorem Small.k_sum (m : Small p) : wt (D p) (k p) = 12 := by
  have n := internal (D p)
  unfold k
  rw [wt_sub,wt_const,m.size]
  rw [m.size] at n
  omega

theorem frontier (hi : front p i) : Arc i p := by
  refine ⟨hi.1,diff hi.1,?_⟩
  have hi := hi.2
  unfold k at hi
  rw [inn_pair,flipR] at hi
  omega

theorem Small.partition (m : Small p) : num (front p) + num (posK p) = 24 := by
  have n := split_num (D p) (fun i => k p i = 0)
  rw [m.size] at n
  have E : (fun i => D p i ∧ ¬k p i = 0) = posK p := by
    funext i; apply propext
    have := k_nn m.s p i
    unfold posK; grind
  rw [E] at n
  exact n

theorem Small.k_restrict (m : Small p) : wt (posK p) (k p) = 12 := by
  have n := splitWt (D p) (fun i => 0 < k p i) (k p)
  rw [m.k_sum] at n
  have E : wt (fun i => D p i ∧ ¬ 0 < k p i) (k p) = 0 := by
    rw [wt_congr (P := fun i => D p i ∧ ¬ 0 < k p i) (f := k p) (g := fun _ => 0)
      (by intro i hi; have := k_nn m.s p i; have := hi.2; dsimp only; omega),
      wt_const,Int.mul_zero]
  rw [E,Int.add_zero] at n
  exact n

theorem Small.sizes (m : Small p) : num (posK p) ≤ 12 ∧ 12 ≤ num (front p) := by
  have ge : num (posK p) * 1 ≤ wt (posK p) (k p) :=
    wt_lower (fun _ hi => hi.2)
  rw [m.k_restrict] at ge
  have := m.partition
  omega

end EP
#print axioms EP.at_least_24
#print axioms EP.Small.sizes
