import Overlap
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


structure Base (A : Type) [Game A] : Prop where
  s : S4 A
  h : H A
  mn : ∀ i : A, 0 ≤ e i

def Active (p : V) := Low p ∧ ∃ j, Arc p j
def Quiet (p : V) := Low p ∧ ¬ Active p
def Clean (p : V) := Low p ∧ ∀ i, ¬ Tight p i
def recv (p : V) := num (fun i => Mark i p)
def tails (p i : V) := Arc i p
def t (p : V) := num (tails p)
def bonus (A : Type) [Game A] := 26 - num (High (V := A))
variable {i j k p : V}

theorem quiet_no_out (q : Quiet p) (j : V) : ¬ Arc p j :=
  fun a => q.2 ⟨q.1,j,a⟩
theorem quiet_nonneg (s : S4 V) (q : Quiet p) (w : p ▷ j) : 0 ≤ x p j :=
  nonnegX s (fun a => quiet_no_out q j ⟨w,a⟩)

theorem recv_aux (s : S4 V) (hs : H V) (lo : Low p) (a : Arc p j) :
    7 - A p j ≤ recv p := by
  let Y := fun i => D p i ∧ ¬ R p j i
  have E := splitWt (D p) (R p j) (x p)
  have cut : (fun i => D p i ∧ R p j i) = R p j := by
    funext; exact propext ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  rw [cut] at E
  change X p (R p j) + wt Y (x p) = X p (D p) at E
  rw [tail_X a, show e p = 0 from lo, low_in lo] at E
  have bound : 0 ≤ wt Y (x p) + recv p := by
    unfold wt recv num
    rw [← addSum]
    apply sumNonneg
    intro i
    dsimp only
    by_cases b : Y i
    · rw [Ipos b,Int.one_mul]
      have ip : i ▷ p := b.1
      by_cases neg : x p i < 0
      · have ji : j ▷ i := by
          rcases game i j with u|u|u
          · subst i; exact False.elim (rev ip a.1)
          · exact False.elim (b.2 ⟨ip,u⟩)
          · exact u
        have ai : Arc i p := ⟨ip,(negTight s neg).symm⟩
        have cy := cycle_cost s ai a ji
        have bound := ab4 s hs a.2
        have nn : 0 ≤ B p j := L_nn s a.2 j
        have m : Mark i p := ⟨ai,by omega⟩
        rw [Ipos m]
        have := xbound s p i
        omega
      · have := Inonneg (Mark i p); omega
    · rw [Ineg b,Int.zero_mul,Int.zero_add]; exact Inonneg _
  omega

theorem recv_bound (s : S4 V) (hs : H V) (act : Active p) :
    3 + 2*I (Emits p) ≤ recv p := by
  by_cases em : Emits p
  · rw [Ipos em]
    obtain ⟨j,a,b⟩ := em
    have := recv_aux s hs act.1 a
    have := ab4 s hs a.2
    omega
  · rw [Ineg em]
    obtain ⟨lo,j,a⟩ := act
    have := recv_aux s hs lo a
    have := ab4 s hs a.2
    have nn : 0 ≤ B p j := L_nn s a.2 j
    omega

theorem mark_count (s : S4 V) (hs : H V) {Z P : V → Prop}
    (m : ∀ i j, Z j → Mark i j → P i) : wt Z recv ≤ num P := by
  unfold recv num wt
  simp only [← mulSum]
  rw [swapSum]
  apply monoSum
  intro i
  change wt Z (fun j => I (Mark i j)) ≤ I (P i)
  rw [wt_I]
  by_cases pi : P i
  · rw [Ipos pi]
    exact Int.le_trans (num_le (Q := Mark i) (fun _ z => z.2)) (mark_unique s hs i)
  · rw [Ineg pi,num_zero (by intro j h; exact pi (m i j h.1 h.2))]
    exact Int.le_refl _

theorem active_bound (h : Base V) : 3 * num (Active (V := V)) ≤ 26 - bonus V := by
  let P := fun i : V => Active i ∧ Emits i
  have r : wt (Active (V := V)) recv ≤ num (fun i : V => High i ∨ P i) := by
    apply mark_count h.s h.h
    intro i j _ m
    by_cases hi : High i
    · exact .inl hi
    · have lo : Low i := by
        have := h.mn i; unfold High at hi; unfold Low; omega
      exact .inr ⟨⟨lo,j,m.1⟩,j,m⟩
  have bd := wt_le (g := recv) (P := Active (V := V)) (fun _ ha => recv_bound h.s h.h ha)
  rw [wt_add, wt_const, wt_mul, wt_I] at bd
  have hu := num_union High P
  have := num_nn (fun i => High i ∧ P i)
  have := num_nn P
  unfold bonus
  unfold P at *
  omega

end EP
#print axioms EP.active_bound
