import Miss
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}


theorem row_inn (P : V → Prop) (i j : V) :
    wt P (δ i j) = wt P (inn (R i j)) - num P * 5 - 6*(I (P i) + I (P j)) := by
  unfold δ
  rw [wt_sub,wt_sub,wt_const,wt_mul,wt_add,wt_point,wt_point]

theorem incoming_zero (s : S4 V) (a : Arc i p) (b : Arc j p) (r : R j p u) :
    δ i p u = 0 := by
  by_cases ne : i = j
  · subst j; exact delta_zero s a.2 r
  have meet := head_meet s a b ne
  have E : wt (R i p) (inn (R j p)) + wt (R j p) (inn (R i p)) =
      num (R i p) * num (R j p) - inside i p j p := wins_sum (R i p) (R j p)
  rw [a.2.2,b.2.2,meet] at E
  have hi := row_inn (R j p) i p
  have hj := row_inn (R i p) j p
  rw [b.2.2,Ineg (selfR j p)] at hi
  rw [a.2.2,Ineg (selfR i p)] at hj
  have plus : I (R j p i) + I (R i p j) = 1 := by
    rcases G.total ne with w|w
    · rw [Ipos (show R j p i from ⟨w,a.1⟩),
        Ineg (show ¬R i p j from fun t => rev w t.1)]; omega
    · rw [Ipos (show R i p j from ⟨w,b.1⟩),
        Ineg (show ¬R j p i from fun t => rev w t.1)]; omega
  have nn : 0 ≤ wt (R i p) (δ j p) := wt_nn (fun v _ => delta_nn s b.2 v)
  have := delta_nn s a.2 u
  have := leWt (f := δ i p) (fun v _ => delta_nn s a.2 v) r
  omega

theorem positive_entry {P : V → Prop} {f : V → Int} (pos : 0 < wt P f) :
    ∃ k, P k ∧ 0 < f k := by
  apply byContradiction
  intro no
  have ub : wt P f ≤ num P * 0 := by
    apply wt_upper
    intro k pk
    apply byContradiction
    intro n; exact no ⟨k,pk,by omega⟩
  rw [Int.mul_zero] at ub
  omega

theorem incoming_positive (m : Small p) : ∃ i u, front p i ∧ D p u ∧ 0 < δ i p u := by
  obtain ⟨j,a⟩ := pick (P := Arc p) (by have := many_outgoing m; have := F_bound m; omega)
  obtain ⟨i,f,r⟩ := pick_out (P := front p) (Q := R p j)
    (by rw [a.2.2]; have := m.sizes; omega)
  have b := frontier f
  have ne : i ≠ j := by intro e; subst i; exact rev a.1 b.1
  have w : j ▷ i := (G.total ne).resolve_left (fun x => r ⟨b.1,x⟩)
  have hh := cycle_cost m.s b a w
  have := ab4 m.s m.h a.2
  have nn : 0 ≤ B p j := L_nn m.s a.2 j
  obtain ⟨u,de,pos⟩ := positive_entry (P := D p) (f := δ i p) (by change 0 < B i p; omega)
  exact ⟨i,u,f,de,pos⟩

theorem absent_exists (m : Small p) : ∃ u, absent p u := by
  obtain ⟨i,u,fi,dp,z⟩ := incoming_positive m
  have ai := frontier fi
  have kp : 0 < k p u := by
    have := k_nn m.s p u
    apply byContradiction
    intro n
    have bu := frontier (show front p u from ⟨dp,by omega⟩)
    by_cases ne : i = u
    · subst u
      rw [δ, innL ai.2, Ipos rfl, Ineg ai.2.1] at z
      omega
    have ss : inn (R i p) u = 5 := by
      rw [← head_meet m.s ai bu ne]
      exact num_congr (fun _ => ⟨fun h => ⟨h.1,h.2,h.1.2⟩,fun h => ⟨h.1,h.2.1⟩⟩)
    rw [δ,ss,Ineg (Ne.symm ne), Ineg (diff bu.1)] at z
    omega
  refine ⟨u,⟨dp,kp⟩,?_⟩
  intro j f
  have ne : j ≠ u := by intro e; subst j; have := f.2; omega
  apply (G.total ne).resolve_right
  intro w
  have := incoming_zero m.s ai (frontier f) (show R j p u from ⟨w,dp⟩)
  omega

end EP
#print axioms EP.absent_exists
