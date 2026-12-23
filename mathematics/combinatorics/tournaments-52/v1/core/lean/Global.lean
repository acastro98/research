import Used
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j u v p y : V}

theorem another_label (h : Base V) (a : Label p j u) (lo : Low p) :
    ∃ v, Used v ∧ v ▷ p ∧ v ≠ u := by
  obtain ⟨y,q,yj,py⟩ := clean_distinguish h a
  have E := label_row h a q
  have three := dist_three h a.1 (p := y) ⟨q,.inr ⟨yj,py⟩⟩
  have big : x y u ≤ X y (D p) :=
    leWt (f := x y) (P := D p) (fun v _ => quiet_nn h q v) a.2.2.1
  have J := count_x p y (diff py) lo q.1
  have nn := quiet_nn h q p
  rw [xflip] at nn
  have neg : X p (D y) ≤ -3 := by omega
  have witness : ∃ k, D y k ∧ x p k < 0 := by
    apply byContradiction
    intro no
    have H : 0 ≤ X p (D y) := by
      apply wt_nn
      intro k ky
      apply byContradiction
      intro n
      exact no ⟨k,ky,by omega⟩
    omega
  obtain ⟨k,ky,n⟩ := witness
  have ti := negTight h.s n
  obtain ⟨v,l⟩ := has_label h ti
  have sc := victim_X h.s ti q.1 py ky
  rw [label_row h l q] at sc
  refine ⟨v,⟨p,k,l⟩,l.2.2.1,?_⟩
  intro eq; subst v; omega

theorem two_labels (h : Base V) (ap : Active p) :
    ∃ u v, Used u ∧ Used v ∧ u ▷ p ∧ v ▷ p ∧ u ≠ v := by
  obtain ⟨lo,j,a⟩ := ap
  obtain ⟨u,l⟩ := has_label h a.2
  obtain ⟨v,lv,w,n⟩ := another_label h l lo
  exact ⟨u,v,⟨p,j,l⟩,lv,l.2.2.1,w,Ne.symm n⟩

theorem used_beats (h : Base V) (ap : Active p) (lu : Used u) : u ▷ p := by
  obtain ⟨v,w,lv,lw,vp,wp,n⟩ := two_labels h ap
  rcases num_le_two (Q_bound h) (used_Q lv) (used_Q lw) (used_Q lu) n with e|e
  · subst u; exact vp
  · subst u; exact wp

theorem tight_tail_free (h : Base V) (lu : Used u) (lv : Used v) (ne : u ≠ v)
    (ap : Active p) (mi : Mark i p) : free u i ∨ free v i := by
  have nq := tail_not_quiet mi.1
  have ni : u ≠ i := by
    intro e; subst u; exact no_used_tight h lu p mi.1.2
  have nj : v ≠ i := by
    intro e; subst v; exact no_used_tight h lv p mi.1.2
  rcases G.total ni with ui|ui
  · rcases G.total nj with vi|vi
    · have a : Label i p u := ⟨mi.1.2,used_Q lu,ui,used_beats h ap lu⟩
      have b : Label i p v := ⟨mi.1.2,used_Q lv,vi,used_beats h ap lv⟩
      exact False.elim (ne (label_unique h a b))
    · exact .inr ⟨vi,nq⟩
  · exact .inl ⟨ui,nq⟩

theorem contradiction52 (h : Base V) (a : Tight i j) : False := by
  have pos := active_pos h a
  obtain ⟨p,ap⟩ := pick pos
  obtain ⟨u,v,lu,lv,_,_,ne⟩ := two_labels h ap
  have f : wt (Active (V := V)) recv ≤ num (fun i => free u i ∨ free v i) :=
    mark_count h.s h.h (fun _ _ q m => tight_tail_free h lu lv ne q m)
  have bd : num (Active (V := V)) * 3 ≤ wt (Active (V := V)) recv := by
    apply wt_lower
    intro y ay
    have := recv_bound h.s h.h ay
    have := Inonneg (Emits y)
    omega
  have cnt := num_union (free u) (free v)
  have := num_nn (fun i => free u i ∧ free v i)
  have := free_bound h (used_Q lu)
  have := free_bound h (used_Q lv)
  change _ + _ = d u + d v at cnt
  omega

-- These four inputs are explicit. Only the independent computations and the
-- separate minimum-degree implication can supply the last three here.
theorem global52 (s : S4 V) (localH : H V) (minDeg : ∀ i : V, 25 ≤ num (D i))
    (tight : ∃ i j : V, i ≠ j ∧ num (R i j) = 11) : False := by
  obtain ⟨i,j,r⟩ := tight
  have hb : Base V := ⟨s, localH, fun i => Int.sub_nonneg.mpr (minDeg i)⟩
  exact contradiction52 hb (i := i) (j := j) r

end EP
#print EP.S4
#print EP.H
#print EP.Game
#check EP.global52
#print axioms EP.global52
