import OutEdge
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}


def rest (p u v : V) := D p v ∧ v ≠ u
def occ (p v : V) := wt (front p) (fun i => I (R i p v))
def weight (v : V) := e v + I (High v)

theorem rest_info (m : Small p) (a : absent p u) :
    num (rest p u) = 23 ∧ wt (rest p u) e ≤ num (front p) + 2 := by
  have E := split_num (D p) (fun i => i = u)
  have size : num (fun i => D p i ∧ i = u) = 1 := by
    rw [← num_point u]; exact num_congr (fun _ =>
      ⟨fun h => h.2, fun eq => ⟨eq.symm ▸ a.1.1,eq⟩⟩)
  rw [size,m.size] at E
  have W := splitWt (D p) (fun i => i = u) e
  have z : wt (fun i => D p i ∧ i = u) e = e u :=
    wt_single ⟨a.1.1,rfl⟩ (fun _ h n => False.elim (n h.2))
  rw [z] at W
  change 1 + num (rest p u) = 24 at E
  change e u + wt (rest p u) e = F p at W
  have := outgoing_e m a
  have := weight_bound m a
  have := m.partition
  omega

theorem rest_nn (m : Small p) (a : absent p u) (hv : rest p u v) : 0 ≤ e v := by
  apply byContradiction
  intro neg
  have b : bad p v := ⟨hv.1,by omega⟩
  have size := front_bounds m a
  have bound : num (front p) ≤ inn (D p) v + num (fun i => i = v) := by
    unfold inn num
    rw [← addSum]
    apply monoSum
    intro i
    have H : front p i → (D p i ∧ i ▷ v) ∨ i = v := by
      intro f
      rcases game i v with e|w|w
      · exact .inr e
      · exact .inl ⟨f.1,w⟩
      · exact False.elim (bad_loses m b f w)
    unfold I
    grind
  rw [num_point] at bound
  have kp : 0 < k p v := by unfold k; omega
  exact hv.2 (absent_unique m (bad_absent m b kp) a)

theorem sub_rest (a : absent p u) (fi : front p i) (h : R i p v) : rest p u v :=
  ⟨h.2,fun e => rev (a.2 i fi) (e ▸ h.1)⟩

theorem occ_weight (a : absent p u) (f : V → Int) :
    wt (rest p u) (fun v => occ p v * f v) = wt (front p) (fun i => wt (R i p) f) := by
  unfold occ
  simp only [← wt_rmul]
  rw [wt_swap]
  apply wt_congr
  intro i fi
  rw [← interWt]
  exact wt_eq (fun _ => ⟨fun h => h.2,fun h => ⟨sub_rest a fi h,h⟩⟩)

theorem occ_total (a : absent p u) : wt (rest p u) (occ p) = num (front p) * 11 := by
  have H := occ_weight a (fun _ => 1)
  simp only [wt_const,Int.mul_one] at H
  rw [H,wt_congr (P := front p) (f := fun i => num (R i p)) (g := fun _ => 11)
    (fun _ hi => (frontier hi).2.2),wt_const]

theorem occ_overlap (m : Small p) (fi : front p i) :
    wt (R i p) (occ p) = num (front p) * 5 + 6 := by
  unfold occ
  rw [wt_swap]
  have bd (j : V) (fj : front p j) : wt (R i p) (fun v => I (R j p v)) = 5 + 6*I (j = i) := by
    rw [wt_I]
    by_cases ne : j = i
    · subst j
      rw [Ipos rfl, num_congr (P := fun v => R i p v ∧ R i p v) (Q := R i p)
        (fun _ => and_self_iff), (frontier fi).2.2]; omega
    · rw [Ineg ne, Int.mul_zero, Int.add_zero]
      exact head_meet m.s (frontier fi) (frontier fj) (Ne.symm ne)
  rw [wt_congr bd,wt_add,wt_const,wt_mul,wt_point,Ipos fi,Int.mul_one]

theorem occ_squares (m : Small p) (a : absent p u) :
    wt (rest p u) (fun v => occ p v * occ p v) =
      5*num (front p)*num (front p) + 6*num (front p) := by
  rw [occ_weight a (occ p), wt_congr (P := front p) (f := fun i => wt (R i p) (occ p))
    (g := fun _ => num (front p)*5+6) (fun _ hi => occ_overlap m hi),wt_const]
  grind

theorem occ_lower (m : Small p) (a : absent p u) :
    num (front p) * 10 ≤ wt (rest p u) (fun v => occ p v * e v) ∧
    num (front p) * 18 ≤ wt (rest p u) (fun v => occ p v * weight v) := by
  rw [occ_weight a,occ_weight a]
  constructor
  · exact wt_lower (fun i fi => (m.h i p (frontier fi).2).1)
  · apply wt_lower
    intro i fi
    unfold weight
    rw [wt_add,wt_I]
    exact (m.h i p (frontier fi).2).2

end EP
#print axioms EP.occ_squares
#print axioms EP.occ_lower
#print axioms EP.rest_nn
