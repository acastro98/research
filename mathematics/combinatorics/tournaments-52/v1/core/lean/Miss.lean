import Small
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}


def absent (p u : V) := posK p u ∧ ∀ i, front p i → i ▷ u
def bad (p u : V) := D p u ∧ e u < 0

theorem absent_misses (m : Small p) (a : absent p u) :
    k p u = 13 - num (posK p) ∧ ∀ j, posK p j → j ≠ u → k p j = 1 := by
  have more : num (front p) ≤ inn (D p) u :=
    num_le (fun i f => ⟨f.1,a.2 i f⟩)
  have size := m.partition
  let f := fun v => k p v - 1
  have nn (v : V) (q : posK p v) : 0 ≤ f v := by
    have := q.2
    unfold f; omega
  have total : wt (posK p) f = 12 - num (posK p) := by
    unfold f; rw [wt_sub,wt_const,m.k_restrict,Int.mul_one]
  have bd := leWt nn a.1
  rw [total] at bd
  have kx : k p u = 13 - num (posK p) := by
    change k p u - 1 ≤ _ at bd
    unfold k at *
    omega
  refine ⟨kx,?_⟩
  intro j hj ne
  let A := fun v => posK p v ∧ v ≠ u
  have one : wt (fun v => posK p v ∧ v = u) f = f u :=
    wt_single ⟨a.1,rfl⟩ (fun _ x n => False.elim (n x.2))
  have split := splitWt (posK p) (fun v => v = u) f
  rw [total, one] at split
  have zj : f j ≤ wt A f := leWt (P := A) (f := f) (fun _ hv => nn _ hv.1) ⟨hj,ne⟩
  change f u + wt A f = _ at split
  have eq : f u = 12 - num (posK p) := by unfold f; omega
  have := nn j hj
  change k p j - 1 ≤ _ at zj
  change 0 ≤ k p j - 1 at this
  omega

theorem absent_in (m : Small p) (a : absent p u) :
    inn (D p) u = num (front p) := by
  have := (absent_misses m a).1
  have := m.partition
  unfold k at *
  omega

theorem absent_beats (m : Small p) (a : absent p u) (b : posK p v) (ne : u ≠ v) :
    u ▷ v := by
  apply (G.total ne).resolve_right
  intro w
  have n : ¬ front p v := by
    intro f; have := f.2; have := b.2; omega
  have B : num (fun i => front p i ∨ i = v) ≤ inn (D p) u := by
    apply num_le
    intro i r
    rcases r with r|r
    · exact ⟨r.1,a.2 i r⟩
    · subst i; exact ⟨b.1,w⟩
  rw [one_more n,absent_in m a] at B
  omega

theorem absent_unique (m : Small p) (a : absent p u) (b : absent p v) : u = v := by
  apply byContradiction
  intro n
  exact rev (absent_beats m a b.1 n) (absent_beats m b a.1 (Ne.symm n))

theorem bad_loses (m : Small p) (b : bad p u) (f : front p i) : ¬u ▷ i := by
  intro w
  have := covered_degree m.s (frontier f).2 (show R i p u from ⟨w,b.1⟩)
  have := b.2
  omega

theorem bad_absent (m : Small p) (b : bad p u) (kpos : 0 < k p u) : absent p u := by
  refine ⟨⟨b.1,kpos⟩,?_⟩
  intro i f
  have n : i ≠ u := by
    intro e; subst i; have := f.2; omega
  exact (G.total n).resolve_right (bad_loses m b f)

theorem bad_count (m : Small p) : num (bad p) ≤ 2 := by
  have split := split_num (bad p) (fun i => 0 < k p i)
  have left : num (fun i => bad p i ∧ 0 < k p i) ≤ 1 :=
    num_unique (fun _ _ b c => absent_unique m (bad_absent m b.1 b.2) (bad_absent m c.1 c.2))
  have right : num (fun i => bad p i ∧ ¬ 0 < k p i) ≤ 1 := by
    apply num_unique
    intro i j a b
    have f (v : V) (q : bad p v ∧ ¬ 0 < k p v) : front p v := by
      have := k_nn m.s p v
      have := q.2
      exact ⟨q.1.1,by omega⟩
    apply byContradiction
    intro ne
    exact (G.total ne).elim (bad_loses m a.1 (f j b)) (bad_loses m b.1 (f i a))
  omega

theorem F_bound (m : Small p) : 8 ≤ F p := by
  obtain ⟨i,f⟩ := pick (P := front p) (by have := m.sizes; omega)
  have je := (m.h i p (frontier f).2).1
  let rest := fun v => D p v ∧ ¬ D i v
  have low (v : V) (r : rest v) : (-1)*I (bad p v) ≤ e v := by
    have h := at_least_24 m.s m.h v
    rw [degree] at h
    by_cases b : e v < 0
    · rw [Ipos (show bad p v from ⟨r.1,b⟩)]; omega
    · have := Inonneg (bad p v); omega
  have h := wt_le (g := e) low
  rw [wt_mul, wt_I] at h
  have := num_le (P := fun v => rest v ∧ bad p v) (Q := bad p) (fun _ z => z.2)
  have := bad_count m
  have d := splitWt (D p) (D i) e
  have eq : (fun v => D p v ∧ D i v) = R i p := flipR p i
  rw [eq] at d
  change J i p + wt rest e = F p at d
  omega

theorem many_outgoing (m : Small p) : F p ≤ num (Arc p) := by
  have pt (j : V) (pj : Out p j) : (-1) * I (Arc p j) ≤ x p j := by
    by_cases a : Arc p j
    · rw [Ipos a,tightX a.2]; omega
    · rw [Ineg a,Int.mul_zero]
      exact nonnegX m.s (fun b => a ⟨pj,b⟩)
  have K := wt_le (g := x p) pt
  rw [wt_mul, wt_I] at K
  change _ ≤ X p (Out p) at K
  have := num_le (P := fun v => Out p v ∧ Arc p v) (Q := Arc p) (fun _ z => z.2)
  have all := all_x p
  have w := weight_in p
  rw [x_parts,m.e] at all
  rw [m.e] at w
  unfold F
  omega

end EP
#print axioms EP.many_outgoing
#print axioms EP.absent_misses
#print axioms EP.F_bound
