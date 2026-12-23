import Triples
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


variable {i j k p a b : V}

theorem wt_extra_in {P Q : V → Prop} {f : V → Int} (hn : ∀ u, 0 ≤ f u) {u : V}
    (sub : ∀ v, P v → Q v) (hu : Q u) (hp : ¬ P u) :
    wt P f + f u ≤ wt Q f := by
  calc
    _ ≤ wt (fun v => P v ∨ v = u) f := by
      rw [← pointSum u f]
      unfold wt
      rw [← addSum]
      apply monoSum
      intro v
      by_cases ne : v = u
      · subst v; simp [I,hp]
      · simp [I,ne]
    _ ≤ _ := wt_mono (fun v hv => hv.elim (sub v) (fun e => e.symm ▸ hu)) (fun v _ => hn v)

theorem overlap (t : Tight i j) (u : Tight a b)
    (hi : ¬ R a b i) (hj : ¬ R a b j) (ha : ¬ R i j a) (hb : ¬ R i j b) :
    wt (R a b) (δ i j) + wt (R i j) (δ a b) + inside i j a b = 11 := by
  have E : wt (R a b) (inn (R i j)) + wt (R i j) (inn (R a b)) =
      num (R a b) * num (R i j) - num (fun k => R a b k ∧ R i j k) :=
    wins_sum (R a b) (R i j)
  rw [win_adj,win_adj (R i j) (R a b),row_won _ u,row_won _ t,inter (R a b) (R i j),
    t.2,u.2,Ineg hi,Ineg hj,Ineg ha,Ineg hb] at E
  unfold inside
  omega

theorem overlap_out (t : Arc i j) (u : Arc i k) :
    wt (R i k) (δ i j) + wt (R i j) (δ i k) + inn (R i j) k = 11 := by
  have hi := overlap t.2 u.2 (selfL i k) (fun r => rev t.1 r.1)
    (selfL i j) (fun r => rev u.1 r.1)
  have he : inside i j i k = inn (R i j) k :=
    num_congr (fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.1,h.2⟩⟩)
  rwa [he] at hi

theorem ab4 (s : S4 V) (hs : H V) (h : Tight i j) :
    A i j + B i j ≤ 4 := by
  have := defect_le s h
  have := (hs i j h).1
  omega

theorem ab_out (s : S4 V) (hs : H V) (t : Arc i j) (u : Arc i k) (w : j ▷ k) :
    B i j + B i k ≤ 2 := by
  have a : wt (R i k) (δ i j) ≤ A i j :=
    wt_mono (P := R i k) (Q := D i) (fun _ h => h.1) (fun x _ => delta_nn s t.2 x)
  have a' : wt (R i j) (δ i k) ≤ A i k :=
    wt_mono (P := R i j) (Q := D i) (fun _ h => h.1) (fun x _ => delta_nn s u.2 x)
  have he := overlap_out t u
  have H := wt_extra (P := fun x => D i x ∨ D j x) (delta_nn s t.2)
    (k := k) (fun e => e.elim (rev u.1) (rev w))
  rw [← defect_pair s t.2,delta_total t.2,δ,Ineg (Ne.symm (diff u.1)),Ineg (Ne.symm (diff w))] at H
  have := (hs i j t.2).1
  have := ab4 s hs u.2
  omega

def Mark (i j : V) := Arc i j ∧ 2 ≤ B i j
def Emits (i : V) := ∃ j, Mark i j

theorem mark_unique (s : S4 V) (hs : H V) (p : V) : num (Mark p) ≤ 1 := by
  apply num_unique
  intro i j mi mj
  obtain ⟨ai,bi⟩ := mi
  obtain ⟨aj,bj⟩ := mj
  rcases game i j with n|w|w
  · exact n
  · have := ab_out s hs ai aj w; omega
  · have := ab_out s hs aj ai w; omega

theorem cycle_cost (s : S4 V) (t : Arc i p) (u : Arc p j) (w : j ▷ i) :
    6 ≤ B i p + A p j := by
  have h := overlap t.2 u.2 (fun r => rev w r.2) (selfL p j)
    (selfR i p) (fun r => rev u.1 r.2)
  have he : inside i p p j = inn (R p j) i :=
    num_congr (fun _ => ⟨fun r => ⟨r.2,r.1.1⟩,fun r => ⟨⟨r.2,r.1.1⟩,r.1⟩⟩)
  rw [he] at h
  have a : wt (R p j) (δ i p) ≤ B i p :=
    wt_mono (P := R p j) (Q := D p) (fun _ r => r.1) (fun x _ => delta_nn s t.2 x)
  have b : wt (R i p) (δ p j) + δ p j i ≤ A p j :=
    wt_extra_in (P := R i p) (Q := D p) (delta_nn s u.2) (fun _ r => r.2)
      t.1 (selfL i p)
  rw [δ, Ineg (diff t.1), Ineg (Ne.symm (diff w))] at b
  omega

theorem head_meet (s : S4 V) (t : Arc i p) (u : Arc j p) (ne : i ≠ j) :
    inside i p j p = 5 := by
  rcases G.total ne with w|w
  · rw [← tight_reg s u.2 (show R j p i from ⟨w,t.1⟩)]
    exact num_congr (fun _ => ⟨fun r => ⟨r.2,r.1.1⟩,fun r => ⟨⟨r.2,r.1.2⟩,r.1⟩⟩)
  · rw [← tight_reg s t.2 (show R i p j from ⟨w,u.1⟩)]
    exact num_congr (fun _ => ⟨fun r => ⟨r.1,r.2.1⟩,fun r => ⟨r.1,r.2,r.1.2⟩⟩)

end EP
#print axioms EP.mark_unique
#print axioms EP.cycle_cost
#print axioms EP.head_meet
