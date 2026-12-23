import Grid
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Direct
open Local
variable {i j w u v z : V} {d : Int}


def data (i j : V) : Grid V :=
  ⟨pickList (R i j),pickList (live i j 3),G.beats⟩

theorem point : u ∈ (data i j).pts ↔ R i j u := mem_pick
theorem hit : w ∈ (data i j).rows ↔ live i j 3 w := mem_pick

theorem len (i j w : V) : (data i j).len w = Local.len i j w := cnt_pick _ _
theorem both (i j u v : V) : (data i j).both u v = inside i j u v := cnt_pick _ _
theorem blank (i j : V) : (data i j).blank = Local.blank i j :=
  congrArg ((39 : Int) - ·) (size_pick _)

theorem shape (i j : V) {t : Int} (a : 3 ≤ t) :
    (data i j).shape t = Local.shape i j t := by
  unfold Grid.shape
  simp only [len]
  exact (cnt_pick _ _).trans (Local.same_number i j a)

theorem rate (i j : V) {d : Int} (dd : 3 ≤ d) (P : V → Prop) :
    (data i j).rate d P = kept i j d P := by
  unfold Grid.rate
  simp only [len]
  refine (cnt_pick (live i j 3) _).trans ?_
  apply num_congr
  intro w
  unfold live
  grind

theorem loss (s : S4 V) (t : Tight i j) (dd : 3 ≤ d) (a : R i j u) :
    (data i j).loss d u = er i j d u := by
  change (data i j).rate d (D u) - 20 = _
  rw [rate i j dd, de_one s t a]; omega

theorem surplus (dd : 3 ≤ d) (a : R i j u) (ne : u ≠ v) :
    (data i j).surplus d u v = xr i j d u v := by
  change (data i j).rate d (R u v) + (data i j).both u v - 12 = _
  rw [rate i j dd, de_two a ne,both]; omega

theorem common (a : R i j u) (b : R i j v) (c : R i j z)
    (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v) :
    (data i j).common u v z = num (T u v z) := by
  change cnt (pickList (R i j)) (T u v z) +
    cnt (pickList (live i j 3)) (T u v z) = _
  rw [cnt_pick,cnt_pick]
  have f : num (fun w => live i j 3 w ∧ T u v z w) = Local.cnt i j (T u v z) := by
    apply num_congr
    intro w
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,three_at_least a b c uv zu zv h.2⟩,h.2⟩⟩
  rw [f, Int.add_comm]
  exact decompose _ (fun h => rev a.1 h.1.1) (fun h => rev a.2 h.1.1)

theorem support (s : S4 V) (t : Tight i j) (dd : 3 ≤ d) :
    (data i j).support d = gSum i j d := by
  unfold Grid.support
  refine (cnt_pick (R i j) _).trans ?_
  apply num_congr
  intro u
  by_cases a : R i j u
  · rw [loss s t dd a]; rfl
  · simp [pos,a]

theorem sumLoss (s : S4 V) (t : Tight i j) (dd : 3 ≤ d) :
    (data i j).sumLoss d = jSum i j d := by
  exact (tot_pick (R i j) _).trans (wt_congr (fun _ a => loss s t dd a))

end Direct
end EP
#print axioms EP.Direct.common
#print axioms EP.Direct.support
#print axioms EP.Direct.sumLoss
