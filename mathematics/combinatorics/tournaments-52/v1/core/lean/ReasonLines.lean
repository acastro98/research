import ReasonLocal
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Audit.Mask
open EP.Flag EP.Direct EP.Audit.Mask.Instance
variable {D : Instance} {R : Task11} {B : Box11}
variable {i p m u : Nat} {k : Int} {v : Slot}

def more (i : Nat) (k : Int) : List Slot :=
  (words.filter (fun m => decide (inBand i top k m))).map (Prod.mk (k-1))

-- A zero-coefficient line may use any point as an ignored pivot.
inductive RowRule (R : Task11) (B : Box11) :
    List Slot → Slot → Int → Int → Int → Prop
  | total (g : Int) (hg : g ∈ groups) (i : Nat) (hi : inLevel i 1) :
      RowRule R B (positions g) (0,i) 0 (R.mass g) (R.mass g)
  | pt (i : Nat) (hi : inLevel i 1) :
      RowRule R B (more i 2) (0,i) 5 (-load (B.small R.d) i-R.free B) (-load (B.small R.d) i)
  | pr (p : Nat) (hp : inLevel p 2) :
      RowRule R B (more p 3) (1,p) 4 (3-R.cnum p-load (B.small R.d) p-R.free B)
        (3-R.cnum p-load (B.small R.d) p+R.rem)

theorem more_mem {z : Nat} (h : v ∈ more z k) : inLevel v.2 k ∧ v.1=k-1 := by
  obtain ⟨m,q,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,c⟩ := List.mem_filter.mp q
  exact ⟨⟨a,(of_decide_eq_true c).2.2⟩,rfl⟩

theorem more_sum (z : Nat) (F : Slot → Int) (g : Int) :
    tot (more z g) F = band z top g (fun m => F (g-1,m)) := by
  unfold more band
  rw [maps]
  exact select words (inBand z top g) _

variable {T : List Slot} {low high : Int}

theorem row_ok (b : Contains B D.values) (r : RowRule D.task B T v k low high) :
    (k=0 ∨ k=4 ∨ k=5) ∧ valid v ∧ (∀ t ∈ T, valid t) ∧ 0 ≤ D.values v ∧
    low ≤ tot T D.values-k*D.values v ∧ tot T D.values-k*D.values v ≤ high := by
  have lo := ordinaryBounds b
  cases r with
  | total g hg i hi =>
    refine ⟨.inl rfl,validFirst hi,fun t m => ⟨g,hg,m⟩,(D.one_support hi.2).1,?_⟩
    rw [Int.zero_mul,Int.sub_zero,D.row_mass g hg,massEq]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | pt i hi =>
    refine ⟨.inr (.inr rfl),validFirst hi,?_,(D.one_support hi.2).1,?_⟩
    · intro t h
      obtain ⟨q,e⟩ := more_mem h
      have g := validNext q
      rw [←show t.1=(1:Int) from e] at g
      exact g
    rw [more_sum]
    have w := D.point_interval lo hi.1 hi.2
    rw [D.load_total] at w
    exact w
  | pr p hp =>
    refine ⟨.inr (.inl rfl),validNext hp,?_,(D.two_support hp.1 hp.2).1,?_⟩
    · intro t h
      obtain ⟨q,e⟩ := more_mem h
      have g := validThird q
      rw [←show t.1=(2:Int) from e] at g
      exact g
    rw [more_sum]
    have w := D.pair_interval lo hp.1 hp.2
    rw [D.load_total] at w
    exact w

end EP.Audit.Mask
end
#print axioms EP.Audit.Mask.row_ok
