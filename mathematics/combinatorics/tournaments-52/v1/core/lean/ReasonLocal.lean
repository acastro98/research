import ReasonData
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Audit.Mask
open EP.Flag EP.Direct EP.Audit.Mask.Instance
variable {D : Instance} {R : Task11} {B : Box11}
variable {i p m u : Nat} {k : Int} {v : Slot}

-- The local consequences at the current box, independent of any proposed solution.
inductive LocalRule (R : Task11) (B : Box11) : Fact → Prop
  | clash (u m : Nat) (hw : hitId u) (hm : hitId m) (present : 0 < B.l (rowId u))
      (all : ∀ i ∈ cols, has u i ∨ has m i) :
      LocalRule R B (.ceil (rowId m) 0)
  | cap (p i : Nat) (hp : inLevel p 2) (hi : inLevel i 1) (inc : sub i p) :
      LocalRule R B (.ceil (1,p) (R.cap B p i/4))
  | extra (u i : Nat) (hu : hitId u) (kept : R.d ≤ weight u) (short : weight u ≤ 5)
      (hi : inLevel i 1) (inc : sub i u) (bad : ¬R.tryCosts B u i) :
      LocalRule R B (.ceil (rowId u) (B.small R.d u))
  | room (u : Nat) (hu : inLevel u 3) :
      LocalRule R B (.ceil (2,u) (R.roomAt B u))
  | avoid (u m : Nat) (hu : inLevel u 3) (hm : inLevel m 6) (disjoint : weight (u &&& m)=0) :
      LocalRule R B (.ceil (6,m) (R.roomAt B u-B.low u))
  | poly (m : Nat) (hm : inLevel m 6) :
      LocalRule R B (.ceil (6,m) (R.cubeAt B m))

theorem roomRule (b : Contains B D.values) (a : inLevel u 3) :
    D.t u ≤ D.task.roomAt B u ∧ ∀ m ∈ words, weight m=6 → weight (u &&& m)=0 →
      D.M m ≤ D.task.roomAt B u-B.low u := by
  have third : valid (3,u) := ⟨3,by decide,mem_pos.mpr ⟨rfl,mem_level.mpr a⟩⟩
  exact D.triple_cap (taskRanges b) a.1 a.2 (c:=B.h (3,u)) (b _ third).2

theorem local_ok {f : Fact} (b : Contains B D.values)
    (r : LocalRule D.task B f) : Fact.holds D.values f := by
  have lo := ordinaryBounds b
  cases r with
  | clash u m a c pos all =>
    simp only [Fact.holds,hitValue D c]
    have x := b _ (validHit a)
    rw [hitValue D a] at x
    apply Int.le_of_not_gt
    intro mpos
    obtain ⟨i,hi,x,y⟩ := D.ok.unions u a.1 (by omega) m c.1 mpos
    exact (all i hi).elim x y
  | cap p i hp hi inc =>
    have up : D.e i ≤ B.h (0,i) := (b _ (validFirst hi)).2
    have := D.pair_high lo hp.1 hp.2 hi.1 hi.2 inc
    change D.x p ≤ (2+D.core p+10*B.h (0,i)-fee (B.small D.d) i+
      load (B.small D.d) p+D.drop)/4
    omega
  | extra u i hu keep short hi inc bad =>
    simp only [Fact.holds,hitValue D hu]
    apply Int.le_of_not_gt
    intro above
    have add : B.small D.d u < D.mu u := by
      change D.d ≤ weight u at keep
      rw [mu,Ipos keep,Int.mul_one]
      exact above
    apply bad
    apply D.prospective lo hu.1 add hi.1 hi.2 inc B.low B.high (B.h (0,i))
    · exact (b _ (validFirst hi)).2
    intro p w hp
    unfold Box11.low Box11.high
    rw [hp.2.2]
    exact b _ (validNext ⟨w,hp.2.2⟩)
  | room u hu => exact (roomRule b hu).1
  | avoid u m hu hm dis => exact (roomRule b hu).2 m hm.1 hm.2 dis
  | poly m hm => exact D.cubic_cap (taskRanges b) hm.1 hm.2

end EP.Audit.Mask
end
#print axioms EP.Audit.Mask.local_ok
