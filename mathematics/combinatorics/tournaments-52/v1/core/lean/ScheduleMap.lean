import Schedule
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Direct
open Local
variable {i j w u v z : V} {d : Int}


def matching {α : Type} (q : Grid α) (d : Int) :=
  scheduled d q.blank (q.shape 3) (q.shape 4) (q.shape 5) (q.support d)

def finiteTests : Prop :=
  ∀ (α : Type) (q : Grid α) (d : Int), matching q d → ¬ q.Feasible d

theorem included (s : S4 V) (t : Tight i j) (q : (data i j).Feasible d) :
    matching (data i j) d := by
  let m := data i j
  have E : m.sumLoss 3 = 14-6*m.blank-3*m.shape 3-2*m.shape 4-m.shape 5 := by
    dsimp only [m]
    rw [sumLoss s t (by decide : (3:Int) ≤ 3),blank,
        shape i j (by decide : (3:Int) ≤ 3),shape i j (by decide : (3:Int) ≤ 4),
        shape i j (by decide : (3:Int) ≤ 5)]
    exact (index3 s t).2.1
  apply covered q.raw
  dsimp only
  rw [← E]
  rcases q.mode with ⟨eq,a⟩|⟨eq,a⟩
  · exact .inl ⟨eq,a,by rw [eq]⟩
  · obtain ⟨no,down,le,rate,chk4,chk5,_⟩ := q.change eq
    exact .inr ⟨eq,a.1,a.2,no,by rw [eq]; exact down,by rw [eq]; exact le,
      by rw [eq]; exact rate,by rw [eq]; exact chk4,by rw [eq]; exact chk5⟩

theorem from_tests (r : finiteTests) (s : S4 V) : ¬localViolation V := by
  rintro ⟨i,j,t,bad⟩
  obtain ⟨d,a⟩ := mapped s t bad
  exact r V (data i j) d (included s t a) a

end Direct
end EP
#print EP.Direct.finiteTests
#print axioms EP.Direct.included
#print axioms EP.Direct.from_tests
