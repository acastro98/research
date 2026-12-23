import IntervalSound
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

namespace Mask

-- Public parameters of one branch. No hidden multiplicity or winner label.
structure Task11 where
  s : State
  d : Int
  r : Int
  c : Int
  a : Int
  b : Int
  K : Nat

def Instance.task (D : Instance) : Task11 := ⟨D.s,D.d,D.r,D.c,D.a,D.b,D.K⟩

namespace Task11
variable (R : Task11)

def jSum := 6*(39-R.r-R.c-R.a-R.b)+5*R.b+4*R.a+3*(R.c-(R.d-3))-220
def mSum (g : Int) :=
  if g=3 then R.c else if g=4 then R.a else if g=5 then R.b else 39-R.r-R.c-R.a-R.b

def allowed (m : Nat) :=
  (∀ i ∈ cols, ∃ k ∈ cols, ¬has m k ∧ k≠i ∧ ¬has (wins R.s i) k) ∧
  (if weight m=3 ∧ R.d=4 then weight (R.K ||| m) ≤ if R.jSum+3=10 then 7 else 9
   else weight m=6 ∨ sub m R.K)

def lower (v : Slot) := I (v.1=0 ∧ sub v.2 R.K)
def upper (v : Slot) : Int :=
  if v.1=0 then (if sub v.2 R.K then R.jSum-weight R.K+1 else 0)
  else if v.1=1 then (if sub v.2 R.K then 39 else 0)
  else if v.1=2 then 39 else if R.allowed v.2 then R.mSum v.1 else 0

def initial : Box11 := ⟨R.lower,R.upper⟩

def feasible (Y : Slot → Int) : Prop := ∃ D : Instance, D.task=R ∧ D.values=Y

end Task11

namespace Instance
variable (D : Instance) {v : Slot} {m : Nat} {g : Int}

theorem permission (h : m ∈ words) (a : 0 < D.M m) : D.task.allowed m := by
  refine ⟨D.valid_owner h a,?_⟩
  change (if weight m=3 ∧ D.d=4 then weight (D.K ||| m) ≤ if D.J+3=10 then 7 else 9
          else weight m=6 ∨ sub m D.K)
  split
  · next t =>
      have q : D.J+3=14-6*D.r-3*D.c-2*D.a-D.b := by
        unfold J f drop
        omega
      rw [q]
      exact D.ok.reduced t.2 _ h a t.1
  · next t =>
      by_cases q : weight m = 6
      · exact .inl q
      have := D.ok.range _ h a
      have := D.mode
      exact .inr (D.ok.short _ h a (by omega) (by omega))

theorem input_row (h : m ∈ words) (a : weight m = g)
    (b : g=3 ∨ g=4 ∨ g=5 ∨ g=6) :
    0 ≤ D.M m ∧ D.M m ≤ (if D.task.allowed m then D.task.mSum g else 0) := by
  have P := D.lo h
  refine ⟨P,?_⟩
  have c := D.count_le h
  rw [a] at c
  split
  · rcases b with q|q|q|q <;> rw [q] at c ⊢
    · rw [D.ok.three] at c;exact c
    · rw [D.ok.four] at c;exact c
    · rw [D.ok.five] at c;exact c
    · rw [D.six] at c;exact c
  next v =>
    exact Int.le_of_not_gt (fun z => v (D.permission h z))

theorem initSlots (hk : g ∈ groups) (hv : v ∈ positions g) :
    D.task.lower v ≤ D.values v ∧ D.values v ≤ D.task.upper v := by
  obtain ⟨q,a⟩ := mem_pos.mp hv
  obtain ⟨m,l⟩ := mem_level.mp a
  simp [groups] at hk
  unfold Task11.lower Task11.upper values
  rw [q]
  clear q a hv
  by_cases z : g=0
  · subst g
    change weight v.2 = 1 at l
    have H := D.one_support l
    have bnd := D.e_max m l
    have F := D.shape
    by_cases b : sub v.2 D.K
    · have := H.2.mp b
      simp only [task,Ipos (show (0:Int)=0 ∧ sub v.2 D.K from ⟨rfl,b⟩),b,if_true]
      rw [Ipos (show True ∧ True from ⟨trivial,trivial⟩)]
      exact ⟨by omega,bnd⟩
    · have n : ¬0 < D.e v.2 := fun w => b (H.2.mpr w)
      simp [task,b,EP.I]
      omega
  by_cases t : g=1
  · subst g
    change weight v.2 = 2 at l
    have H := D.two_support m l
    have U := D.two_max l
    by_cases b : sub v.2 D.K
    · simpa [task,b,EP.I] using And.intro H.1 U
    · have n : ¬0 < D.x v.2 := fun w => b (H.2 w)
      simp [task,b,EP.I]
      omega
  by_cases u : g=2
  · subst g
    change weight v.2 = 3 at l
    simpa [EP.I] using And.intro (D.three_support m l) (D.three_max l)
  have f : g=3 ∨ g=4 ∨ g=5 ∨ g=6 := by omega
  rw [width,if_neg (by omega)] at l
  simpa [z,t,u,I]
    using D.input_row m l f

theorem initial_ok : Contains D.task.initial D.values := by
  intro v h
  obtain ⟨g,b,c⟩ := h
  exact D.initSlots b c

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.initial_ok
