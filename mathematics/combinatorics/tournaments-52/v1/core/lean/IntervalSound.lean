import TwoPrices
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

-- Every narrowing and every split preserves all possible integer assignments.
theorem line_pivot {x k low high : Int} (L U F : α → Int) (T : List α)
    (bounds : ∀ i ∈ T, L i ≤ F i ∧ F i ≤ U i)
    (a : low ≤ tot T F-k*x) (b : tot T F-k*x ≤ high)
    (n : 0 ≤ x) (pivot : k=4 ∨ k=5) :
    low ≤ tot T U ∧ (max 0 (tot T L-high) + k-1)/k ≤ x ∧ x ≤ (tot T U-low)/k := by
  have := tot_mono T (fun i h => (bounds i h).1)
  have := tot_mono T (fun i h => (bounds i h).2)
  rcases pivot with rfl|rfl <;> omega

theorem line_update {x k low high l h : Int} (L U F : α → Int) (T : List α)
    (bounds : ∀ i ∈ T, L i ≤ F i ∧ F i ≤ U i)
    (a : low ≤ tot T F-k*x) (b : tot T F-k*x ≤ high)
    (cut : l ≤ x ∧ x ≤ h) (pivot : k=0 ∨ k=4 ∨ k=5) :
    let lo := low+k*l
    let hi := high+k*h
    tot T L ≤ hi ∧ lo ≤ tot T U ∧ ∀ i ∈ T,
      lo-(tot T U-U i) ≤ F i ∧ F i ≤ hi-(tot T L-L i) := by
  dsimp only
  have f := fun i m => (bounds i m).1
  have g := fun i m => (bounds i m).2
  have := tot_mono T f
  have := tot_mono T g
  have p := Int.mul_le_mul_of_nonneg_left cut.1 (show 0 ≤ k by omega)
  have q := Int.mul_le_mul_of_nonneg_left cut.2 (show 0 ≤ k by omega)
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  have := single_loss T f hi
  have := single_loss T g hi
  omega

theorem intersect {x l h l₁ h₁ : Int} (old : l ≤ x ∧ x ≤ h) (new : l₁ ≤ x ∧ x ≤ h₁) :
    max l l₁ ≤ x ∧ x ≤ min h h₁ ∧ max l l₁ ≤ min h h₁ := by omega

def valid (v : Slot) := ∃ k ∈ groups, v ∈ positions k

structure Box11 where
  l : Slot → Int
  h : Slot → Int

def Contains (B : Box11) (F : Slot → Int) := ∀ v, valid v → B.l v ≤ F v ∧ F v ≤ B.h v

def leftBox (B : Box11) (i : Slot) (k : Int) : Box11 :=
  ⟨B.l,fun v => if v=i then k else B.h v⟩
def rightBox (B : Box11) (i : Slot) (k : Int) : Box11 :=
  ⟨fun v => if v=i then k+1 else B.l v,B.h⟩

theorem children {B : Box11} {F : Slot → Int} (a : Contains B F) (i : Slot) (k : Int) :
    Contains (leftBox B i k) F ∨ Contains (rightBox B i k) F := by
  by_cases q : F i ≤ k
  · left
    intro v h
    have := a _ h
    by_cases b : v=i
    · subst v
      exact ⟨this.1,by simpa [leftBox] using q⟩
    simpa [leftBox,b] using this
  right
  intro v h
  have := a _ h
  by_cases b : v=i
  · subst v
    exact ⟨by simp [rightBox];omega,this.2⟩
  simpa [rightBox,b] using this

-- A finite derivation can refine, split, or close. Each local reason
-- must preserve (or exclude) every assignment satisfying the root data.
inductive Refuted (ok : (Slot → Int) → Prop) : Box11 → Prop
  | impossible {B : Box11} (bad : ∀ F, ok F → Contains B F → False) : Refuted ok B
  | update {B C : Box11} (rule : ∀ F, ok F → Contains B F → Contains C F)
      (next : Refuted ok C) : Refuted ok B
  | split {B : Box11} (i : Slot) (k : Int)
      (left : Refuted ok (leftBox B i k)) (right : Refuted ok (rightBox B i k)) : Refuted ok B

theorem soundness {B : Box11} {ok : (Slot → Int) → Prop} (p : Refuted ok B) :
    ∀ F, ok F → ¬Contains B F := by
  induction p with
  | impossible f => exact f
  | update r _ h => exact fun F a b => h F a (r F a b)
  | split i k _ _ s t =>
    intro F a b
    exact (children b i k).elim (s F a) (t F a)

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.line_pivot
#print axioms EP.Audit.Mask.line_update
#print axioms EP.Audit.Mask.soundness
