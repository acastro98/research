import Forbid11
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

-- A list of all players of arbitrary size, with a winner in every game.
structure MatchList (A : Type) (L : List A) (b : A → A → Prop) : Prop where
  complete : ∀ i, i ∈ L
  unique : L.Nodup
  anti : ∀ i j, b i j → ¬ b j i
  total : ∀ i j, i ≠ j → b i j ∨ b j i

def covers4 (L : List α) (b : α → α → Prop) :=
  ∀ P : α → Prop, cnt L P = 4 → ∃ w, ¬P w ∧ ∀ i, P i → b w i

variable {L : List α} {b : α → α → Prop}

theorem extend_own {P : α → Prop} (d : L.Nodup) {i : α} (g : i ∈ L) (n : ¬P i) :
    cnt L (fun x => P x ∨ x=i) = cnt L P+1 := by
  have E : ∀ x ∈ L, I (P x ∨ x=i) = I (P x)+I (x=i) := by
    intro x _
    by_cases q : x=i
    · subst x
      simp [I,n]
    simp [q,I]
  unfold cnt
  rw [tot_congr L E,tot_add,atom_one d g]

theorem covers_up_to (s : MatchList α L b) (h : 4 ≤ L.length) (ok : covers4 L b)
    (P : α → Prop) (a : cnt L P ≤ 4) : ∃ w, ¬P w ∧ ∀ i, P i → b w i := by
  have aux (n : Nat) (Q : α → Prop) (f : cnt L Q+n=4) :
      ∃ w, ¬Q w ∧ ∀ i, Q i → b w i := by
    induction n generalizing Q with
    | zero => exact ok Q (by omega)
    | succ n ih =>
      have ex : ∃ i ∈ L, ¬Q i := by
        apply Classical.byContradiction
        intro z
        have E : cnt L Q = L.length := by
          unfold cnt
          rw [tot_congr L (g:=fun _ => 1)
           (fun i hi => Ipos (Classical.byContradiction (fun u => z ⟨i,hi,u⟩))),count_one]
        omega
      obtain ⟨i,g,v⟩ := ex
      obtain ⟨w,u,y⟩ := ih (fun x => Q x ∨ x=i) (by rw [extend_own s.unique g v];omega)
      exact ⟨w,fun e => u (.inl e),fun k t => y k (.inl t)⟩
  exact aux (4-cnt L P).toNat P (by omega)

def enlargeByOne (L : List α) := none :: L.map some
def plusLoss (b : α → α → Prop) : Option α → Option α → Prop
  | none, _ => False
  | some _, none => True
  | some i, some j => b i j

theorem no_duplicate (d : L.Nodup) : (L.map some).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at d
    rw [List.map_cons,List.nodup_cons]
    exact ⟨by simp [d.1],ih d.2⟩

theorem plus_list (s : MatchList α L b) :
    MatchList (Option α) (enlargeByOne L) (plusLoss b) where
  complete a := by cases a <;> simp [enlargeByOne,s.complete]
  unique := by
    rw [enlargeByOne,List.nodup_cons]
    exact ⟨by simp,no_duplicate s.unique⟩
  anti i j := by cases i <;> cases j <;> simp [plusLoss,s.anti]
                 exact s.anti _ _
  total i j := by cases i <;> cases j <;> simp [plusLoss]
                  exact s.total _ _

theorem plus_covers (s : MatchList α L b) (h : 4 ≤ L.length) (ok : covers4 L b) :
    covers4 (enlargeByOne L) (plusLoss b) := by
  intro P card
  have E : cnt L (fun i => P (some i)) ≤ 4 := by
    unfold cnt enlargeByOne at card
    rw [tot_cons,maps] at card
    have := Inonneg (P none)
    change tot L (fun x => I (P (some x))) ≤ 4
    omega
  obtain ⟨w,d,e⟩ := covers_up_to s h ok _ E
  refine ⟨some w,d,?_⟩
  intro i hi
  cases i with
  | none => exact trivial
  | some u => exact e u hi

theorem lift_to_52
    (impossible : ∀ (A : Type) (G : Game A), ¬ @S4 A G)
    (k : Nat) (s : MatchList α L b) (h : 4 ≤ L.length)
    (n : L.length+k=52) (t : covers4 L b) : False := by
  induction k generalizing α with
  | zero =>
    let G : Game α := ⟨L,s.complete,s.unique,by omega,b,fun {i j} => s.anti i j,
      fun {i j} => s.total i j⟩
    apply impossible α G
    intro P card
    obtain ⟨w,_,e⟩ := t P card
    exact ⟨w,e⟩
  | succ k ih =>
    exact ih (plus_list s) (by simp [enlargeByOne];omega)
     (by simp [enlargeByOne];omega) (plus_covers s h t)

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.lift_to_52
