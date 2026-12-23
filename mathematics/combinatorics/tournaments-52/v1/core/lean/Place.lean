import Sides
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

variable {L : List α} {a x y z : α} {r : Rel α}

theorem injective_on {s : Rel β} {u : α → β} (T : isGame L r)
    (el : ∀ i ∈ L, ∀ j ∈ L, r i j ↔ s (u i) (u j)) :
    ∀ i ∈ L, ∀ j ∈ L, u i=u j → i=j := by
  intro i hi j hj eq
  apply byContradiction
  intro bad
  have n := no_self T i hi
  rw [el i hi i hi] at n
  rcases T.2.2 i hi j hj bad with h|h
  · rw [el i hi j hj,←eq] at h; exact n h
  · rw [el j hj i hi,←eq] at h; exact n h

theorem putSides (T : isGame L r) (ha : a ∈ L)
    {P Q : Matrix} {f g : α → Nat}
    (p : Iso (pred L r a) r (List.range 5) (rel P) f)
    (q : Iso (vict L r a) r (List.range 5) (rel Q) g) :
    ∃ e, Iso L r (List.range 11) (rel (joined P Q (between L r a f g))) e := by
  let M := between L r a f g
  let e (x : α) := if x=a then 0 else if r x a then f x+1 else g x+6
  have r0 : e a = 0 := if_pos rfl
  have r1 {i : α} (b : i ∈ pred L r a) : e i = f i+1 := by
    have H := (mem_pred.mp b).2
    have eq : i ≠ a := fun k => no_self T a ha (k ▸ H)
    simp [e,eq,H]
  have r2 {i : α} (b : i ∈ vict L r a) : e i = g i+6 := by
    obtain ⟨i0,H⟩ := mem_vict.mp b
    have eq : i ≠ a := fun k => no_self T a ha (k ▸ H)
    have neg := T.2.1 a ha i i0 H
    simp [e,eq,neg]
  have P5 {i : α} (b : i ∈ pred L r a) : f i < 5 := List.mem_range.mp (p.mem i b)
  have Q5 {i : α} (b : i ∈ vict L r a) : g i < 5 := List.mem_range.mp (q.mem i b)
  have arcs : ∀ i ∈ L, ∀ j ∈ L, r i j ↔ rel (joined P Q M) (e i) (e j) := by
    intro i hi j hj
    unfold rel
    rcases in_parts T ha hi with x|x|x <;> rcases in_parts T ha hj with y|y|y
    · rw [x,y,r0,at0]; simp [no_self T a ha]
    · rw [x,r0,r1 y,(toP P Q M (P5 y)).1]
      simp [T.2.1 j hj a ha (mem_pred.mp y).2]
    · rw [x,r0,r2 y,(toQ P Q M (g j)).1]
      simp [(mem_vict.mp y).2]
    · rw [y,r0,r1 x,(toP P Q M (P5 x)).2]
      simp [(mem_pred.mp x).2]
    · rw [r1 x,r1 y,inP P Q M (P5 x) (P5 y)]
      exact p.edge i x j y
    · rw [r1 x,r2 y,(fromP P Q M (P5 x) (g j)).1]
      exact (between_ok p q x y).symm
    · rw [y,r0,r2 x,(toQ P Q M (g i)).2]
      simp [T.2.1 a ha i hi (mem_vict.mp x).2]
    · rw [r2 x,r1 y,(fromP P Q M (P5 y) (g i)).2]
      have ne : i≠j := by have := r1 y; have := r2 x; have := P5 y; intro eq; subst j; omega
      have A : r i j ↔ ¬ r j i :=
        ⟨T.2.1 i hi j hj,fun w => (T.2.2 i hi j hj ne).resolve_right w⟩
      rw [A,←between_ok p q y x]
      change (¬M (f j) (g i) = true) ↔ (!(M (f j) (g i))) = true
      cases M (f j) (g i) <;> decide
    · rw [r2 x,r2 y,inQ]
      exact q.edge i x j y
  refine ⟨e,?_,?_,injective_on T arcs,arcs⟩
  · intro i hi
    apply List.mem_range.mpr
    rcases in_parts T ha hi with h|h|h
    · rw [h,r0]; decide
    · rw [r1 h]; have := P5 h; omega
    · rw [r2 h]; have := Q5 h; omega
  · intro j hj
    have := List.mem_range.mp hj
    by_cases zero : j=0
    · exact ⟨a,ha,r0.trans zero.symm⟩
    by_cases small : j≤5
    · obtain ⟨i,v,w⟩ := p.onto (j-1) (List.mem_range.mpr (by omega))
      exact ⟨i,(mem_pred.mp v).1,by rw [r1 v,w]; omega⟩
    · obtain ⟨i,v,w⟩ := q.onto (j-6) (List.mem_range.mpr (by omega))
      exact ⟨i,(mem_vict.mp v).1,by rw [r2 v,w]; omega⟩

end
end Audit
end EP
#print axioms EP.Audit.putSides
