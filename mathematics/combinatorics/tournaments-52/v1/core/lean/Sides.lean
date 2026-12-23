import Assemble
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

def pred (L : List α) (r : Rel α) (a : α) := trim L (fun x => r x a)
def vict (L : List α) (r : Rel α) (a : α) := trim L (fun x => r a x)

theorem mem_pred : x ∈ pred L r a ↔ x ∈ L ∧ r x a := by
  simp [pred,trim]
theorem mem_vict : x ∈ vict L r a ↔ x ∈ L ∧ r a x := by
  simp [vict,trim]
theorem in_parts (T : isGame L r) (ha : a ∈ L) (hx : x ∈ L) :
    x=a ∨ x∈pred L r a ∨ x∈vict L r a := by
  rw [mem_pred,mem_vict]
  by_cases e : x=a
  · exact .inl e
  · rcases T.2.2 x hx a ha e with t|t
    · exact .inr (.inl ⟨hx,t⟩)
    · exact .inr (.inr ⟨hx,t⟩)
theorem no_self (T : isGame L r) (a : α) (h : a ∈ L) : ¬r a a :=
  fun p => T.2.1 a h a h p p
theorem part_games (T : isGame L r) (P : α → Prop) : isGame (trim L P) r :=
  ⟨T.1.filter _, fun a i b j => T.2.1 a (List.mem_filter.mp i).1 b (List.mem_filter.mp j).1,
   fun a i b j => T.2.2 a (List.mem_filter.mp i).1 b (List.mem_filter.mp j).1⟩

theorem trim_length (P : α → Prop) :
    ((trim L P).length : Int) = cnt L P := by
  have K := const (trim L P) 1
  unfold trim at K
  rw [tot_filter] at K
  simp only [Int.mul_one] at K
  exact K.symm

theorem parts_length (T : isGame L r) (ha : a ∈ L) (sz : L.length=11)
    (k : cnt L (fun i => r i a)=5) :
    (pred L r a).length=5 ∧ (vict L r a).length=5 := by
  have add : cnt L (fun i => r i a) + cnt L (fun i => r a i) + 1 = 11 := by
    unfold cnt
    rw [←atom_one T.1 ha,←tot_add,←tot_add,tot_congr L (g := fun _ => 1) (by
      intro i hi
      have n := T.2.1 i hi a ha
      have v := T.2.2 i hi a ha
      have s := no_self T a ha
      dsimp only
      unfold I; grind)]
    rw [const,sz]; decide
  unfold pred vict
  have := trim_length (L := L) (fun i => r i a)
  have := trim_length (L := L) (fun i => r a i)
  omega

variable {P Q : Matrix} {f g : α → Nat}

def between (L : List α) (r : Rel α) (a : α) (f g : α → Nat) : Matrix := fun u v =>
  decide (∃ i ∈ pred L r a, ∃ j ∈ vict L r a, f i = u ∧ g j = v ∧ r i j)
theorem between_ok (p : Iso (pred L r a) r (List.range 5) (rel P) f)
    (q : Iso (vict L r a) r (List.range 5) (rel Q) g)
    (hx : x ∈ pred L r a) (hy : y ∈ vict L r a) :
    between L r a f g (f x) (g y) = true ↔ r x y := by
  rw [between,decide_eq_true_iff]
  refine ⟨?_,fun h => ⟨x,hx,y,hy,rfl,rfl,h⟩⟩
  rintro ⟨i,hi,j,hj,u,v,w⟩
  rwa [p.inj i hi x hx u,q.inj j hj y hy v] at w

end
end Audit
end EP
#print axioms EP.Audit.parts_length
