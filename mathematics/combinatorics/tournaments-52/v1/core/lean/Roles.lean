import Named
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}
variable {V : Type} [G : Game V]


structure Assigned (m : Int) (lab : V → Prop) : Prop where
  vertex : ∀ a, player m (lab a) (e a)
  arc : ∀ a b, a ▷ b → edge (lab a) (lab b) (e a) (e b) (x a b)

theorem from_small (h : smallSupport V) : Assigned 4 (fun _ : V => False) where
  vertex := fun a => ⟨(h.2.1 a).1,(h.2.1 a).2,.inl ⟨rfl,fun x => x⟩⟩
  arc := by
    intro a b ab
    refine ⟨h.1 a b,pair_cells ab,fun za _ => h.2.2 _ _ za,?_,fun h => h.elim,fun h => h.elim⟩
    exact fun zb _ => (xflip a b).trans (h.2.2 _ _ zb)

theorem from_large (h : largeSupport V) : ∃ lab : V → Prop, Assigned 26 lab := by
  obtain ⟨pair,q,ex⟩ := h
  refine ⟨(fun a => a = q),?_,?_⟩
  · intro a
    unfold player
    by_cases eq : a = q
    · subst a
      have := ex.1
      exact ⟨by omega,ex.1.2,.inr ⟨rfl,fun _ => ex.1.1,fun k => (k rfl).elim⟩⟩
    · have k : e a = 0 ∨ e a = 1 := (ex.2.1 a eq).imp And.left And.left
      exact ⟨by omega,by omega,.inr ⟨rfl,fun e => (eq e).elim,fun _ => by omega⟩⟩
  · intro a b ab
    refine ⟨pair a b,pair_cells ab,fun za n => ex.2.2 a b za n,
      fun zb n => (xflip a b).trans (ex.2.2 b a zb n),?_,?_⟩
    · intro eq
      subst a
      have n := Ne.symm (diff ab)
      exact ⟨((ex.2.1 b n).resolve_left (fun h => rev ab h.2)).1,n⟩
    · intro eq
      subst b
      have n := diff ab
      exact ⟨((ex.2.1 a n).resolve_right (fun h => rev ab h.2)).1,n⟩

theorem triangle {m : Int} {lab : V → Prop} (s : S4 V) (r : Assigned m lab)
    {a b c : V} (ab : a ▷ b) (bc : b ▷ c) (ac : a ≠ c) :
    valid3 (decide (a ▷ c)) (lab a) (lab b) (lab c)
      (e a) (e b) (e c) (x a b) (x a c) (x b c) (num (T a b c)-5) := by
  have t := triple_cells s (diff ab) ac (diff bc)
  refine ⟨r.arc _ _ ab,r.arc _ _ bc,by omega,?_⟩
  have cells := t.2
  rcases G.total ac with win|lose
  · rw [if_pos (by simp [win])]
    refine ⟨r.arc _ _ win,?_⟩
    rw [xoff (diff ab),xoff ac,xoff (diff bc)]
    unfold law3 offThree at cells
    unfold law3 e
    unfold D R T at *
    simp only [ab,bc,win,rev ab,rev bc,rev win,loop,and_self,and_true,true_and,
      false_and,and_false,Ipos True.intro,Ineg (show ¬False from id)] at cells
    omega
  · rw [if_neg (by simp [rev lose])]
    refine ⟨by rw [xflip a c]; exact r.arc _ _ lose,?_⟩
    rw [xoff (diff ab),xoff ac,xoff (diff bc)]
    unfold law3 offThree at cells
    unfold law3 e
    unfold D R T at *
    simp only [ab,bc,lose,rev ab,rev bc,rev lose,loop,and_self,and_true,true_and,
      false_and,and_false,Ipos True.intro,Ineg (show ¬False from id)] at cells
    omega

end Flag
end EP
#print axioms EP.Flag.from_small
#print axioms EP.Flag.from_large
#print axioms EP.Flag.triangle
