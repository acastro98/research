import Mapping
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


namespace Direct
variable {α : Type}

-- Select mandatory owner positions when the current box has lower
-- multiplicities. Selection is by distinct positions, not by distinct wins.
theorem cut_num (P : V → Prop) (n : Int) (nn : 0 ≤ n) (le : n ≤ num P) :
    ∃ W : V → Prop, (∀ v, W v → P v) ∧ num W = n := by
  have aux (k : Nat) (a : (k : Int) ≤ num P) :
      ∃ W : V → Prop, (∀ v, W v → P v) ∧ num W = k := by
    induction k with
    | zero => exact ⟨fun _ => False,fun _ h => h.elim,num_zero (fun _ q => q)⟩
    | succ k ih =>
      obtain ⟨W,t,c⟩ := ih (by omega)
      obtain ⟨v,p,no⟩ := pick_out (P := P) (Q := W) (by omega)
      refine ⟨fun w => W w ∨ w = v,fun w b => b.elim (t w) (fun e => e.symm ▸ p),?_⟩
      rw [one_more no]
      omega
  obtain ⟨W,t,c⟩ := aux n.toNat (by omega)
  exact ⟨W,t,by omega⟩

def fibre (P : V → Prop) (tag : V → α) (a : α) := num (fun v => P v ∧ tag v = a)

theorem take_rows (P : V → Prop) (tag : V → α) (l : α → Int)
    (lo : ∀ a, 0 ≤ l a) (hi : ∀ a, l a ≤ fibre P tag a) :
    ∃ W : V → Prop, (∀ v, W v → P v) ∧ fibre W tag = l ∧
    ∀ a, l a < fibre P tag a → ∃ v, P v ∧ tag v = a ∧ ¬W v := by
  have each (a : α) := cut_num _ _ (lo a) (hi a)
  let A (a : α) := Classical.choose (each a)
  have spec (a : α) : (∀ v, A a v → P v ∧ tag v = a) ∧ num (A a) = l a :=
    Classical.choose_spec (each a)
  let W := fun v => A (tag v) v
  have eq : fibre W tag = l := by
    funext a
    refine Eq.trans ?_ (spec a).2
    apply num_congr
    intro v
    unfold W
    constructor
    · rintro ⟨x,rfl⟩; exact x
    · intro t
      have e := ((spec a).1 v t).2
      exact ⟨e.symm ▸ t,e⟩
  refine ⟨W,fun v t => ((spec (tag v)).1 v t).1,eq,?_⟩
  intro a more
  rw [← eq] at more
  obtain ⟨v,h,n⟩ := pick_out more
  exact ⟨v,h.1,h.2,fun w => n ⟨w,h.2⟩⟩

theorem single_tag (tags : List α) (hn : tags.Nodup) (f : α → Int) (a : α) :
    tot tags (fun b => I (a = b) * f b) = I (a ∈ tags) * f a := by
  induction tags with
  | nil => simp [I]
  | cons x L ih =>
    rw [List.nodup_cons] at hn
    rw [tot_cons,ih hn.2,List.mem_cons]
    unfold I
    grind

theorem by_mask (tags : List α) (hn : tags.Nodup) (P : V → Prop)
    (tag : V → α) (full : ∀ v, P v → tag v ∈ tags) (f : α → Int) :
    wt P (fun v => f (tag v)) =
    tot tags (fun a => fibre P tag a * f a) := by
  unfold fibre
  simp only [← wt_I, ← wt_rmul]
  unfold wt allsum
  rw [tot_swap]
  apply tot_congr
  intro v _
  dsimp only
  simp only [Int.mul_assoc, tot_mul, single_tag tags hn]
  by_cases a : P v
  · rw [Ipos (full _ a),Int.one_mul]
  · rw [Ineg a,Int.zero_mul,Int.zero_mul]

end Direct
end EP
#print axioms EP.Direct.take_rows
#print axioms EP.Direct.by_mask
