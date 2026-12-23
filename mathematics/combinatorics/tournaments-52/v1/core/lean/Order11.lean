import Push11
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

def sub (a b : Nat) := ∀ i ∈ cols, has a i → has b i

variable {a b z i j : Nat}

theorem ident (a : Nat) : sub a a := fun _ _ h => h
theorem sub.chain (h : sub a b) (k : sub b z) : sub a z :=
  fun i u e => k i u (h i u e)

theorem ext (ha : a ∈ words) (hb : b ∈ words)
    (e : ∀ i ∈ cols, has a i ↔ has b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i ∈ cols
  · exact Bool.eq_iff_iff.mpr (e i h)
  · have l : 11 ≤ i := Nat.le_of_not_gt (fun z => h (List.mem_range.mpr z))
    have p : 2048 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 2 > 0) l
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp ha) p),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp hb) p)]

theorem sub.sizeLE (h : sub a b) : weight a ≤ weight b :=
  tot_mono cols (fun i hi => Imono (h i hi))

theorem sub.equal (h : sub a b) (ha : a ∈ words) (hb : b ∈ words)
    (w : weight a = weight b) : a = b := by
  apply ext ha hb
  intro i hi
  refine ⟨h i hi,?_⟩
  intro f
  apply Classical.byContradiction
  intro g
  have bnd := single_loss cols (f:= fun j => I (has a j)) (g:=fun j => I (has b j))
     (fun j hj => Imono (h j hj)) hi
  dsimp only at bnd
  rw [Ipos f,Ineg g] at bnd
  unfold weight cnt at w
  omega

theorem meet_col (a b i : Nat) : has (a &&& b) i ↔ has a i ∧ has b i := by
  simp [has,Nat.testBit_and]

theorem meet_mem (ha : a ∈ words) (b : Nat) : a &&& b ∈ words :=
  List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left (List.mem_range.mp ha))

theorem meet_sub (z a b : Nat) : sub z (a &&& b) ↔ sub z a ∧ sub z b := by
  unfold sub
  simp only [meet_col]
  grind

theorem empty (v : Nat) : sub 0 v := by simp [sub,has]
theorem zero_mem : 0 ∈ words := List.mem_range.mpr (by decide)
theorem zero : weight 0 = 0 := by
  rw [weight,cnt,tot_congr cols (g := fun _ => 0) (by simp [I,has]),tot_zero]

def insert (v k : Nat) := pack 11 (fun i => has v i ∨ i=k)
def erase (v k : Nat) := pack 11 (fun i => has v i ∧ i≠k)
theorem add_mem (v k : Nat) : insert v k ∈ words := member _
theorem del_mem (v k : Nat) : erase v k ∈ words := member _
theorem add_iff (v k : Nat) (u : i ∈ cols) :
    has (insert v k) i ↔ has v i ∨ i=k := correct _ u
theorem del_iff (v k : Nat) (u : i ∈ cols) :
    has (erase v k) i ↔ has v i ∧ i≠k := correct _ u
theorem add_size (h : i ∈ cols) (ne : ¬has a i) :
    weight (insert a i) = weight a + 1 := by
  have e : weight (insert a i) = weight a + tot cols (fun j => I (j=i)) := by
    unfold weight cnt
    rw [←tot_add]
    apply tot_congr
    intro j hj
    rw [propext (add_iff a i hj)]
    by_cases q : j=i
    · subst j; simp [I,ne]
    · simp [q,I]
  rw [e,atom_one (L:=cols) List.nodup_range h]

theorem undo (ha : a ∈ words) (i : Nat) (h : has a i) :
    insert (erase a i) i = a := by
  apply ext (add_mem _ _) ha
  intro j hj
  rw [add_iff _ _ hj,del_iff _ _ hj]
  grind

theorem remove_size (ha : a ∈ words) (h : i ∈ cols) (e : has a i) :
    weight (erase a i) = weight a - 1 := by
  have z : ¬has (erase a i) i := by simp [del_iff a i h]
  have p := add_size h z
  rw [undo ha _ e] at p
  omega

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.remove_size
