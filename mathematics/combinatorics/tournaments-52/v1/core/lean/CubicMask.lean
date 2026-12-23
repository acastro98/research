import Avoid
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

namespace Instance
variable (D : Instance) {m z i j k p u : Nat}

def complement (m : Nat) := pack 11 (fun i => ¬has m i)
theorem avoids (m : Nat) : weight (complement m &&& m) = 0 := by
  unfold weight cnt
  rw [tot_congr cols (g:=fun _ => 0) (by
    intro i hi
    apply Ineg
    rw [meet_col,complement,correct _ hi]
    grind),tot_zero]

theorem compl_size (m : Nat) : weight (complement m) = 11-weight m := by
  unfold weight cnt
  rw [tot_congr cols (g:=fun i => 1-I (has m i))
       (by intro i hi;rw [complement,correct _ hi,Inot]),tot_sub,count_one]
  rfl

theorem limit4 (w : u ∈ words) (h : weight u=6) (p : 0 < D.M u)
    (v : m ∈ words) (q : 0 < D.mu m) :
    weight (complement u &&& m) ≤ 4 := by
  obtain ⟨i,hi,negU,negM⟩ := D.ok.unions u w p m v (by have := D.mu_le v;omega)
  have f : sub (complement u &&& m) (complement u) :=
    ((meet_sub _ _ _).mp (ident (complement u &&& m))).1
  have E := f.sizeLE
  have C : complement u ∈ words := member _
  have g : weight (complement u)=5 := by rw [compl_size,h];rfl
  apply Classical.byContradiction
  intro z
  have l := f.equal (meet_mem C _) C (by omega)
  have j : has (complement u) i := (correct _ hi).mpr negU
  have b : has (complement u &&& m) i := by rw [l];exact j
  exact negM ((meet_col _ _ _).mp b).2

theorem poly_bound (w : u ∈ words) (h : weight u=6) :
    D.M u ≤ max 0 (D.upper (complement u) 4 3 2+D.drop) / 4 := by
  by_cases p : 0 < D.M u
  · have t : ∀ l ∈ words, 0 < D.mu l → 0 ≤ poly 4 3 2 (weight (complement u &&& l)) := by
      intro l hl z
      have := D.limit4 w h p hl z
      have := (meet_size (complement u) l).1
      have e : weight (complement u &&& l)=0 ∨ weight (complement u &&& l)=1 ∨
          weight (complement u &&& l)=2 ∨ weight (complement u &&& l)=3 ∨
          weight (complement u &&& l)=4 := by omega
      rcases e with q|q|q|q|q <;> rw [q] <;> decide
    have r := (D.avoid t).2 u w (avoids _)
    have eq : D.mu u = D.M u := by
      unfold mu
      rw [Ipos (by have := D.mode;omega),Int.mul_one]
    rw [eq,D.primitive] at r
    have := (D.split_cap 0 (complement u) rfl).2
    omega
  omega

theorem point_count (a : weight i=1) : D.kept i = 25-D.core i+D.e i := by
  unfold e
  rw [D.one_core a]
  omega
theorem pair_count (p : Nat) : D.kept p = 12-D.core p+D.x p := by
  unfold x
  omega
theorem triple_count (u : Nat) : D.raw u = 5-D.core u+D.t u := by
  unfold t
  omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.poly_bound
