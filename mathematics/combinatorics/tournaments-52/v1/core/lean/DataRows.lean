import Positions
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

def values (v : Slot) :=
  if v.1=0 then D.e v.2 else if v.1=1 then D.x v.2 else if v.1=2 then D.t v.2 else D.M v.2
def mass (k : Int) :=
  if k=0 then D.J else if k=1 then D.X else if k=2 then D.S else if k=3 then D.c
  else if k=4 then D.a else if k=5 then D.b else D.f
def rhs (r : Nat) :=
  (if weight r=1 then 25 else if weight r=2 then 12 else 5) - D.core r
def entry (d : Int) (r : Nat) (v : Slot) :=
  if v.1 < 3 then -I (r=v.2) else
  if d ≤ v.1 ∨ weight r=3 then I (sub r v.2) else 0

theorem row_mass : ∀ k ∈ groups, tot (positions k) D.values = D.mass k := by
  intro k hk
  simp [groups] at hk
  rcases hk with h|h|h|h|h|h|h <;> subst k <;>
    rw [positions,maps] <;> simp [values,mass,width]
  · exact (all_level 1 D.e).trans D.totals1
  · exact (all_level 2 D.x).trans D.totals2
  · exact (all_level 3 D.t).trans D.totals3
  · exact (size_sum D.M 3).trans D.ok.three
  · exact (size_sum D.M 4).trans D.ok.four
  · exact (size_sum D.M 5).trans D.ok.five
  · exact (size_sum D.M 6).trans D.six

def row_part (r : Nat) (k : Int) :=
  tot (positions k) (fun v => entry D.d r v * D.values v)
theorem slack_rows (h : i ∈ words) :
    D.row_part i 0 = -(I (weight i=1)*D.e i) ∧
    D.row_part i 1 = -(I (weight i=2)*D.x i) ∧
    D.row_part i 2 = -(I (weight i=3)*D.t i) := by
  have E (k : Int) (F : Mass) :
      tot (level k) (fun m => (-I (i=m))*F m) = -(I (weight i=k)*F i) := by
    have H := at_level h k F
    simp only [Int.neg_mul]
    rw [←H]
    generalize level k = T
    induction T with
    | nil => simp
    | cons a t ih => rw [tot_cons,tot_cons,ih];omega
  unfold row_part positions
  rw [maps,maps,maps]
  exact ⟨E 1 D.e,E 2 D.x,E 3 D.t⟩

theorem kept_part {g : Int} (a : 3 ≤ g) (r : Nat) :
    D.row_part r g =
    tot words (fun m => I (weight m=g) *
      ((if D.d ≤ g ∨ weight r=3 then I (sub r m) else 0) * D.M m)) := by
  have q : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ 2 ∧ ¬ g < 3 := by omega
  rw [row_part,positions,maps,level_sum]
  simp only [width,entry,values,q.1,q.2.1,q.2.2.1,q.2.2.2,if_false]

theorem combine_parts (r : Nat) :
    D.row_part r 3 + D.row_part r 4 + D.row_part r 5 + D.row_part r 6 =
    if weight r=3 then D.raw r else D.kept r := by
  rw [D.kept_part (by decide : (3:Int) ≤ 3),D.kept_part (by decide : (3:Int) ≤ 4),
      D.kept_part (by decide : (3:Int) ≤ 5),D.kept_part (by decide : (3:Int) ≤ 6),
      ←tot_add,←tot_add,←tot_add]
  have E : ∀ m ∈ words,
    I (weight m=3) * ((if D.d ≤ 3 ∨ weight r=3 then I (sub r m) else 0) * D.M m) +
    I (weight m=4) * ((if D.d ≤ 4 ∨ weight r=3 then I (sub r m) else 0) * D.M m) +
    I (weight m=5) * ((if D.d ≤ 5 ∨ weight r=3 then I (sub r m) else 0) * D.M m) +
    I (weight m=6) * ((if D.d ≤ 6 ∨ weight r=3 then I (sub r m) else 0) * D.M m) =
    (if weight r=3 then D.M m else D.mu m) * I (sub r m) := by
    intro m hm
    by_cases v : 0 < D.M m
    · rcases D.length hm v with t|t|t|t <;> rcases D.mode with g|⟨g,_⟩ <;>
        by_cases z : weight r=3 <;> simp [t,I,mu,g,z,Int.mul_comm]
    have q : D.M m=0 := by have := D.lo hm;omega
    simp [q,mu]
  rw [tot_congr words E]
  by_cases q : weight r=3 <;> simp only [q,ite_true,ite_false,raw,kept,incidence,id_eq]

theorem equation (r : Nat) (a : r ∈ eqs) :
    tot groups (fun k => tot (positions k) (fun v => entry D.d r v * D.values v)) = D.rhs r := by
  obtain ⟨hm,h⟩ := mem_eqs.mp a
  change tot groups (D.row_part r) = D.rhs r
  simp only [groups,tot_cons,tot_nil]
  obtain ⟨x,y,z⟩ := D.slack_rows hm
  have t := D.combine_parts r
  rw [x,y,z]
  rcases h with q|q|q
  · have := D.point_count q
    simp [q,rhs,I] at t ⊢
    omega
  · have := D.pair_count r
    simp [q,rhs,I] at t ⊢
    omega
  · have := D.triple_count r
    simp [q,rhs,I] at t ⊢
    omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.equation
