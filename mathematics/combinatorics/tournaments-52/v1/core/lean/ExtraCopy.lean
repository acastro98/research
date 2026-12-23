import Loads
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

def bump (L : Mass) (u : Nat) (m : Nat) := L m+I (u=m)

theorem consider {L : Mass} (lo : D.below L) (extra : L u < D.mu u) :
    D.below (bump L u) := by
  intro m hm
  have := lo m hm
  unfold bump
  by_cases a : u=m
  · subst m
    rw [Ipos rfl]
    omega
  rw [Ineg a]
  omega

theorem bump_cost (w : u ∈ words) (L : Mass) (F : Int → Int) (z : Nat) :
    cost (bump L u) F z = cost L F z + I (sub z u)*F (weight u) := by
  unfold cost bump
  simp only [Int.add_mul,tot_add]
  have e := single_tag words List.nodup_range (fun m => I (sub z m)*F (weight m)) u
  rw [Ipos w,Int.one_mul] at e
  simp only [←Int.mul_assoc] at e
  rw [e]

def need (L : Mass) (u : Nat) (lower : Mass) (p : Nat) :=
  max (lower p) ((max 0 (D.core p-3+load L p+I (sub p u)*delta (weight u)-D.drop)+3)/4)

theorem prospective {L : Mass} (lo : D.below L) (w : u ∈ words) (extra : L u < D.mu u)
    (v : i ∈ words) (a : weight i=1) (inc : sub i u)
    (lower upper : Mass) (upperE : Int)
    (up : D.e i ≤ upperE) (range : ∀ p ∈ words, inBand i top 2 p → lower p ≤ D.x p ∧ D.x p ≤ upper p) :
    (∀ p ∈ words, inBand i top 2 p → D.need L u lower p ≤ upper p ∧
        4 * D.need L u lower p + fee L i + debit (weight u) ≤
          2+D.core p+10*upperE+load L p+I (sub p u)*delta (weight u)+D.drop) ∧
    load L i + delta (weight u) + band i top 2 (D.need L u lower) ≤ 5*upperE := by
  have h := D.consider lo extra
  have le : ∀ p ∈ words, inBand i top 2 p → D.need L u lower p ≤ D.x p := by
    intro p hp z
    have := (range p hp z).1
    have e := D.pair_low h hp z.2.2
    unfold load at e
    rw [bump_cost w] at e
    unfold need load
    omega
  constructor
  · intro p hp z
    have := le p hp z
    have := (range p hp z).2
    have e := D.pair_high h hp z.2.2 v a z.1
    unfold fee load at *
    rw [bump_cost w,bump_cost w,Ipos inc,Int.one_mul] at e
    omega
  · have := band_le le
    have e := (D.point_interval h v a).2
    unfold load at *
    rw [bump_cost w,Ipos inc,Int.one_mul] at e
    omega

theorem valid_owner (w : u ∈ words) (e : 0 < D.M u) (j : Nat) (h : j ∈ cols) :
    ∃ k ∈ cols, ¬has u k ∧ k≠j ∧ ¬has (wins D.s j) k := by
  obtain ⟨k,g,b,q⟩ := D.ok.legal u w e j h
  have a := D.reg.skew k g j h b
  refine ⟨k,g,q,fun x => a (by rw [←x] at b ⊢;exact b),?_⟩
  rw [win_bit D.s j g]
  exact a

theorem option (w : u ∈ words) (e : 0 < D.M u) :
    weight u = 6 ∨
    (weight u = 3 ∧ D.drop = 1 ∧ weight (D.K ||| u) ≤ if D.J + 3 = 10 then 7 else 9) ∨
    sub u D.K := by
  rcases D.ok.range _ w e with ⟨a,b⟩
  by_cases q : weight u=6
  · exact .inl q
  right
  by_cases r : D.d ≤ weight u
  · exact .inr (D.ok.short _ w e r (by omega))
  have fd : D.d=4 := by have := D.mode;omega
  have x : weight u=3 := by omega
  have eq : D.J+3=14-6*D.r-3*D.c-2*D.a-D.b := by unfold J f drop;omega
  left
  rw [eq]
  exact ⟨x,by unfold drop;omega,D.ok.reduced fd _ w e x⟩

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.prospective
