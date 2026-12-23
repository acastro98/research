import ExtraCopy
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

def poly (a b c k : Int) := a-b*k+c*c2 k-c3 k
def area (z : Nat) (a b c : Int) :=
  tot words (fun m => D.mu m*poly a b c (weight (z &&& m)))
def upper (z : Nat) (a b c : Int) :=
  a*D.n-b*band 0 z 1 D.kept+c*band 0 z 2 D.kept-band 0 z 3 D.raw

theorem primitive (z : Nat) (a b c : Int) :
    D.area z a b c = D.upper z a b c + D.drop * band 0 z 3 D.M := by
  have E : D.area z a b c =
      a*D.n-b*band 0 z 1 D.kept+c*band 0 z 2 D.kept-band 0 z 3 D.kept := by
    unfold kept
    rw [←D.mu_total,band_inc 0 z 1 words D.mu id,band_inc 0 z 2 words D.mu id,
        band_inc 0 z 3 words D.mu id]
    simp only [rank_one,r2,r3,id_eq,←tot_mul,←tot_sub,←tot_add]
    unfold area
    apply tot_congr
    intro m _
    unfold poly
    rw [Int.mul_sub,Int.mul_add,Int.mul_sub,Int.mul_left_comm (D.mu m) b,
      Int.mul_left_comm (D.mu m) c,Int.mul_comm (D.mu m) a]
  unfold upper
  rw [E,D.trim_links]
  omega

theorem avoid {z : Nat} {a b c : Int}
    (h : ∀ l ∈ words, 0 < D.mu l → 0 ≤ poly a b c (weight (z &&& l))) :
    0 ≤ D.area z a b c ∧
    ∀ m ∈ words, weight (z &&& m)=0 → D.mu m * a ≤ D.area z a b c := by
  have nonneg : ∀ l ∈ words, 0 ≤ D.mu l * poly a b c (weight (z &&& l)) := by
    intro l hl
    by_cases q : 0 < D.mu l
    · exact Int.mul_nonneg (D.mu_le hl).1 (h _ hl q)
    rw [show D.mu l = 0 by have := D.mu_le hl;omega,Int.zero_mul]
    omega
  unfold area
  refine ⟨tot_nonneg words nonneg,?_⟩
  intro l hl g
  have e := one_le_sum words nonneg hl
  have q : poly a b c 0 = a := by
    unfold poly
    rw [show c2 0=0 by decide,show c3 0=0 by decide]
    omega
  rw [g,q] at e
  exact e

theorem meet_size (z l : Nat) : 0 ≤ weight (z &&& l) ∧ weight (z &&& l) ≤ weight z := by
  refine ⟨?_,?_⟩
  · have := (empty (z &&& l)).sizeLE
    rw [zero] at this
    exact this
  · exact ((meet_sub _ _ _).mp (ident (z &&& l))).1.sizeLE

theorem lone (w : u ∈ words) (h : weight u=3) (F : Mass) :
    band 0 u 3 F = F u := by
  have e : ∀ l ∈ words, inBand 0 u 3 l ↔ u=l := by
    intro l hl
    exact ⟨fun q => (q.2.1.equal hl w (q.2.2.trans h.symm)).symm,
      by rintro rfl; exact ⟨empty _,ident _,h⟩⟩
  unfold band
  rw [tot_congr words (g:=fun l => I (u=l)*F l) (fun l hl => by rw [propext (e _ hl)]),
      single_tag words List.nodup_range F u,Ipos w,Int.one_mul]

theorem miss_triple (_w : u ∈ words) (h : weight u=3) :
    0 ≤ D.area u 1 1 1 ∧
    ∀ m ∈ words, weight m=6 → weight (u &&& m)=0 → D.M m ≤ D.area u 1 1 1 := by
  have a : ∀ l ∈ words, 0 < D.mu l → 0 ≤ poly 1 1 1 (weight (u &&& l)) := by
    intro l _ _
    have := meet_size u l
    have e : weight (u &&& l)=0 ∨ weight (u &&& l)=1 ∨ weight (u &&& l)=2 ∨
        weight (u &&& l)=3 := by omega
    rcases e with q|q|q|q <;> rw [q] <;> decide
  have F := D.avoid a
  refine ⟨F.1,?_⟩
  intro m hm x d
  have B := F.2 _ hm d
  have eq : D.mu m = D.M m := by
    unfold mu
    rw [Ipos (by have := D.mode;omega),Int.mul_one]
  rw [eq,Int.mul_one] at B
  exact B

theorem room (w : u ∈ words) (h : weight u=3) :
    D.area u 1 1 1 + D.t u = D.n-(5-D.core u)+D.drop*D.M u
      -band 0 u 1 D.kept+band 0 u 2 D.kept := by
  unfold t
  rw [D.primitive,upper,lone w h,lone w h]
  omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.room
#print axioms EP.Audit.Mask.Instance.miss_triple
