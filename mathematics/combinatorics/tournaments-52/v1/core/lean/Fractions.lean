import CubicMask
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

-- Arbitrary box endpoints, one for each mask at each level.
def lowerCount (D : Instance) (k : Int) (lower : Mass) (u : Nat) :=
  band 0 u k (fun z => (if k=1 then 25 else if k=2 then 12 else 5)-D.core z+lower z)

structure Ranges (L U : Mass) : Prop where
  pl : ∀ i ∈ words, weight i=1 → L i ≤ D.e i
  ph : ∀ p ∈ words, weight p=2 → D.x p ≤ U p
  tl : ∀ u ∈ words, weight u=3 → L u ≤ D.t u

variable {L U : Mass}
theorem pLower (h : D.Ranges L U) (z : Nat) :
    D.lowerCount 1 L z ≤ band 0 z 1 D.kept := by
  apply band_le
  intro i hi x
  have := h.pl _ hi x.2.2
  rw [D.point_count x.2.2]
  simp only [if_true]
  omega

theorem pUpper (h : D.Ranges L U) (z : Nat) :
    band 0 z 2 D.kept ≤ D.lowerCount 2 U z := by
  apply band_le
  intro i hi x
  have := h.ph _ hi x.2.2
  rw [D.pair_count]
  rw [if_neg (by decide),if_pos rfl]
  omega

theorem tLower (h : D.Ranges L U) (z : Nat) :
    D.lowerCount 3 L z ≤ band 0 z 3 D.raw := by
  apply band_le
  intro i hi x
  have := h.tl _ hi x.2.2
  rw [D.triple_count]
  rw [if_neg (by decide),if_neg (by decide)]
  omega

theorem triple_cap (h : D.Ranges L U) (w : u ∈ words) (a : weight u=3)
    {c : Int} (cu : D.M u ≤ c) :
    let room := D.n-(5-D.core u)+D.drop*c-D.lowerCount 1 L u+D.lowerCount 2 U u
    D.t u ≤ room ∧
    ∀ m ∈ words, weight m=6 → weight (u &&& m)=0 → D.M m ≤ room-L u := by
  dsimp only
  have b := D.room w a
  have q := Int.mul_le_mul_of_nonneg_left cu (show 0 ≤ D.drop by have := D.du;omega)
  have := D.pLower h u
  have := D.pUpper h u
  have m := D.miss_triple w a
  have := h.tl u w a
  constructor
  · omega
  · intro l hl x y
    have := m.2 l hl x y
    omega

theorem cubic_cap (h : D.Ranges L U) (w : u ∈ words) (a : weight u=6) :
    let y := complement u
    D.M u ≤ max 0 (4*D.n+D.drop-3*D.lowerCount 1 L y+2*D.lowerCount 2 U y-D.lowerCount 3 L y)/4 := by
  dsimp only
  have := D.pLower h (complement u)
  have := D.pUpper h (complement u)
  have := D.tLower h (complement u)
  have r := D.poly_bound w a
  unfold upper at r
  omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.cubic_cap
#print axioms EP.Audit.Mask.Instance.triple_cap
