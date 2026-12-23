import Lists
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Direct
variable {α : Type}

-- Free lists without a Game assumption. Only wins against the 11 named points are read.
structure Grid (α : Type) where
  pts : List α
  rows : List α
  hit : α → α → Prop

namespace Grid
variable (q : Grid α)

def len (w : α) := cnt q.pts (q.hit w)
def shape (t : Int) := cnt q.rows (fun w => q.len w = t)
def blank := (39 : Int) - q.rows.length
def rate (d : Int) (P : α → Prop) := cnt q.rows (fun w => d ≤ q.len w ∧ P w)
def loss (d : Int) (u : α) := q.rate d (fun w => q.hit w u) - 20
def support (d : Int) := cnt q.pts (fun u => 0 < q.loss d u)
def sumLoss (d : Int) := tot q.pts (q.loss d)
def pair (u v w : α) := q.hit w u ∧ q.hit w v
def both (u v : α) := cnt q.pts (q.pair u v)
def surplus (d : Int) (u v : α) := q.rate d (q.pair u v) + q.both u v - 12
def tri (u v z w : α) := q.pair u v w ∧ q.hit w z
def common (u v z : α) := cnt q.pts (q.tri u v z) + cnt q.rows (q.tri u v z)

structure Pattern : Prop where
  distinct : q.pts.Nodup
  size : q.pts.length = 11
  skew : ∀ u ∈ q.pts, ∀ v ∈ q.pts, q.hit u v → ¬ q.hit v u
  orient : ∀ u ∈ q.pts, ∀ v ∈ q.pts, u ≠ v → q.hit u v ∨ q.hit v u
  reg : ∀ u ∈ q.pts, cnt q.pts (fun v => q.hit v u) = 5
  ma : ∀ u ∈ q.pts, ∀ v ∈ q.pts, u ≠ v → 1 ≤ q.both u v
  lengths : ∀ w ∈ q.rows, 3 ≤ q.len w ∧ q.len w ≤ 6
  coverage : ∀ w ∈ q.rows, ∀ u ∈ q.pts, ∃ v ∈ q.pts, q.hit v u ∧ ¬ q.hit w v
  unions : ∀ w ∈ q.rows, ∀ k ∈ q.rows, ∃ v ∈ q.pts, ¬ q.hit w v ∧ ¬ q.hit k v
  triples : ∀ u ∈ q.pts, ∀ v ∈ q.pts, ∀ z ∈ q.pts,
    u ≠ v → z ≠ u → z ≠ v → 5 ≤ q.common u v z

def move := q.shape 3 = 1 ∧ (q.sumLoss 3 = 9 ∨ q.sumLoss 3 = 10)

structure Feasible (d : Int) : Prop extends q.Pattern where
  raw : Local.profile q.blank (q.shape 3) (q.shape 4) (q.shape 5) (q.support 3)
  mode : (d = 3 ∧ ¬q.move) ∨ (d = 4 ∧ q.move)
  points : ∀ u ∈ q.pts, 0 ≤ q.loss d u
  pairs : ∀ u ∈ q.pts, ∀ v ∈ q.pts, u ≠ v →
    0 ≤ q.surplus d u v ∧ (0 < q.surplus d u v → 0 < q.loss d u)
  short : ∀ w ∈ q.rows, d ≤ q.len w → q.len w < 6 →
    ∀ u ∈ q.pts, q.hit w u → 0 < q.loss d u
  change : d = 4 → q.blank = 0 ∧ q.support 3-3 ≤ q.support 4 ∧
    q.support 4 ≤ q.support 3 ∧ q.support 4 ≤ 8 - 2*q.shape 4 - q.shape 5 ∧
    (0 < q.shape 4 → 4 ≤ q.support 4) ∧ (0 < q.shape 5 → 5 ≤ q.support 4) ∧
    ∀ w ∈ q.rows, q.len w = 3 → cnt q.pts (fun u => 0 < q.loss 4 u ∨ q.hit w u) ≤
      if q.sumLoss 3 = 10 then 7 else 9

end Grid

def finiteRows : Prop := ∀ (α : Type) (q : Grid α) (d : Int), ¬ q.Feasible d

end Direct
end EP
#print EP.Direct.finiteRows
#print EP.Direct.Grid.Feasible
