import System11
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

variable {q : Grid α} {s : State} {f : α → Nat} {d : Int}

def push (q : Grid α) (f : α → Nat) (P : α → Prop) (i : Nat) :=
  ∃ x ∈ q.pts, f x = i ∧ P x
def tag (q : Grid α) (f : α → Nat) (w : α) := pack 11 (push q f (q.hit w))
def supp (q : Grid α) (f : α → Nat) (d : Int) :=
  pack 11 (push q f (fun u => 0 < q.loss d u))
def counts (q : Grid α) (f : α → Nat) := copiesOf q.rows (tag q f)

structure Transfer (q : Grid α) (s : State) (f : α → Nat) : Prop where
  pat : q.Pattern
  iso : Iso q.pts q.hit cols (rel (mat s)) f

namespace Transfer
variable (t : Transfer q s f)
include t

theorem packed (P : α → Prop) {i : α} (a : i ∈ q.pts) :
    has (pack 11 (push q f P)) (f i) ↔ P i := by
  rw [correct _ (t.iso.mem i a)]
  constructor
  · rintro ⟨x,hx,e,b⟩
    exact t.iso.inj x hx i a e ▸ b
  · exact fun b => ⟨i,a,rfl,b⟩

theorem arrow (w : α) {i : α} (a : i ∈ q.pts) :
    has (tag q f w) (f i) = q.hit w i := propext (t.packed _ a)
theorem positive (d : Int) {i : α} (a : i ∈ q.pts) :
    has (supp q f d) (f i) = (0 < q.loss d i) := propext (t.packed _ a)

theorem width (w : α) : weight (tag q f w) = q.len w := by
  symm
  simp only [Grid.len,Grid.support,Grid.both,paired,joined3,weight,cnt]
  refine t.iso.total t.pat.distinct (show cols.Nodup from List.nodup_range) ?_
  intro i hi
  rw [t.arrow w hi]

theorem support (d : Int) : weight (supp q f d) = q.support d := by
  symm
  simp only [Grid.len,Grid.support,Grid.both,paired,joined3,weight,cnt]
  refine t.iso.total t.pat.distinct (show cols.Nodup from List.nodup_range) ?_
  intro i hi
  rw [t.positive d hi]

theorem merged (d : Int) (w : α) :
    weight (supp q f d ||| tag q f w) =
    cnt q.pts (fun i => 0 < q.loss d i ∨ q.hit w i) := by
  symm
  simp only [Grid.len,Grid.support,Grid.both,paired,joined3,weight,cnt]
  refine t.iso.total t.pat.distinct (show cols.Nodup from List.nodup_range) ?_
  intro i hi
  rw [propext (union _ _ _),t.arrow w hi,t.positive d hi]

omit t in
theorem total (q : Grid α) (f : α → Nat) :
    tot words (counts q f) = 39 - q.blank := by
  have E := sum_copies q.rows (tag q f) (fun _ _ => member _) (fun _ => 1)
  simp only [Int.mul_one,count_one] at E
  unfold counts Grid.blank
  exact E.trans (by omega)

omit t in
theorem tally (q : Grid α) (f : α → Nat) (P : Nat → Prop) :
    sum (counts q f) P = cnt q.rows (fun w => P (tag q f w)) :=
  sum_copies q.rows (tag q f) (fun _ _ => member _) (fun m => I (P m))

theorem shape (k : Int) : sizeCount (counts q f) k = q.shape k := by
  rw [sizeCount,tally]
  simp only [t.width,Grid.shape]

theorem eEq (d : Int) {i : α} (hi : i ∈ q.pts) :
    excess (counts q f) d (f i) = q.loss d i := by
  rw [excess,tally]
  simp only [t.width,t.arrow _ hi,Grid.loss,Grid.rate]

theorem pEq {i j : α} (a : i ∈ q.pts) (b : j ∈ q.pts) :
    paired s (f i) (f j) = q.both i j := by
  symm
  simp only [Grid.len,Grid.support,Grid.both,paired,joined3,weight,cnt]
  refine t.iso.total t.pat.distinct (show cols.Nodup from List.nodup_range) ?_
  intro u hu
  simp only [Grid.pair,t.iso.ar hu a,t.iso.ar hu b,rel]

theorem xEq (d : Int) {i j : α} (a : i ∈ q.pts) (b : j ∈ q.pts) :
    extra s (counts q f) d (f i) (f j) = q.surplus d i j := by
  rw [extra,tally,t.pEq a b]
  simp only [t.width,t.arrow _ a,t.arrow _ b,Grid.surplus,Grid.rate,Grid.pair]

theorem sEq {i j k : α} (a : i ∈ q.pts) (b : j ∈ q.pts) (c : k ∈ q.pts) :
    slack s (counts q f) (f i) (f j) (f k) = q.common i j k - 5 := by
  have eq : cnt q.pts (q.tri i j k) = joined3 s (f i) (f j) (f k) := by
    simp only [Grid.len,Grid.support,Grid.both,paired,joined3,weight,cnt]
    refine t.iso.total t.pat.distinct (show cols.Nodup from List.nodup_range) ?_
    intro u hu
    simp only [Grid.tri,Grid.pair,t.iso.ar hu a,t.iso.ar hu b,t.iso.ar hu c,rel]
  rw [slack,tally,Grid.common,eq]
  simp only [t.arrow _ a,t.arrow _ b,t.arrow _ c,Grid.tri,Grid.pair]
  rfl

end Transfer

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Transfer.sEq
