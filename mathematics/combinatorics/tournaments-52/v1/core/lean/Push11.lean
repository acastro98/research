import LossTotal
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

theorem push_ok (p : q.Feasible d) (t : Transfer q s f) :
    System11 s d q.blank (q.shape 3) (q.shape 4) (q.shape 5) (supp q f d) (counts q f) where
  domain m _ := by
    have r : 0 ≤ q.blank := p.raw.1
    unfold Grid.blank at r
    have le := count_max q.rows (fun w => tag q f w = m)
    exact ⟨tot_nonneg _ (fun w _ => Inonneg _), Int.le_trans le (by omega)⟩
  count := Transfer.total q f
  three := t.shape 3
  four := t.shape 4
  five := t.shape 5
  range m _ pos := by
    obtain ⟨w,h,rfl⟩ := present pos
    rw [t.width]
    exact p.lengths w h
  legal m _ pos i a := by
    obtain ⟨w,h,rfl⟩ := present pos
    obtain ⟨u,b,rfl⟩ := t.iso.onto i a
    obtain ⟨k,v,e,n⟩ := p.coverage w h u b
    exact ⟨f k,t.iso.mem k v,(t.iso.edge k v u b).mp e,by rw [t.arrow w v];exact n⟩
  unions m _ b n _ c := by
    obtain ⟨w,h,rfl⟩ := present b
    obtain ⟨x,g,rfl⟩ := present c
    obtain ⟨k,v,e,y⟩ := p.unions w h x g
    refine ⟨f k,t.iso.mem k v,?_⟩
    rw [t.arrow w v,t.arrow x v]
    exact ⟨e,y⟩
  support i a := by
    obtain ⟨u,b,rfl⟩ := t.iso.onto i a
    rw [t.eEq d b,t.positive d b]
    exact ⟨p.points u b,.rfl⟩
  pairs i a j b ne := by
    obtain ⟨u,g,rfl⟩ := t.iso.onto i a
    obtain ⟨v,h,rfl⟩ := t.iso.onto j b
    rw [t.xEq d g h,t.positive d g]
    exact p.pairs u g v h (fun e => ne (congrArg f e))
  triples i a j b k c ij ki kj := by
    obtain ⟨u,r,rfl⟩ := t.iso.onto i a
    obtain ⟨v,tv,rfl⟩ := t.iso.onto j b
    obtain ⟨w,z,rfl⟩ := t.iso.onto k c
    rw [t.sEq r tv z]
    have := p.triples u r v tv w z (fun e => ij (congrArg f e))
      (fun e => ki (congrArg f e)) (fun e => kj (congrArg f e))
    omega
  short m _ b d1 d2 i a iw := by
    obtain ⟨w,g,rfl⟩ := present b
    obtain ⟨u,h,rfl⟩ := t.iso.onto i a
    rw [t.width] at d1 d2
    rw [t.arrow w h] at iw
    rw [t.positive d h]
    exact p.short w g d1 d2 u h iw
  reduced eq m _ b c := by
    obtain ⟨w,h,rfl⟩ := present b
    rw [t.width] at c
    rw [t.merged,eq,←balance p.toPattern]
    exact (p.change eq).2.2.2.2.2.2 w h c

theorem finite11 {T : List State} (no : noWeights T) : represented T := by
  intro α q d a s hs f iso H
  have t : Transfer q s f := ⟨H.toPattern,iso⟩
  exact no s hs _ _ _ _ _ _ a _ (member _) (t.support d) _ (push_ok H t)

theorem byMasks {V : Type} [G : Game V] {T : List State} {W : List Move}
    (rows : noWeights T) (c₄ c₂₆ : Cert) (b₄ b₂₆ : Book)
    (cap : checked 4 c₄ b₄ = true) (special : checked 26 c₂₆ b₂₆ = true)
    (check : catalogOK b₄ T W = true) : ¬S4 V :=
  byCatalogue (finite11 rows) c₄ c₂₆ b₄ b₂₆ cap special check

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.byMasks
#check EP.Audit.Mask.byMasks
