import Extract
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Direct
open Local
variable {i j w u v z : V} {d : Int}


theorem pattern (s : S4 V) (t : Tight i j) : (data i j).Pattern where
  distinct := unique_pick _
  size := by
    have k : ((data i j).pts.length : Int) = 11 := (size_pick (R i j)).trans t.2
    omega
  skew := fun _ _ _ _ h => rev h
  orient := fun _ _ _ _ h => G.total h
  reg := fun u a => (cnt_pick _ _).trans (tight_reg s t (point.mp a))
  ma := fun u _ v _ _ => by rw [both]; exact common_in_R s i j u v
  lengths := by
    intro w a
    rw [len]
    exact ⟨(hit.mp a).2,(side_d s t (hit.mp a).1).2.1⟩
  coverage := by
    intro w _ u _
    obtain ⟨v,a,b,h⟩ := owner s i j w u
    exact ⟨v,point.mpr a,b,fun y => h ⟨a,y⟩⟩
  unions := by
    intro w _ k _
    obtain ⟨v,a,b,c⟩ := avoid_union s i j w k
    exact ⟨v,point.mpr a,fun y => b ⟨a,y⟩,fun y => c ⟨a,y⟩⟩
  triples := by
    intro u a v b z c uv zu zv
    rw [common (point.mp a) (point.mp b) (point.mp c) uv zu zv]
    exact triple_min s u v z

theorem union_count (s : S4 V) (t : Tight i j) (hc : Local.shape i j 3 = 1)
    (a : w ∈ (data i j).rows) (b : (data i j).len w = 3) :
    cnt (data i j).pts (fun u => 0 < (data i j).loss 4 u ∨ (data i j).hit w u) =
    gSum i j 3 := by
  rw [len] at b
  have hw : exception i j 4 w := ⟨⟨(hit.mp a).1,by omega⟩,b⟩
  unfold gSum
  rw [support_union s t hw hc]
  refine (cnt_pick (R i j) _).trans ?_
  apply num_congr
  intro u
  by_cases r : R i j u
  · rw [loss s t (by decide : (3 : Int) ≤ 4) r]
    simp [pos,r,raw,data]
  · simp [pos,r,raw]

theorem mapped (s : S4 V) (t : Tight i j) (bad : J i j ≤ 9 ∨ J i j + g i j ≤ 17) :
    ∃ d : Int, (data i j).Feasible d := by
  have md : ∃ d : Int, (d = 3 ∧ ¬(data i j).move) ∨ (d = 4 ∧ (data i j).move) := by
    by_cases h : (data i j).move
    · exact ⟨4,.inr ⟨rfl,h⟩⟩
    · exact ⟨3,.inl ⟨rfl,h⟩⟩
  obtain ⟨d,hd⟩ := md
  have m (a : (data i j).move) :
      Local.shape i j 3 = 1 ∧ (jSum i j 3 = 9 ∨ jSum i j 3 = 10) := by
    rw [Grid.move,shape i j (by decide : (3:Int) ≤ 3),sumLoss s t (by decide : (3:Int) ≤ 3)] at a
    exact a
  have dd : 3 ≤ d := by omega
  have ad : admissible i j d := hd.elim (fun h => .inl h.1) (fun h => .inr ⟨h.1,(m h.2).1⟩)
  refine ⟨d,pattern s t,?_,hd,?_,?_,?_,?_⟩
  · rw [blank,shape i j (by decide : (3:Int) ≤ 3),shape i j (by decide : (3:Int) ≤ 4),
        shape i j (by decide : (3:Int) ≤ 5),support s t (by decide : (3:Int) ≤ 3)]
    exact listed s t bad
  · intro u a
    rw [loss s t dd (point.mp a)]
    exact er_nn s t (point.mp a) ad
  · intro u a v b ne
    rw [surplus dd (point.mp a) ne,loss s t dd (point.mp a)]
    exact ⟨xr_nn s t ad (point.mp a) (point.mp b),xr_supp s t ad (point.mp a) (point.mp b)⟩
  · intro w a large small u b k
    rw [loss s t dd (point.mp b)]
    rw [len] at large small
    exact er_small s t ad ⟨(hit.mp a).1,large⟩ ⟨point.mp b,k⟩ small
  · intro eq
    obtain ⟨hc,hj⟩ := m ((hd.resolve_left (by omega)).2)
    have h := index4 s t hc hj bad
    dsimp only at h
    rw [blank,support s t (by decide : (3:Int) ≤ 4),support s t (by decide : (3:Int) ≤ 3),
        shape i j (by decide : (3:Int) ≤ 4),shape i j (by decide : (3:Int) ≤ 5)]
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    intro w a b
    rw [union_count s t hc a b,sumLoss s t (by decide : (3:Int) ≤ 3)]
    split <;> omega

theorem local_step (r : finiteRows) (s : S4 V) : ¬localViolation V := by
  rintro ⟨i,j,t,bad⟩
  obtain ⟨d,a⟩ := mapped s t bad
  exact r V (data i j) d a

end Direct
end EP
#print axioms EP.Direct.pattern
#print axioms EP.Direct.mapped
#print axioms EP.Direct.local_step
