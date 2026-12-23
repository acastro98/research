import Band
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

variable {m z i j k : Nat}
theorem nonzero (h : 0 < weight m) : ∃ i ∈ cols, has m i := by
  apply Classical.byContradiction
  intro b
  unfold weight cnt at h
  rw [tot_congr cols (g := fun _ => 0) (fun u hu => Ineg (fun e => b ⟨u,hu,e⟩)),tot_zero] at h
  omega

theorem single (a : weight m = 1) :
    ∃ i ∈ cols, ∀ z, sub m z ↔ has z i := by
  obtain ⟨i,hi,win⟩ := nonzero (m:=m) (by omega)
  refine ⟨i,hi,fun z => ⟨fun h => h i hi win,?_⟩⟩
  intro h j hj e
  have b : ∀ l ∈ cols, I (l=i) ≤ I (has m l) :=
    fun l _ => Imono (fun eq => eq.symm ▸ win)
  have f := single_loss cols b hj
  rw [atom_one (L:=cols) List.nodup_range hi,Ipos e] at f
  by_cases q : j=i
  · exact q.symm ▸ h
  rw [Ineg q] at f
  unfold weight cnt at a
  omega

theorem pair (b : m ∈ words) (a : weight m = 2) :
    ∃ i ∈ cols, ∃ j ∈ cols, i ≠ j ∧ ∀ z, sub m z ↔ has z i ∧ has z j := by
  obtain ⟨j,hj,h⟩ := nonzero (m:=m) (by omega)
  have d := remove_size b hj h
  obtain ⟨i,hi,e⟩ := single (m:=erase m j) (by omega)
  have ij := (del_iff m j hi).mp ((e _).mp (ident _))
  refine ⟨i,hi,j,hj,ij.2,fun z => ⟨fun w => ⟨w i hi ij.1,w j hj h⟩,?_⟩⟩
  rintro ⟨u,v⟩ k hk f
  by_cases g : k=j
  · exact g.symm ▸ v
  exact (e _).mpr u _ hk ((del_iff m j hk).mpr ⟨f,g⟩)

theorem triple (b : m ∈ words) (a : weight m = 3) :
    ∃ i ∈ cols, ∃ j ∈ cols, ∃ k ∈ cols, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
        ∀ z, sub m z ↔ (has z i ∧ has z j) ∧ has z k := by
  obtain ⟨k,hk,h⟩ := nonzero (m:=m) (by omega)
  have d := remove_size b hk h
  obtain ⟨i,hi,j,hj,ne,e⟩ := pair (del_mem m k) (by omega)
  have t := (e _).mp (ident _)
  have ik := (del_iff m k hi).mp t.1
  have jk := (del_iff m k hj).mp t.2
  refine ⟨i,hi,j,hj,k,hk,ne,Ne.symm ik.2,Ne.symm jk.2,fun z =>
    ⟨fun w => ⟨⟨w i hi ik.1,w j hj jk.1⟩,w k hk h⟩,?_⟩⟩
  rintro ⟨u,v⟩ l hl f
  by_cases g : l=k
  · exact g.symm ▸ v
  exact (e _).mpr u _ hl ((del_iff m k hl).mpr ⟨f,g⟩)

def wins (s : State) (i : Nat) := pack 11 (fun j => mat s i j)

theorem win_bit (s : State) (i : Nat) (h : j ∈ cols) :
    has (wins s i) j = (mat s i j = true) := propext (correct _ h)

structure Regular (s : State) : Prop where
  out : ∀ i ∈ cols, weight (wins s i) = 5
  pre : ∀ i ∈ cols, cnt cols (fun k => mat s k i) = 5
  skew : ∀ i ∈ cols, ∀ j ∈ cols, mat s i j → ¬mat s j i

theorem transferred {q : Grid α} {s : State} {f : α → Nat} (t : Transfer q s f) :
    Regular s where
  pre i hi := by
    obtain ⟨x,hx,rfl⟩ := t.iso.onto i hi
    rw [←t.pat.reg x hx]
    symm
    unfold cnt
    refine t.iso.total t.pat.distinct (show cols.Nodup from List.nodup_range) ?_
    intro z hz
    simp only [t.iso.ar hz hx,rel]
  skew i hi j hj := by
    obtain ⟨x,hx,rfl⟩ := t.iso.onto i hi
    obtain ⟨y,hy,rfl⟩ := t.iso.onto j hj
    exact fun a b => t.pat.skew x hx y hy ((t.iso.edge x hx y hy).mpr a) ((t.iso.edge y hy x hx).mpr b)
  out i hi := by
    obtain ⟨x,hx,rfl⟩ := t.iso.onto i hi
    have split : tot q.pts (fun v => I (q.hit x v)) =
        tot q.pts (fun v => 1-I (v=x)-I (q.hit v x)) := by
      apply tot_congr
      intro v hv
      have n := t.pat.skew x hx v hv
      have r := t.pat.orient x hx v hv
      by_cases e : v=x
      · subst v
        have u : ¬q.hit x x := fun a => n a a
        simp [I,u]
      rcases r (Ne.symm e) with a|a
      · simp [I,e,a,n a]
      · simp [I,e,a,show ¬ q.hit x v from fun h => n h a]
    rw [tot_sub,tot_sub,count_one,t.pat.size,atom_one t.pat.distinct hx] at split
    have eq := t.pat.reg x hx
    unfold cnt at eq
    rw [eq] at split
    have eq2 : tot q.pts (fun v => I (q.hit x v)) = weight (wins s (f x)) := by
      unfold weight cnt
      refine t.iso.total t.pat.distinct (show cols.Nodup from List.nodup_range) ?_
      intro v hv
      simp only [win_bit s _ (t.iso.mem v hv),t.iso.ar hx hv,rel]
    rw [←eq2,split]
    rfl

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.transferred
