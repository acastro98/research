import Catalogue
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

variable {q : Grid α} {f : α → Nat} {s : State} {d : Int}

theorem keep (p : q.Pattern) (a : Iso q.pts q.hit (List.range 11) (rel (mat s)) f) :
    eligible s = true := by
  simp only [eligible,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.any_eq_true,Bool.and_eq_true]
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := a.onto i hi
  obtain ⟨y,hy,rfl⟩ := a.onto j hj
  by_cases e : x=y
  · exact .inl (congrArg f e)
  right
  have H := p.ma x hx y hy e
  have ex : ∃ k ∈ q.pts, q.pair x y k := by
    apply Classical.byContradiction
    intro z
    have Q : q.both x y = 0 := by
      unfold Grid.both cnt
      rw [tot_congr q.pts (g := fun _ => 0)
          (fun k hk => Ineg (fun t => z ⟨k,hk,t⟩)),tot_zero]
    omega
  obtain ⟨k,u,v,w⟩ := ex
  exact ⟨f k,a.mem k u,(a.edge k u x hx).mp v,(a.edge k u y hy).mp w⟩

def represented (T : List State) : Prop :=
  ∀ (α : Type) (q : Grid α) (d : Int), matching q d →
    ∀ s ∈ T.filter eligible, ∀ f, Iso q.pts q.hit (List.range 11) (rel (mat s)) f →
        ¬ q.Feasible d

theorem restrict_rows {m : Int} {c : Cert} {B : Book} {T : List State} {W : List Move}
    (cap : certified m c B = true) (check : catalogOK B T W = true)
    (rows : represented T) : finiteTests := by
  simp only [certified,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',decide_eq_true_eq] at cap
  obtain ⟨⟨⟨⟨zero,up⟩,_⟩,_⟩,_⟩ := cap
  intro α q d m h
  obtain ⟨p,hp,u,hu,A,hA,g,hg⟩ := realize (L:=q.pts) (r:=q.hit)
    ⟨h.distinct,h.skew,h.orient⟩ h.size h.reg B zero up
  have inL : A ∈ all11 B := List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨u,hu,hA⟩⟩
  obtain ⟨s,hs,k,hk⟩ := maps_ok T _ W check A inL
  have iso := hg.trans hk
  exact rows α q d m s (List.mem_filter.mpr ⟨hs,keep h.toPattern iso⟩) _ iso h

theorem byCatalogue {V : Type} [G : Game V] {T : List State} {W : List Move}
    (rows : represented T) (c₄ c₂₆ : Cert) (b₄ b₂₆ : Book)
    (cap : checked 4 c₄ b₄ = true) (special : checked 26 c₂₆ b₂₆ = true)
    (check : catalogOK b₄ T W = true) : ¬S4 V :=
  reduce (restrict_rows (Bool.and_eq_true_iff.mp cap).2 check rows) c₄ c₂₆ b₄ b₂₆ cap special

end
end Audit
end EP
#print axioms EP.Audit.byCatalogue
#check EP.Audit.byCatalogue
