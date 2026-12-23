import Initial11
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

-- Integers in the schedule. The filtered catalogue may contain repetitions.
def searchClosed (T : List State) : Prop :=
  ∀ s ∈ T.filter eligible, ∀ d r c a b h, scheduled d r c a b h →
    ∀ K ∈ words, weight K = h →
      let R : Task11 := ⟨s,d,r,c,a,b,K⟩
      Refuted R.feasible R.initial

theorem search_impl {T : List State} (trees : searchClosed T) : represented T := by
  intro α q d h s hs f iso H
  have t : Transfer q s f := ⟨H.toPattern,iso⟩
  let D : Instance := ⟨s,d,q.blank,q.shape 3,q.shape 4,q.shape 5,supp q f d,counts q f,
    push_ok H t,member _,transferred t,by rw [t.support d];exact h⟩
  have root : Refuted D.task.feasible D.task.initial :=
    trees _ hs _ _ _ _ _ _ h _ (member _) (t.support d)
  exact soundness root D.values ⟨D,rfl,rfl⟩ D.initial_ok

theorem no52 {V : Type} [G : Game V] {T : List State} {W : List Move}
    (trees : searchClosed T) (c₄ c₂₆ : Cert) (b₄ b₂₆ : Book)
    (cap : checked 4 c₄ b₄ = true) (special : checked 26 c₂₆ b₂₆ = true)
    (check : catalogOK b₄ T W = true) : ¬S4 V :=
  byCatalogue (search_impl trees) c₄ c₂₆ b₄ b₂₆ cap special check


end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.no52
#check EP.Audit.Mask.no52
#print EP.Audit.Mask.searchClosed
