import Explicit
set_option autoImplicit false
set_option grind.warning false
open Classical
namespace EP.MatrixAudit
open EP.Audit.Mask

theorem cutoff (x : Data) (data : checks x = true)
    (localProofs : searchClosed x.catalogue) {n : Nat} (admissible : 4 ≤ n)
    (M : Matrix n) (games : tournament M) (wins : everyFour M) : 53 ≤ n := by
  have H := lower53 x data localProofs (List.finRange n) _
    (match_list games) (by rwa [List.length_finRange]) (to_covers games wins)
  rwa [List.length_finRange] at H

theorem quartet (x : Data) (data : checks x = true)
    (localProofs : searchClosed x.catalogue)
    (M : Fin 52 → Fin 52 → Bool)
    (diag : ∀ i, M i i=false)
    (games : ∀ i j, i ≠ j → M i j ≠ M j i) :
    ∃ a b c d : Fin 52,
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      (∀ w : Fin 52, ¬(M w a=true ∧ M w b=true ∧ M w c=true ∧ M w d=true)) ∧
      (∀ w : Fin 52, (w≠a ∧ w≠b ∧ w≠c ∧ w≠d) →
        M a w=true ∨ M b w=true ∨ M c w=true ∨ M d w=true) := by
  have t : tournament M := ⟨diag,games⟩
  have neg : ¬everyFour M := fun w => (by decide : ¬53 ≤ 52) (cutoff x data localProofs (by decide) M t w)
  have ex : ∃ a b c d, apart a b c d ∧ ¬∃ w, outside a b c d w ∧ beatsAll M a b c d w := by
    apply Classical.byContradiction
    intro z
    apply neg
    intro a b c d u
    exact Classical.byContradiction (fun h => z ⟨a,b,c,d,u,h⟩)
  obtain ⟨a,b,c,d,⟨a1,a2,a3,b1,b2,c1⟩,h⟩ := ex
  have different {w k : Fin 52} (e : M w k=true) : w≠k :=
    fun r => Bool.false_ne_true ((diag w).symm.trans (r.symm ▸ e))
  have no (w : Fin 52) : ¬(M w a=true ∧ M w b=true ∧ M w c=true ∧ M w d=true) := by
    intro q
    exact h ⟨w,⟨different q.1,different q.2.1,different q.2.2.1,different q.2.2.2⟩,q⟩
  refine ⟨a,b,c,d,a1,a2,a3,b1,b2,c1,no,?_⟩
  rintro w ⟨wa,wb,wc,wd⟩
  have total := (match_list t).total
  have qa := total w a wa
  have qb := total w b wb
  have qc := total w c wc
  have qd := total w d wd
  specialize no w
  grind

end EP.MatrixAudit
#print EP.MatrixAudit.everyFour
#check EP.MatrixAudit.cutoff
#check EP.MatrixAudit.quartet
#print axioms EP.MatrixAudit.cutoff
#print axioms EP.MatrixAudit.quartet
