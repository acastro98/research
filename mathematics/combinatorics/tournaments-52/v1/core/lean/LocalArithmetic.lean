import ReasonTree
import Question52
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP.Audit.Mask
open EP.Flag EP.Direct EP.Audit.Mask.Instance
variable {D : Instance} {R : Task11} {B : Box11}
variable {i p m u : Nat} {k : Int} {v : Slot}

def arithmeticCover (T : List State) :=
  ∀ s ∈ T.filter eligible, ∀ d r c a b h, scheduled d r c a b h →
    ∀ K ∈ words, weight K = h →
      let problem : Task11 := ⟨s,d,r,c,a,b,K⟩
      Arithmetic problem problem.initial

theorem cover_ok {T : List State} (a : arithmeticCover T) : searchClosed T := by
  intro s l d r c a' b h sh K hw eq
  exact arithmetic_ok (a s l d r c a' b h sh K hw eq)

theorem arithmeticBound (data : Data) (ok : checks data = true) (cover : arithmeticCover data.catalogue)
    {A : Type} (players : List A) (beats : A → A → Prop)
    (tournament : MatchList A players beats) (admissible : 4 ≤ players.length)
    (everyFour : covers4 players beats) :
    53 ≤ players.length :=
  lower53 data ok (cover_ok cover) players beats tournament admissible everyFour

theorem noMatrix (data : Data) (ok : checks data = true) (cover : arithmeticCover data.catalogue)
    (M : Fin 52 → Fin 52 → Bool)
    (diag : ∀ i, M i i=false)
    (games : ∀ i j, i ≠ j → M i j ≠ M j i) :
    ∃ a b c d : Fin 52,
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      (∀ w : Fin 52, ¬(M w a=true ∧ M w b=true ∧ M w c=true ∧ M w d=true)) ∧
      (∀ w : Fin 52, (w≠a ∧ w≠b ∧ w≠c ∧ w≠d) →
        M a w=true ∨ M b w=true ∨ M c w=true ∨ M d w=true) :=
  EP.MatrixAudit.quartet data ok (cover_ok cover) M diag games

end EP.Audit.Mask
end
#print EP.Audit.Mask.arithmeticCover
#check EP.Audit.Mask.arithmeticBound
#print axioms EP.Audit.Mask.arithmeticBound
#check EP.Audit.Mask.noMatrix
#print axioms EP.Audit.Mask.noMatrix
