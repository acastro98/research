import ExtensionAll
set_option autoImplicit false
set_option grind.warning false
namespace EP.Audit.Mask
open EP.Flag

structure Data where
  cap : Cert
  special : Cert
  smallBook : Book
  largeBook : Book
  catalogue : List State
  moves : List Move

def checks (x : Data) :=
  checked 4 x.cap x.smallBook &&
  checked 26 x.special x.largeBook &&
  catalogOK x.smallBook x.catalogue x.moves

theorem impossible52 (x : Data) (a : checks x = true)
    (b : searchClosed x.catalogue) (A : Type) (G : Game A) : ¬ @S4 A G := by
  simp only [checks,Bool.and_eq_true] at a
  exact @no52 A G x.catalogue x.moves b x.cap x.special x.smallBook x.largeBook a.1.1 a.1.2 a.2

-- No assumption on vertex symmetries, transitivity or the degree sequence.
theorem lower53 (x : Data) (verified : checks x = true)
    (trees : searchClosed x.catalogue) {A : Type} (players : List A) (beats : A → A → Prop)
    (tournament : MatchList A players beats) (admissible : 4 ≤ players.length)
    (everyFour : covers4 players beats) :
    53 ≤ players.length := by
  apply Classical.byContradiction
  intro small
  exact lift_to_52 (impossible52 x verified trees) (52-players.length)
    tournament admissible (by omega) everyFour

theorem lower53Weights (x : Data) (verified : checks x = true)
    (unsat : noWeights x.catalogue) {A : Type} (players : List A) (beats : A → A → Prop)
    (tournament : MatchList A players beats) (admissible : 4 ≤ players.length)
    (everyFour : covers4 players beats) :
    53 ≤ players.length := by
  simp only [checks,Bool.and_eq_true] at verified
  have pm : ∀ (V : Type) (G : Game V), ¬ @S4 V G := fun V G =>
    @byMasks V G x.catalogue x.moves unsat x.cap x.special x.smallBook x.largeBook
      verified.1.1 verified.1.2 verified.2
  apply Classical.byContradiction
  intro small
  exact lift_to_52 pm (52-players.length) tournament admissible (by omega) everyFour

end EP.Audit.Mask
#print EP.Audit.Mask.checks
#print EP.Audit.Mask.MatchList
#print EP.Audit.Mask.covers4
#check EP.Audit.Mask.impossible52
#check EP.Audit.Mask.lower53
#check EP.Audit.Mask.lower53Weights
#print axioms EP.Audit.Mask.impossible52
#print axioms EP.Audit.Mask.lower53
#print axioms EP.Audit.Mask.lower53Weights
