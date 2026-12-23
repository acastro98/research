import Realize
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Direct

def all11 (B : Book) : List Matrix := (B 5).flatMap fun p =>
  (B 5).flatMap fun q => completeSet (mat p) (mat q)

def testMap (T : List State) : List Matrix → List Move → Bool
  | [], [] => true
  | s::L, m::W => if hasMove (List.range 11) s 11 T m then testMap T L W else false
  | _, _ => false

def catalogOK (B : Book) (T : List State) (W : List Move) :=
  testMap T (all11 B) W

def eligible (s : State) :=
  (List.range 11).all fun i => (List.range 11).all fun j =>
    i == j || (List.range 11).any fun k => mat s k i && mat s k j

theorem maps_ok (T : List State) (L : List Matrix) (W : List Move)
    (ok : testMap T L W = true) :
    ∀ r ∈ L, ∃ t ∈ T, ∃ g, Iso (List.range 11) (rel r) (List.range 11) (rel (mat t)) g := by
  induction L generalizing W with
  | nil => simp
  | cons a t ih =>
    cases W with
    | nil => simp [testMap] at ok
    | cons m w =>
      rw [testMap] at ok
      split at ok
      · rename_i h
        intro r hr
        rcases List.mem_cons.mp hr with e|e
        · subst r
          obtain ⟨s,u,j,_⟩ := sound_move h
          exact ⟨s,u,_,j⟩
        · exact ih w ok r e
      · contradiction

end Audit
end EP
#print axioms EP.Audit.maps_ok
