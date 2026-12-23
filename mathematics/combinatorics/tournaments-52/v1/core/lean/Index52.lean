import EnumerateCalls
set_option autoImplicit false
namespace EP.Audit.Mask

-- The loops of the integer checker, restricted to accepted inputs.
def indexedProofs (T : List State) :=
  ∀ q ∈ listed, ∀ s ∈ T.filter eligible, ∀ m ∈ masks q,
    let task : Task11 := ⟨s,q.d,q.r,q.c,q.a,q.b,m⟩
    Arithmetic task task.initial

theorem index_correct {T : List State} : indexedProofs T ↔ arithmeticCover T := by
  constructor
  · intro test s hs d r c a b h cmd m mw eq
    let q : Call := ⟨d,r,c,a,b,h⟩
    exact test q ((exact_listing q).mpr cmd) s hs m ((exact_masks q m).mpr ⟨mw,eq⟩)
  · intro cover q hq s hs m hm
    obtain ⟨mw,eq⟩ := (exact_masks q m).mp hm
    exact cover s hs _ _ _ _ _ _ ((exact_listing q).mp hq) m mw eq

theorem verifiedLower (data : Data) (ok : checks data = true) (cover : indexedProofs data.catalogue)
    {A : Type} (players : List A) (beats : A → A → Prop)
    (tournament : MatchList A players beats) (admissible : 4 ≤ players.length)
    (everyFour : covers4 players beats) :
    53 ≤ players.length :=
  arithmeticBound data ok (index_correct.mp cover) players beats tournament admissible everyFour

theorem verifiedFour (data : Data) (ok : checks data = true) (cover : indexedProofs data.catalogue)
    (M : Fin 52 → Fin 52 → Bool)
    (diag : ∀ i, M i i=false)
    (games : ∀ i j, i ≠ j → M i j ≠ M j i) :
    ∃ a b c d : Fin 52,
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      (∀ w : Fin 52, ¬(M w a=true ∧ M w b=true ∧ M w c=true ∧ M w d=true)) ∧
      (∀ w : Fin 52, (w≠a ∧ w≠b ∧ w≠c ∧ w≠d) →
        M a w=true ∨ M b w=true ∨ M c w=true ∨ M d w=true) :=
  noMatrix data ok (index_correct.mp cover) M diag games

end EP.Audit.Mask
#print EP.Audit.Mask.indexedProofs
#print axioms EP.Audit.Mask.index_correct
#check EP.Audit.Mask.verifiedLower
#print axioms EP.Audit.Mask.verifiedLower
#check EP.Audit.Mask.verifiedFour
#print axioms EP.Audit.Mask.verifiedFour
