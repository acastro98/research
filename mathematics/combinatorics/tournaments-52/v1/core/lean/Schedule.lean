import Multiplicity
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Direct

-- d=3 keeps the whole incidence column, d=4 keeps only the triple
-- coefficient on the unique 3-row. The other five fields are CLI arguments.
def scheduled (d r c a b h : Int) : Prop :=
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 0 ∧ b = 0 ∧ 1 ≤ h ∧ h ≤ 3) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 0 ∧ b = 2 ∧ 5 ≤ h ∧ h ≤ 5) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 0 ∧ b = 3 ∧ 5 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 0 ∧ b = 4 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 0 ∧ b = 5 ∧ 5 ≤ h ∧ h ≤ 9) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 0 ∧ b = 6 ∧ 5 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 1 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 5) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 1 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 1 ∧ b = 2 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 1 ∧ b = 3 ∧ 5 ≤ h ∧ h ≤ 9) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 1 ∧ b = 4 ∧ 5 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 2 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 2 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 9) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 2 ∧ b = 2 ∧ 5 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 2 ∧ b = 3 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 3 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 0 ∧ c = 0 ∧ a = 3 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 1 ∧ a = 0 ∧ b = 0 ∧ 3 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 0 ∧ c = 1 ∧ a = 0 ∧ b = 3 ∧ 5 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 0 ∧ c = 1 ∧ a = 0 ∧ b = 4 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 1 ∧ a = 1 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 0 ∧ c = 1 ∧ a = 1 ∧ b = 2 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 1 ∧ a = 2 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 1 ∧ a = 2 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 0 ∧ c = 2 ∧ a = 0 ∧ b = 0 ∧ 3 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 0 ∧ c = 2 ∧ a = 0 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 0 ∧ c = 2 ∧ a = 0 ∧ b = 2 ∧ 5 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 0 ∧ c = 2 ∧ a = 1 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 1 ∧ c = 0 ∧ a = 0 ∧ b = 0 ∧ 1 ≤ h ∧ h ≤ 8) ∨
  (d = 3 ∧ r = 1 ∧ c = 0 ∧ a = 0 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 3 ∧ r = 1 ∧ c = 0 ∧ a = 0 ∧ b = 2 ∧ 5 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 1 ∧ c = 0 ∧ a = 0 ∧ b = 3 ∧ 5 ≤ h ∧ h ≤ 5) ∨
  (d = 3 ∧ r = 1 ∧ c = 0 ∧ a = 1 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 6) ∨
  (d = 3 ∧ r = 1 ∧ c = 0 ∧ a = 1 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 5) ∨
  (d = 3 ∧ r = 1 ∧ c = 0 ∧ a = 2 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 4) ∨
  (d = 3 ∧ r = 1 ∧ c = 1 ∧ a = 0 ∧ b = 0 ∧ 3 ≤ h ∧ h ≤ 5) ∨
  (d = 3 ∧ r = 2 ∧ c = 0 ∧ a = 0 ∧ b = 0 ∧ 1 ≤ h ∧ h ≤ 2) ∨
  (d = 4 ∧ r = 0 ∧ c = 1 ∧ a = 0 ∧ b = 1 ∧ 5 ≤ h ∧ h ≤ 7) ∨
  (d = 4 ∧ r = 0 ∧ c = 1 ∧ a = 0 ∧ b = 2 ∧ 5 ≤ h ∧ h ≤ 6) ∨
  (d = 4 ∧ r = 0 ∧ c = 1 ∧ a = 1 ∧ b = 0 ∧ 4 ≤ h ∧ h ≤ 6)

set_option maxHeartbeats 1800000 in
theorem covered {d r c a b g h : Int} (p : Local.profile r c a b g)
    (mode : let j := 14-6*r-3*c-2*a-b
            (d = 3 ∧ ¬(c = 1 ∧ (j = 9 ∨ j = 10)) ∧ h = g) ∨
            (d = 4 ∧ c = 1 ∧ (j = 9 ∨ j = 10) ∧ r = 0 ∧ g-3 ≤ h ∧ h ≤ g ∧
              h ≤ 8-2*a-b ∧ (0 < a → 4 ≤ h) ∧ (0 < b → 5 ≤ h))) :
    scheduled d r c a b h := by
  unfold Local.profile at p
  dsimp only at p mode
  unfold scheduled
  by_cases h1 : d ≤ 3
  · by_cases h2 : r ≤ 1
    · by_cases h3 : r ≤ 0
      · by_cases h4 : c ≤ 1
        · by_cases h5 : c ≤ 0
          · by_cases h6 : a ≤ 1
            · by_cases h7 : a ≤ 0
              · by_cases h8 : b ≤ 3
                · by_cases h9 : b ≤ 2
                  · by_cases h10 : b ≤ 0
                    · exact (.inl (by omega))
                    · exact (.inr (.inl (by omega)))
                  · exact (.inr (.inr (.inl (by omega))))
                · by_cases h9 : b ≤ 5
                  · by_cases h10 : b ≤ 4
                    · exact (.inr (.inr (.inr (.inl (by omega)))))
                    · exact (.inr (.inr (.inr (.inr (.inl (by omega))))))
                  · exact (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))
              · by_cases h8 : b ≤ 2
                · by_cases h9 : b ≤ 1
                  · by_cases h10 : b ≤ 0
                    · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))
                    · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))
                · by_cases h9 : b ≤ 3
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))
            · by_cases h7 : a ≤ 2
              · by_cases h8 : b ≤ 1
                · by_cases h9 : b ≤ 0
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))
                · by_cases h9 : b ≤ 2
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))
              · by_cases h8 : b ≤ 0
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))
          · by_cases h6 : a ≤ 1
            · by_cases h7 : a ≤ 0
              · by_cases h8 : b ≤ 3
                · by_cases h9 : b ≤ 0
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))
                  · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))
              · by_cases h8 : b ≤ 1
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))
            · by_cases h7 : b ≤ 0
              · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))
              · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))
        · by_cases h5 : a ≤ 0
          · by_cases h6 : b ≤ 1
            · by_cases h7 : b ≤ 0
              · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))
              · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))))
            · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))))
          · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))))))
      · by_cases h4 : c ≤ 0
        · by_cases h5 : a ≤ 1
          · by_cases h6 : a ≤ 0
            · by_cases h7 : b ≤ 1
              · by_cases h8 : b ≤ 0
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))))))
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))))))))
              · by_cases h8 : b ≤ 2
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))))))))
                · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))))))))))
            · by_cases h7 : b ≤ 0
              · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))))))))))
              · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))))))))))))
          · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))))))))))))
        · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))))))))))))))
    · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))))))))))))))
  · by_cases h2 : a ≤ 0
    · by_cases h3 : b ≤ 1
      · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))))))))))))))))))))))))))))))))
      · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))))))))))))))))))))))))))))))))))
    · exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by omega))))))))))))))))))))))))))))))))))))))))

end Direct
end EP
#print axioms EP.Direct.covered
