import Decision
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]


def restricted4 (A : V → Prop) (b : V → V → Prop) : Prop :=
  ∀ P : V → Prop, (∀ i, P i → A i) → num P = 4 → ∃ w, A w ∧ ∀ i, P i → b w i

theorem at_most_four {A : V → Prop} {b : V → V → Prop} (size : 4 ≤ num A)
    (s : restricted4 A b) (P : V → Prop) (sub : ∀ i, P i → A i) (h : num P ≤ 4) :
    ∃ w, A w ∧ ∀ i, P i → b w i := by
  have aux (n : Nat) (Q : V → Prop) (t : ∀ i, Q i → A i) (q : num Q + n = 4) :
      ∃ w, A w ∧ ∀ i, Q i → b w i := by
    induction n generalizing Q with
    | zero => exact s Q t (by omega)
    | succ n ih =>
      have lt : num Q < num A := by omega
      obtain ⟨i,u,no⟩ := pick_out lt
      obtain ⟨w,a,k⟩ := ih (fun j => Q j ∨ j = i)
        (fun j v => v.elim (t j) (fun e => e.symm ▸ u)) (by rw [one_more no]; omega)
      exact ⟨w,a,fun j v => k j (.inl v)⟩
  exact aux (4 - num P).toNat P sub (by omega)

def orientOn (A : V → Prop) (b : V → V → Prop) :=
  (∀ i j, A i → A j → b i j → ¬b j i) ∧
  (∀ i j, A i → A j → i ≠ j → b i j ∨ b j i)

-- The outside players all lose to the old ones. Outside games use
-- the arbitrary reference orientation. The original list does not change.
def enlarge (A : V → Prop) (b : V → V → Prop) (t : orientOn A b) : Game V where
  vs := G.vs
  complete := G.complete
  nodup := G.nodup
  size := G.size
  beats := fun i j => if A i then (A j → b i j) else (¬A j ∧ i ▷ j)
  reverse := by
    intro i j
    have := t.1 i j
    have rr : i ▷ j → ¬j ▷ i := rev
    split <;> split <;> grind
  total := by
    intro i j ne
    have := t.2 i j
    have := G.total ne
    split <;> split <;> grind

theorem extension (A : V → Prop) (b : V → V → Prop)
    (t : orientOn A b) (enough : 4 ≤ num A) (s : restricted4 A b) :
    @S4 V (enlarge A b t) := by
  intro P card
  change num P = 4 at card
  have ht := num_le (P := fun i => P i ∧ A i) (Q := P) (fun _ x => x.1)
  obtain ⟨w,a,k⟩ := at_most_four enough s (fun i => P i ∧ A i) (fun _ x => x.2) (by omega)
  refine ⟨w,?_⟩
  intro i x
  change (if A w then (A i → b w i) else (¬A i ∧ w ▷ i))
  rw [if_pos a]
  exact fun v => k i ⟨x,v⟩

theorem noSmaller (rows : Direct.finiteTests) (cap : Flag.test 4) (special : Flag.test 26)
    (A : V → Prop) (b : V → V → Prop) (t : orientOn A b) (enough : 4 ≤ num A) :
    ¬ restricted4 A b :=
  fun s => @reduction52 V (enlarge A b t) rows cap special (extension A b t enough s)

def dominates (P : V → Prop) := ∀ j, ¬ P j → ∃ i, P i ∧ i ▷ j

theorem domination : S4 V ↔ ¬ ∃ P : V → Prop, num P ≤ 4 ∧ dominates P := by
  constructor
  · rintro s ⟨P,h,b⟩
    obtain ⟨w,k⟩ := S4_le s P h
    obtain ⟨i,q,a⟩ := b w (fun p => loop w (k w p))
    exact rev a (k i q)
  · intro no P size
    apply byContradiction
    intro bad
    apply no
    refine ⟨P,by omega,?_⟩
    intro w out
    apply byContradiction
    intro n
    apply bad
    refine ⟨w,?_⟩
    intro i q
    exact (G.total (show w ≠ i by intro e; exact out (e.symm ▸ q))).resolve_right
      (fun a => n ⟨i,q,a⟩)

end EP
#print axioms EP.extension
#print axioms EP.noSmaller
#print axioms EP.domination
