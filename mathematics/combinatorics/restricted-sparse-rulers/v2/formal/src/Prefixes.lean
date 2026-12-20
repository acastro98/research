import Global

/-! A prefix test uses one canonical completion. Suffix coefficients
are zero. Every internal vertex supplies both descendants. -/
namespace ER01.Cert
open Finset
noncomputable section

inductive Signs where
  | leaf
  | fork (zero one : Signs)

def put (f : ℕ → Bool) (n : ℕ) (b : Bool) : ℕ → Bool :=
  fun i => if i=n then b else f i

def Leaves (Pass : ℕ → (ℕ → Bool) → Prop) : Signs → ℕ → (ℕ → Bool) → Prop
  | .leaf, m, f => Pass m f
  | .fork L R, m, f => Leaves Pass L (m+1) (put f m false) ∧
                        Leaves Pass R (m+1) (put f m true)

def same (m : ℕ) (f g : ℕ → Bool) := ∀ i < m, f i = g i

lemma advance {m : ℕ} {f g : ℕ → Bool} (h : same m f g) :
    same (m+1) (put f m (g m)) g := by
  intro i hi
  by_cases e : i=m
  · simp [put,e]
  · simp only [put,if_neg e]
    exact h i (by omega)

theorem signs_complete {Pass : ℕ → (ℕ → Bool) → Prop} (T : Signs)
    {g f : ℕ → Bool} {m : ℕ} (H : Leaves Pass T m f) (s : same m f g) :
    ∃ n k, Pass n k ∧ same n k g := by
  induction T generalizing f m with
  | leaf => exact ⟨m,f,H,s⟩
  | fork L R left right =>
    rw [Leaves] at H
    have e := advance s
    cases b : g m with
    | false =>
      rw [b] at e
      exact left H.1 e
    | true =>
      rw [b] at e
      exact right H.2 e

variable {n : ℕ}
def extFlag (f : Fin (n+1) → Bool) (j : ℕ) : Bool :=
  if h : j < n+1 then f ⟨j,h⟩ else false

lemma ext_at (f : Fin (n+1) → Bool) (j : Fin (n+1)) :
    extFlag f j.val = f j := by simp [extFlag,j.isLt]

lemma start_word (f : Fin (n+1) → Bool) (e : f 0 = true) :
    same 1 (fun _ => true) (extFlag f) := by
  intro i hi
  have z : i=0 := by omega
  subst i
  exact e.symm.trans (ext_at f 0).symm

lemma zero_mode (Z : Row) (W : Fin (n+1) → Window) (j : Fin (n+1)) (b : Bool) (t : ℝ) :
    testMode (W j) b 0 (combination (features Z W) (fun _ => 0))
      (charge (budget W) (fun _ => 0)) t = 0 := by
  have e : plain 0 = 0 := rfl
  have p (c : ℂ) : c • (0:Row) = 0 := by rw [← e,plain_scale,mul_zero]
  simp [testMode,combination,charge,fee,zero_row,p,e]

def OneLeaf (x y σ : ℝ) (Z : Row) (W : Fin (n+1) → Window)
    (m : ℕ) (flag : ℕ → Bool) : Prop :=
  m ≤ n+1 ∧ ∃ (C : ℂ) (c : Fin (n+1) → ℂ) (u : Fin (n+1) → Option (Fin (n+1)) → ℂ),
    (∀ j : Fin (n+1), m ≤ j.val → c j = 0 ∧ u j = fun _ => 0) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, MarkHull x y σ (features Z W) (budget W)
      (plain (C * phase angle t) + (∑ j, testMode (W j) (flag j.val) (c j)
         (combination (features Z W) (u j)) (charge (budget W) (u j)) t)
        - plain (‖C‖ * price σ : ℝ))

theorem words_from_leaves {x y σ : ℝ} {Z : Row} {W : Fin (n+1) → Window} {T : Signs}
    (cap : Cap x y σ Z 1) (leaves : Leaves (OneLeaf x y σ Z W) T 1 (fun _ => true)) :
    GridWords x y σ W := by
  refine ⟨Z,0,cap,?_⟩
  intro flag bit
  obtain ⟨m,k,⟨_,C,c,u,pad,ok⟩,agree⟩ := signs_complete T leaves (start_word flag bit)
  refine ⟨C,c,u,?_⟩
  intro t ht
  have E (j : Fin (n+1)) : testMode (W j) (k j.val) (c j)
        (combination (features Z W) (u j)) (charge (budget W) (u j)) t =
      testMode (W j) (flag j) (c j)
        (combination (features Z W) (u j)) (charge (budget W) (u j)) t := by
    by_cases h : j.val < m
    · rw [agree _ h,ext_at]
    · obtain ⟨a,b⟩ := pad j (le_of_not_gt h)
      rw [a,b,zero_mode,zero_mode]
  have H := ok t ht
  simp_rw [E] at H
  exact H

end
end ER01.Cert
#print axioms ER01.Cert.signs_complete
#print axioms ER01.Cert.words_from_leaves
