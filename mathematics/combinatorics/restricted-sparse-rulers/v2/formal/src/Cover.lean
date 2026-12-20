import Prefixes

/-! A finite syntax for a proof covering closed rectangles. Every cut
induces two closed subintervals, and either may be used on their overlap. -/
namespace ER01.Cert
noncomputable section

inductive Cover where
  | cell (d : ℕ) (words : Signs)
  | vertical (atX : ℤ) (left right : Cover)
  | horizontal (atY : ℤ) (bottom top : Cover)

def units (a : ℤ) : ℝ := (a:ℝ) / 1000000000

def Local (l r b t : ℝ) (d : ℕ) (T : Signs) : Prop :=
  ∀ x y σ : ℝ, x ∈ Set.Icc l r → y ∈ Set.Icc b t → σ ∈ Set.Icc (0:ℝ) 1 →
    ∃ (W : Fin (d+1) → Window) (Z : Row),
      (∀ j, ProjectedDisk x y σ (W j)) ∧ Cap x y σ Z 1 ∧
        Leaves (OneLeaf x y σ Z W) T 1 (fun _ => true)

def Obligations : Cover → ℝ → ℝ → ℝ → ℝ → Prop
  | .cell d T, l,r,b,t => Local l r b t d T
  | .vertical x left right, l,r,b,t =>
      Obligations left l (units x) b t ∧ Obligations right (units x) r b t
  | .horizontal y bottom top, l,r,b,t =>
      Obligations bottom l r b (units y) ∧ Obligations top l r (units y) t

def External (C : Cover) : Prop :=
  0 < delta ∧ Covered 25 ∧ Covered 57 ∧
    Obligations C (units (-2000000)) (units 1002000000) (units (-2000000)) (units 1002000000)

lemma localize (C : Cover) {x y σ l r b t : ℝ}
    (h : Obligations C l r b t) (hx : x ∈ Set.Icc l r)
    (hy : y ∈ Set.Icc b t) (hs : σ ∈ Set.Icc (0:ℝ) 1) :
    ∃ (d : ℕ) (W : Fin d → Window), (∀ j, ProjectedDisk x y σ (W j)) ∧
      GridWords x y σ W := by
  induction C generalizing l r b t with
  | cell d T =>
    rw [Obligations] at h
    obtain ⟨W,Z,disks,cap,leaves⟩ := h x y σ hx hy hs
    exact ⟨d+1,W,disks,words_from_leaves cap leaves⟩
  | vertical a _ _ left right =>
    rw [Obligations] at h
    rcases le_total x (units a) with h1|h1
    · exact left h.1 ⟨hx.1,h1⟩ hy
    · exact right h.2 ⟨h1,hx.2⟩ hy
  | horizontal a _ _ bottom top =>
    rw [Obligations] at h
    rcases le_total y (units a) with h1|h1
    · exact bottom h.1 hx ⟨hy.1,h1⟩
    · exact top h.2 hx ⟨h1,hy.2⟩

lemma initial_range {x : ℝ} (h : inBand x) :
    x ∈ Set.Icc (units (-2000000)) (units 1002000000) := by
  have a : units (-2000000) = -1/500 := by norm_num [units]
  have b : units 1002000000 = 501/500 := by norm_num [units]
  rwa [a,b]

theorem projected_of_cover {C : Cover} (h : External C) : ProjectedTest := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x y σ hx hy hs
  exact localize C h.2.2.2 (initial_range hx) (initial_range hy) hs

end
end ER01.Cert
#print ER01.Cert.External
#print ER01.Cert.Local
#print ER01.Cert.OneLeaf
#print axioms ER01.Cert.localize
#print axioms ER01.Cert.projected_of_cover
