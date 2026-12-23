import AltImplication
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

variable {p i j u v y : V}

def Separated (A : Type) [Game A] := ∀ i j : A, ¬Tight i j
def NullRows (A : Type) [Game A] := ∀ z i : A, Low z → x z i = 0

def Special (q : V) :=
  (1 ≤ e q ∧ e q ≤ 26) ∧ (∀ i, i ≠ q → (e i = 0 ∧ i ▷ q) ∨ (e i = 1 ∧ q ▷ i)) ∧
  (∀ p i, Low p → i ≠ q → x p i = 0)

def smallLaw (A : Type) [Game A] :=
  (∀ i : A, 0 ≤ e i ∧ e i ≤ 4) ∧ NullRows A
def largeLaw (A : Type) [Game A] := ∃ i : A, Special i

theorem sep_base (s : S4 V) (n : Separated V) : Base V := by
  have a : H V := fun i j t => (n i j t).elim
  exact ⟨s,a,fun i => Int.sub_nonneg.mpr (Alternate.minimum_from_H s a i)⟩

theorem sep_quiet (n : Separated V) (l : Low i) : Quiet i :=
  ⟨l,fun ⟨_,j,a⟩ => n _ j a.2⟩

theorem sep_active (n : Separated V) : num (Active (V := V)) = 0 :=
  num_zero (fun i a => (sep_quiet n (i := i) a.1).2 a)

theorem sep_size (b : Base V) (n : Separated V) : num (Quiet (V := V)) = 26 + bonus V := by
  rw [quiet_size b, sep_active n, Int.sub_zero]

theorem sep_cap (b : Base V) (n : Separated V) (a : Q u) :
    d u = 0 ∧ e u = 1 + bonus V := by
  have v := free_size b a
  rw [sep_active n] at v
  have nn : 0 ≤ d u := num_nn _
  have := bonus_one b u
  omega

theorem sep_edge (b : Base V) (n : Separated V) (a : Q u) (w : High i) (ne : i ≠ u) :
    u ▷ i := by
  rcases G.total ne with h|h
  · have r : free u i := ⟨h,fun q => lo_not q.1 w⟩
    have d1 : 1 ≤ d u := num_ge r
    have d0 := (sep_cap b n a).1
    omega
  · exact h

theorem sep_Q_high (b : Base V) (n : Separated V) (a : Q u) : High u :=
  (lo_hi b u).resolve_left (fun l => Q_not_quiet a (sep_quiet n l))

theorem sep_one (b : Base V) (n : Separated V) (a : Q u) (c : Q v) :
    u = v := by
  apply byContradiction
  intro ne
  exact rev (sep_edge b n a (sep_Q_high b n c) (Ne.symm ne))
    (sep_edge b n c (sep_Q_high b n a) ne)

theorem sep_special (b : Base V) (n : Separated V) (a : Q u) : Special u := by
  have H := (sep_cap b n a).2
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · have := bonus_nn b
    omega
  · have t := num_nn (Out u)
    rw [out_degree] at t
    omega
  · intro i ne
    rcases lo_hi b i with l|h
    · exact .inl ⟨l,a _ (sep_quiet n l)⟩
    · have := bonus_two b ne
      refine .inr ⟨?_,sep_edge b n a h ne⟩
      unfold High at h; omega
  · intro z i l ne
    have xu := nonnegX b.s (n z i)
    apply byContradiction
    intro nz
    exact ne (sep_one b n (positive_Q b (sep_quiet n l) (by omega)) a)

theorem sep_first (b : Base V) (n : Separated V) : NullRows V ∨ largeLaw V := by
  by_cases some : ∃ q : V, Q q
  · obtain ⟨q,a⟩ := some
    exact .inr ⟨q,sep_special b n a⟩
  left
  intro z i l
  have := nonnegX b.s (n z i)
  apply byContradiction
  intro nz
  exact some ⟨i,positive_Q b (sep_quiet n l) (by omega)⟩

end EP
#print axioms EP.sep_first
