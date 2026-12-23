import Roles
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

namespace Flag
open Sample Direct
variable {α : Type}
variable {V : Type} [G : Game V]


variable {m : Int} {lab : V → Prop} {p : Cert}

theorem coord_nn {L : Z} (nonneg : ∀ i ∈ L, 0 ≤ i) (j : Nat) : 0 ≤ coord L j := by
  induction L generalizing j with
  | nil => simp [coord]
  | cons a xs ih =>
    cases j with
    | zero => exact nonneg a (.head _)
    | succ j => exact ih (fun i h => nonneg i (.tail _ h)) j

theorem all1 (a : V) : c1 G.vs G.beats a = e a := rfl
theorem all2 {a b : V} (ne : a ≠ b) : c2 G.vs G.beats a b = x a b := (xoff ne).symm
theorem all3 (a b c : V) : c3 G.vs G.beats a b c = num (T a b c) - 5 := rfl
theorem good3 (s : S4 V) (a b c : V) : 0 ≤ c3 G.vs G.beats a b c :=
  Int.sub_nonneg.mpr (triple_min s a b c)
theorem good4 (s : S4 V) (a b c d : V) : 0 ≤ c4 G.vs G.beats a b c d :=
  Int.sub_nonneg.mpr (common_in_R s a b c d)

theorem one_nn (r : Assigned m lab) (scl : Scalar m p) : 0 ≤ F1 p G.beats G.vs := by
  apply tot_nonneg
  intro a _
  exact Int.add_nonneg (scl.one _ _ (r.vertex a)) (gram_nn _ _ (fun _ => by decide))

theorem guard_nn {t : Prop} {z : Int} (e : t → 0 ≤ z) : 0 ≤ I t * z := by
  by_cases h : t
  · rw [Ipos h,Int.one_mul]; exact e h
  · rw [Ineg h,Int.zero_mul]; decide

theorem two_nn (r : Assigned m lab) (scl : Scalar m p) : 0 ≤ F2 p m G.beats G.vs := by
  unfold F2 twice
  apply tot_nonneg
  intro a _
  apply tot_nonneg
  intro b _
  apply guard_nn
  intro ab
  unfold value2 z2 f2
  rw [all1,all1,all2 (diff ab)]
  apply Int.add_nonneg (scl.two _ _ _ _ _ (r.vertex a) (r.vertex b) (r.arc _ _ ab))
  apply gram_nn
  apply coord_nn
  have ha := r.vertex a
  have hb := r.vertex b
  have hx := (r.arc _ _ ab).1
  unfold player at ha hb
  intro i hi
  simp at hi
  omega

theorem three_nn (s : S4 V) (r : Assigned m lab) (scl : Scalar m p) :
    0 ≤ F3 p G.beats G.vs := by
  unfold F3 thrice twice
  apply tot_nonneg
  intro a _
  apply tot_nonneg
  intro b _
  apply tot_nonneg
  intro c _
  apply guard_nn
  rintro ⟨ab,bc,ac⟩
  unfold value3 z3
  rw [all1,all1,all1,all2 (diff ab),all2 ac,all2 (diff bc),all3]
  exact Int.add_nonneg
    (scl.three _ _ _ _ _ _ _ _ _ _ _ (r.vertex a) (r.vertex b) (r.vertex c) (triangle s r ab bc ac))
    (gram_nn _ _ (fun _ => by decide))

theorem four_nn (s : S4 V) (p : Cert) : 0 ≤ F4 p G.beats G.vs := by
  unfold F4 four thrice twice
  apply tot_nonneg
  intro a _
  apply tot_nonneg
  intro b _
  apply tot_nonneg
  intro c _
  apply tot_nonneg
  intro d _
  apply guard_nn
  intro _
  apply gram_nn
  apply coord_nn
  intro i hi
  simp [f4] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  all_goals first | apply good3 s | apply good4 s

end Flag
end EP
#print axioms EP.Flag.one_nn
#print axioms EP.Flag.two_nn
#print axioms EP.Flag.three_nn
#print axioms EP.Flag.four_nn
