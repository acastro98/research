import Lift
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

theorem away_eq (n i : Nat) : away n i = dropV (List.range n) i := by
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,decide_eq_true_eq]

theorem recorded {m : Int} {p : Cert} {B : Book}
    (down : ∀ n, n<8 → downCheck B n = true)
    (vals : ∀ n, n<8 → valueCheck m p B n = true)
    (n : Nat) (nl : n≤7) (s : State) (mem : s ∈ B n) :
    s.value = score n m p (List.range n) (rel (mat s)) := by
  induction n generalizing s with
  | zero =>
    have H := vals 0 (by decide)
    simp only [valueCheck,List.all_eq_true,beq_iff_eq,if_true] at H
    rw [score_zero]; exact H s mem
  | succ n ih =>
    have H := vals (n+1) (by omega)
    have G := down (n+1) (by omega)
    simp only [valueCheck,List.all_eq_true,beq_iff_eq,if_neg (Nat.succ_ne_zero n)] at H
    simp only [downCheck,List.all_eq_true,away_eq] at G
    rw [H s mem,score_step m p _ _ (by omega) nl List.length_range List.nodup_range,calcTop_ok]
    congr 1
    apply tot_congr
    intro i hi
    obtain ⟨t,mt,iso,hv⟩ := sound_move (G s mem i hi)
    have R := across n m p iso (dup_drop List.nodup_range i) List.nodup_range
       (by have := size_drop List.nodup_range hi; simp only [List.length_range] at this; omega)
       List.length_range (by omega)
    exact hv.trans ((ih (by omega) t mt).trans R.symm)

theorem certified_ok {m : Int} {p : Cert} {B : Book}
    (h : certified m p B = true) : SevenCheck m p := by
  simp only [certified,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨zero,up⟩,down⟩,vals⟩,neg⟩ := h
  intro A L r d size skew orient
  obtain ⟨s,ms,f,h⟩ := covered B zero up 7 size (by decide) ⟨d,skew,orient⟩
  apply score_max
  rw [across 7 m p h d List.nodup_range size List.length_range (by decide),
      ←recorded down vals 7 (by decide) s ms]
  exact neg s ms

def checked (m : Int) (p : Cert) (B : Book) := signs m p && certified m p B

theorem flag_ok {m : Int} {p : Cert} {B : Book}
    (h : checked m p B = true) : Flag.test m := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨p,signs_ok p a,certified_ok b⟩

theorem reduce {V : Type} [G : Game V] (rows : Direct.finiteTests)
    (c₄ c₂₆ : Cert) (b₄ b₂₆ : Book)
    (cap : checked 4 c₄ b₄ = true) (special : checked 26 c₂₆ b₂₆ = true) : ¬S4 V :=
  reduction52 rows (flag_ok cap) (flag_ok special)

end
end Audit
end EP
#print axioms EP.Audit.reduce
#check EP.Audit.reduce
