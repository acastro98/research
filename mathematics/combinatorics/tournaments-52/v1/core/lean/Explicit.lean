import Bound53
set_option autoImplicit false
set_option grind.warning false
open Classical
namespace EP.MatrixAudit
open EP.Audit.Mask EP.Direct

variable {n : Nat}
abbrev Matrix (n : Nat) := Fin n → Fin n → Bool

def tournament (M : Matrix n) :=
  (∀ i, M i i = false) ∧ (∀ i j, i ≠ j → M i j ≠ M j i)

def apart (a b c d : Fin n) :=
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

def outside (a b c d w : Fin n) := w≠a ∧ w≠b ∧ w≠c ∧ w≠d
def beatsAll (M : Matrix n) (a b c d w : Fin n) :=
  M w a = true ∧ M w b = true ∧ M w c = true ∧ M w d = true

def everyFour (M : Matrix n) :=
  ∀ a b c d : Fin n, apart a b c d →
    ∃ w, outside a b c d w ∧ beatsAll M a b c d w

theorem match_list {M : Matrix n} (s : tournament M) :
    MatchList (Fin n) (List.finRange n) (fun i j => M i j = true) where
  complete i := by
    have H : i.val < (List.finRange n).length := by rw [List.length_finRange];exact i.isLt
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val,H,by rw [List.getElem_finRange];rfl⟩
  unique := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [List.getElem_finRange,List.getElem_finRange]
    exact fun e => Nat.ne_of_lt lt (congrArg Fin.val e)
  anti i j f r := by
    by_cases q : i=j
    · subst j
      rw [s.1] at f
      contradiction
    exact s.2 i j q (f.trans r.symm)
  total i j h := by
    have := s.2 i j h
    cases a : M i j <;> cases b : M j i <;> simp_all

theorem to_covers {M : Matrix n} (s : tournament M) (h : everyFour M) :
    covers4 (List.finRange n) (fun i j => M i j = true) := by
  intro P card
  let L := (List.finRange n).filter (fun i => decide (P i))
  have a : L.Nodup := (match_list s).unique.filter _
  have f : ∀ i, i ∈ L ↔ P i := by
    intro i
    rw [List.mem_filter,decide_eq_true_eq,and_iff_right ((match_list s).complete _)]
  have l : L.length = 4 := by
    have t := select (List.finRange n) P (fun _ => 1)
    simp only [Int.mul_one,count_one] at t
    change (L.length : Int) = cnt (List.finRange n) P at t
    omega
  have E : ∃ a b c d, L = [a,b,c,d] := by
    generalize L = T at l ⊢
    obtain ⟨i,t,rfl⟩ := List.exists_cons_of_ne_nil (l:=T) (List.length_pos_iff.mp (by omega))
    rw [List.length_cons] at l
    obtain ⟨j,t',rfl⟩ := List.exists_cons_of_ne_nil (l:=t) (List.length_pos_iff.mp (by omega))
    rw [List.length_cons] at l
    obtain ⟨k,t'',rfl⟩ := List.exists_cons_of_ne_nil (l:=t') (List.length_pos_iff.mp (by omega))
    rw [List.length_cons] at l
    obtain ⟨u,t''',rfl⟩ := List.exists_cons_of_ne_nil (l:=t'') (List.length_pos_iff.mp (by omega))
    rw [List.length_cons] at l
    rw [List.length_eq_zero_iff.mp (show t'''.length=0 by omega)]
    exact ⟨i,j,k,u,rfl⟩
  obtain ⟨i,j,k,u,e⟩ := E
  rw [e] at a
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at a
  have distinct : apart i j k u := by unfold apart;grind
  obtain ⟨w,z,win⟩ := h i j k u distinct
  have eq (m : Fin n) : P m ↔ m=i ∨ m=j ∨ m=k ∨ m=u := by
    rw [←f m,e]
    simp
  refine ⟨w,?_,?_⟩
  · rw [eq]
    unfold outside at z
    grind
  · intro l b
    rcases (eq l).mp b with rfl|rfl|rfl|rfl
    · exact win.1
    · exact win.2.1
    · exact win.2.2.1
    · exact win.2.2.2
end EP.MatrixAudit
#print axioms EP.MatrixAudit.to_covers
