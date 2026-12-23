import Relabel
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

def dropV (L : List α) (v : α) := trim L (fun x => x ≠ v)

theorem mem_drop (L : List α) (a v : α) :
    a ∈ dropV L v ↔ a ∈ L ∧ a ≠ v := by
  simp [dropV,trim]

theorem sub_drop {L : List α} {v i : α} (h : i ∈ dropV L v) : i ∈ L :=
  ((mem_drop L i v).mp h).1

theorem dup_drop {L : List α} (d : L.Nodup) (v : α) : (dropV L v).Nodup := d.filter _

theorem const (L : List α) (v : Int) : tot L (fun _ => v) = (L.length : Int)*v := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [tot_cons, List.length_cons,Int.natCast_succ, ih, Int.add_mul,Int.one_mul]
    omega

theorem size_drop {L : List α} (d : L.Nodup) {v : α} (h : v ∈ L) :
    ((dropV L v).length : Int) = (L.length : Int)-1 := by
  have E := const (dropV L v) 1
  unfold dropV trim at E
  rw [Direct.tot_filter] at E
  simp only [Ne,Inot,Int.mul_one,tot_sub,const,atom_one d h] at E
  exact E.symm

theorem both_drop (L : List α) (i j : α) : dropV (dropV L i) j = dropV (dropV L j) i := by
  unfold dropV trim
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro x _
  simp [Bool.and_comm]

theorem double_drop (L : List α) (D : α → α → Int) :
    tot L (fun a => tot (dropV L a) (D a)) =
    tot L (fun b => tot (dropV L b) (fun a => D a b)) := by
  simp only [dropV,trim,Direct.tot_filter]
  rw [tot_swap]
  apply tot_congr
  intro x _
  apply tot_congr
  intro y _
  rw [ne_comm]

theorem choose_delete (L : List α) (d : L.Nodup) (k : Nat) (F : (α → Prop) → Int) :
    tot L (fun x => chooseOn (dropV L x) F k) =
    ((L.length : Int)-k)*chooseOn L F k := by
  induction k generalizing L F with
  | zero => simp [chooseOn,const]
  | succ k ih =>
    let f := fun y S => F (plus S y)
    change tot L (fun x => tot (dropV L x) (fun y =>
      chooseOn (dropV (dropV L x) y) (f y) k)) =
      _ * tot L (fun y => chooseOn (dropV L y) (f y) k)
    rw [double_drop,← tot_mul]
    apply tot_congr
    intro y hy
    dsimp only
    rw [tot_congr (dropV L y) (g := fun x => chooseOn (dropV (dropV L y) x) (f y) k)
        (fun x _ => by rw [both_drop L x y]), ih _ (dup_drop d y),size_drop d hy]
    congr 1
    omega

theorem only_on (L : List α) (k : Nat) (F G : (α → Prop) → Int)
    (ok : ∀ S : α → Prop, (∀ a, S a → a ∈ L) → F S = G S) :
    chooseOn L F k = chooseOn L G k := by
  induction k generalizing L F G with
  | zero => exact ok empty (fun _ q => False.elim q)
  | succ k ih =>
    rw [chooseOn,chooseOn]
    apply tot_congr
    intro x h
    apply ih
    intro S H
    apply ok
    intro a A
    rcases A with A|A
    · exact sub_drop (H a A)
    · subst a; exact h

theorem trim_drop {L : List α} {x : α} {U : α → Prop} (d : ∀ a, U a → a ∈ dropV L x) :
    trim (dropV L x) U = trim L U := by
  unfold dropV trim
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  by_cases a : U i
  · have ne := ((mem_drop L i x).mp (d i a)).2
    simp [a,ne]
  · simp [a]
def localSum (L : List α) (F : List α → Int) (k : Nat) :=
  chooseOn L (fun S => F (trim L S)) k

theorem local_delete (L : List α) (d : L.Nodup) (k : Nat) (F : List α → Int) :
    tot L (fun x => localSum (dropV L x) F k) =
    ((L.length : Int)-k)*localSum L F k := by
  unfold localSum
  rw [← choose_delete L d]
  apply tot_congr
  intro x _
  apply only_on
  intro U a
  rw [trim_drop a]

def fac : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Int) * fac n

theorem diag_ch (L : List α) (d : L.Nodup) (F : (α → Prop) → Int) (k : Nat)
    (n : L.length = k) : chooseOn L F k = fac k * F (fun a => a ∈ L) := by
  induction k generalizing L F with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero n
    subst L
    rw [chooseOn,fac,Int.one_mul]
    congr 1; funext a; simp [empty]
  | succ k ih =>
    rw [chooseOn,fac,Int.mul_assoc]
    have K := const L (fac k * F (fun a => a ∈ L))
    rw [n,Int.natCast_succ] at K
    rw [← K]
    apply tot_congr
    intro v hv
    have H := size_drop d hv
    have X : plus (fun a => a ∈ dropV L v) v = (fun a => a ∈ L) := by
      funext a
      simp only [plus,mem_drop]
      apply propext
      grind
    change chooseOn (dropV L v) (fun S => F (plus S v)) k = _
    rw [ih _ (dup_drop d v) _ (by omega),X]

theorem local_diag (L : List α) (d : L.Nodup) (F : List α → Int) :
    localSum L F L.length = fac L.length * F L := by
  rw [localSum,diag_ch L d _ _ rfl]
  have h : trim L (fun a => a ∈ L) = L := by
    unfold trim
    apply List.filter_eq_self.mpr
    intro x t
    simp only [decide_eq_true_eq]; exact t
  rw [h]

end
end Audit
end EP
#print axioms EP.Audit.choose_delete
#print axioms EP.Audit.local_delete
#print axioms EP.Audit.local_diag
