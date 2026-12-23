import Links11
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

namespace Mask

variable {A B z : Nat} {k : Int}

def top := pack 11 (fun _ => True)

theorem top_mem : top ∈ words := member _
theorem full (a : Nat) : sub a top := fun _ h _ => (correct _ h).mpr trivial
theorem eleven : weight top = 11 := by
  unfold weight cnt
  rw [tot_congr cols (g := fun _ => 1) (fun i h => Ipos (full (insert 0 i) i h ((add_iff _ _ h).mpr (.inr rfl)))),count_one]
  rfl

theorem base_number (b : B ∈ words) (A : Nat) :
    number B A (weight B) = I (sub B A) := by
  have E : ∀ s ∈ words, inBand B A (weight B) s ↔ s=B ∧ sub B A := by
    intro s hs
    constructor
    · rintro ⟨e,f,z⟩
      exact ⟨(e.equal b hs z.symm).symm,e.chain f⟩
    · rintro ⟨rfl,e⟩
      exact ⟨ident _,e,rfl⟩
  unfold number cnt
  rw [tot_congr words (g:=fun s => I (s=B ∧ sub B A)) (fun s hs => congrArg I (propext (E s hs)))]
  simp only [Iand,tot_rmul,atom_one (L:=words) List.nodup_range b,Int.one_mul]

theorem rank_one (A : Nat) : number 0 A 1 = weight A := by
  have b := base_number zero_mem A
  rw [zero,Ipos (empty A)] at b
  have h := adjacent 0 A 0
  rw [b,zero, Int.zero_add, Int.sub_zero, Int.sub_zero,Int.one_mul,Int.mul_one] at h
  exact h
theorem rank_two (A : Nat) : 2*number 0 A 2 = weight A*(weight A-1) := by
  have h := adjacent 0 A 1
  rw [show (1:Int)+1=2 by decide] at h
  rw [rank_one,zero] at h
  omega
theorem rank_three (A : Nat) : 6*number 0 A 3 = weight A*(weight A-1)*(weight A-2) := by
  have h := adjacent 0 A 2
  rw [show (2:Int)+1=3 by decide] at h
  rw [zero] at h
  rw [←rank_two,Int.mul_assoc]
  omega

theorem extend_two (b : B ∈ words) (e : weight B = 1) (A : Nat) :
    number B A 2 = I (sub B A)*(weight A-1) := by
  have h := adjacent B A 1
  rw [show (1:Int)+1=2 by decide] at h
  have a := base_number b A
  rw [e] at a
  rw [e,a] at h
  omega
theorem extend_three (b : B ∈ words) (e : weight B = 2) (A : Nat) :
    number B A 3 = I (sub B A)*(weight A-2) := by
  have h := adjacent B A 2
  rw [show (2:Int)+1=3 by decide] at h
  have a := base_number b A
  rw [e] at a
  rw [e,a] at h
  omega
theorem lift_three (b : B ∈ words) (e : weight B = 1) (A : Nat) :
    2*number B A 3 = I (sub B A)*((weight A-1)*(weight A-2)) := by
  have h := adjacent B A 2
  rw [show (2:Int)+1=3 by decide] at h
  rw [e,extend_two b e A,Int.mul_assoc] at h
  omega

def band (B A : Nat) (k : Int) (f : Nat → Int) :=
  tot words (fun s => I (inBand B A k s)*f s)

theorem band_change {f g : Nat → Int} (h : ∀ s ∈ words, inBand B A k s → f s = g s) :
    band B A k f = band B A k g := by
  unfold band
  apply tot_congr
  intro s hs
  by_cases b : inBand B A k s
  · rw [h _ hs b]
  · rw [Ineg b,Int.zero_mul,Int.zero_mul]

theorem band_le {f g : Nat → Int} (h : ∀ s ∈ words, inBand B A k s → f s ≤ g s) :
    band B A k f ≤ band B A k g := by
  unfold band
  apply tot_mono words
  intro s hs
  by_cases b : inBand B A k s
  · rw [Ipos b,Int.one_mul,Int.one_mul]
    exact h _ hs b
  · rw [Ineg b,Int.zero_mul,Int.zero_mul]
    exact Int.le_refl _

theorem band_add (B A : Nat) (k : Int) (f g : Nat → Int) :
    band B A k (fun s => f s+g s) = band B A k f+band B A k g := by
  simp only [band,Int.mul_add,tot_add]
theorem band_sub (B A : Nat) (k : Int) (f g : Nat → Int) :
    band B A k (fun s => f s-g s) = band B A k f-band B A k g := by
  simp only [band,Int.mul_sub,tot_sub]
theorem band_scale (B A : Nat) (k n : Int) (f : Nat → Int) :
    band B A k (fun s => n*f s) = n*band B A k f := by
  simp only [band,←tot_mul]
  apply tot_congr
  intro s _
  rw [Int.mul_left_comm]
theorem band_const (B A : Nat) (k n : Int) :
    band B A k (fun _ => n) = number B A k * n := by
  simp only [band,tot_rmul,number,cnt]

def incidence (L : List α) (F : α → Int) (g : α → Nat) (s : Nat) :=
  tot L (fun x => F x * I (sub s (g x)))

theorem band_inc (B A : Nat) (k : Int) (L : List α) (F : α → Int) (g : α → Nat) :
    band B A k (incidence L F g) = tot L (fun x => F x * number B (A &&& g x) k) := by
  unfold band incidence
  simp only [←tot_mul]
  rw [tot_swap]
  apply tot_congr
  intro x _
  unfold number cnt
  rw [←tot_mul]
  apply tot_congr
  intro s _
  have p : inBand B (A &&& g x) k s ↔ inBand B A k s ∧ sub s (g x) := by
    unfold inBand
    rw [meet_sub]
    grind
  rw [propext p,Iand,Int.mul_left_comm]

theorem band_all (B : Nat) (k : Int) (L : List α) (F : α → Int) (g : α → Nat)
    (mem : ∀ x ∈ L, g x ∈ words) :
    band B top k (incidence L F g) = tot L (fun x => F x * number B (g x) k) := by
  rw [band_inc]
  apply tot_congr
  intro x hx
  have h : top &&& g x = g x := by
    apply ext (meet_mem top_mem _) (mem x hx)
    intro i hi
    rw [meet_col]
    exact ⟨And.right,fun a => ⟨full _ i hi a,a⟩⟩
  rw [h]

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.band_all
