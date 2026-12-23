import Order11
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

def inBand (B A : Nat) (k : Int) (s : Nat) := sub B s ∧ sub s A ∧ weight s = k
def liftAt (B A : Nat) (k : Int) (s i : Nat) := inBand B A k s ∧ has A i ∧ ¬has s i
def dropAt (B A : Nat) (k : Int) (s i : Nat) := inBand B A (k+1) s ∧ has s i ∧ ¬has B i
def number (B A : Nat) (k : Int) := cnt words (inBand B A k)

variable {a b s t i A B : Nat} {k : Int}

theorem minus_one (h : sub a b) :
    cnt cols (fun i => has b i ∧ ¬has a i) = weight b - weight a := by
  unfold weight cnt
  rw [←tot_sub]
  apply tot_congr
  intro i hi
  have := h i hi
  unfold I
  grind

theorem swap_edge (hs : s ∈ words) (ht : t ∈ words) (hi : i ∈ cols) :
    (liftAt B A k s i ∧ insert s i = t) ↔
    (dropAt B A k t i ∧ erase t i = s) := by
  constructor
  · rintro ⟨⟨⟨bs,sa,sz⟩,ai,no⟩,rfl⟩
    refine ⟨⟨⟨fun j hj u => (add_iff _ _ hj).mpr (.inl (bs j hj u)),?_,?_⟩,
      (add_iff _ _ hi).mpr (.inr rfl),fun h => no (bs i hi h)⟩,?_⟩
    · intro j hj hw
      rcases (add_iff _ _ hj).mp hw with h|rfl
      · exact sa j hj h
      · exact ai
    · rw [add_size hi no,sz]
    · apply ext (del_mem _ _) hs
      intro j hj
      rw [del_iff _ _ hj,add_iff _ _ hj]
      grind
  · rintro ⟨⟨⟨bt,ta,sz⟩,ti,no⟩,rfl⟩
    refine ⟨⟨⟨?_,?_,?_⟩,ta i hi ti,by simp [del_iff t i hi]⟩,undo ht _ ti⟩
    · intro j hj u
      exact (del_iff _ _ hj).mpr ⟨bt j hj u,fun eq => no (eq ▸ u)⟩
    · exact fun j hj u => ta _ hj ((del_iff _ _ hj).mp u).1
    · rw [remove_size ht hi ti,sz]
      omega

theorem sandwich {P : Nat → Prop} (f : Nat → Nat) (mem : ∀ s, f s ∈ words) :
    cnt words P = tot words (fun s => tot words (fun t => I (P s ∧ f s = t))) := by
  unfold cnt
  apply tot_congr
  intro s _
  simp only [Iand,tot_mul]
  have z : tot words (fun t => I (f s=t)) = 1 := by
    rw [tot_congr words (g:=fun t => I (t=f s)) (fun t _ => congrArg I (propext (eq_comm (a:=f s) (b:=t))))]
    exact atom_one (L:=words) List.nodup_range (mem s)
  rw [z,Int.mul_one]

theorem same_edge (B A : Nat) (k : Int) (hi : i ∈ cols) :
    cnt words (fun s => liftAt B A k s i) = cnt words (fun t => dropAt B A k t i) := by
  rw [sandwich (fun s => insert s i) (fun _ => add_mem _ _),
      sandwich (fun t => erase t i) (fun _ => del_mem _ _),tot_swap]
  apply tot_congr
  intro t ht
  apply tot_congr
  intro s hs
  rw [propext (swap_edge (B:=B) (A:=A) (k:=k) hs ht hi)]

theorem count_lifts (B A : Nat) (k : Int) (s : Nat) :
    cnt cols (liftAt B A k s) = I (inBand B A k s) * (weight A-k) := by
  by_cases h : inBand B A k s
  · rw [Ipos h,Int.one_mul,←h.2.2,←minus_one h.2.1]
    simp only [cnt,liftAt,h,true_and,h.2.2]
  · simp [cnt,liftAt,h,I,tot_zero]

theorem count_drops (B A : Nat) (k : Int) (s : Nat) :
    cnt cols (dropAt B A k s) = I (inBand B A (k+1) s) * (k+1-weight B) := by
  by_cases h : inBand B A (k+1) s
  · rw [Ipos h,Int.one_mul,←h.2.2,←minus_one h.1]
    simp only [cnt,dropAt,h,true_and]
  · simp [cnt,dropAt,h,I,tot_zero]

theorem adjacent (B A : Nat) (k : Int) :
    number B A (k+1) * (k+1-weight B) = number B A k * (weight A-k) := by
  have e := tot_congr cols
    (f:=fun i => cnt words (fun t => dropAt B A k t i))
    (g:=fun i => cnt words (fun s => liftAt B A k s i))
    (fun _ hi => (same_edge B A k hi).symm)
  unfold cnt at e
  rw [tot_swap,tot_swap cols] at e
  have h : tot words (fun t => cnt cols (dropAt B A k t)) =
      tot words (fun s => cnt cols (liftAt B A k s)) := e
  simp only [count_lifts,count_drops,tot_rmul] at h
  exact h

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.adjacent
