import SizeMass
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

def c2 (n : Int) := n*(n-1)/2
def c3 (n : Int) := n*(n-1)*(n-2)/6
theorem r2 (m : Nat) : number 0 m 2 = c2 (weight m) := by
  unfold c2
  have := rank_two m
  omega
theorem r3 (m : Nat) : number 0 m 3 = c3 (weight m) := by
  unfold c3
  have := rank_three m
  omega
theorem links {z : Nat} (h : z ∈ words) (e : weight z=1) (m : Nat) :
    number z m 3 = I (sub z m) * c2 (weight m-1) := by
  have f := lift_three h e m
  have E : weight m-1-1=weight m-2 := by omega
  unfold c2
  rw [E]
  rcases I01 (sub z m) with a|a <;> rw [a] at f ⊢ <;> simp only [Int.one_mul,Int.zero_mul] at f ⊢ <;> omega
theorem top2 : number 0 top 2 = 55 := by rw [r2,eleven];rfl
theorem top3 : number 0 top 3 = 165 := by rw [r3,eleven];rfl

namespace Instance
variable (D : Instance) {m z i j k p u : Nat}

def J := 6*D.f+5*D.b+4*D.a+3*(D.c-D.drop)-220
def X := 15*D.f+10*D.b+6*D.a+3*(D.c-D.drop)-550
def S := 20*D.f+10*D.b+4*D.a+D.c-715

theorem internal (B : Nat) (k : Int) :
    band B top k D.core = tot cols (fun x => number B (wins D.s x) k) := by
  unfold core
  rw [band_all B k cols (fun _ => 1) (wins D.s) (fun _ _ => member _)]
  simp only [Int.one_mul]

theorem internal23 :
    band 0 top 2 D.core = 110 ∧ band 0 top 3 D.core = 110 := by
  have p : tot cols (fun _ => 10) = 110 := by
    have := tot_mul cols 10 (fun _ => 1)
    simp only [Int.mul_one,count_one] at this
    exact this
  rw [D.internal,D.internal,←p]
  constructor
  · apply tot_congr
    intro x hx
    rw [r2,D.reg.out x hx]
    rfl
  · apply tot_congr
    intro x hx
    rw [r3,D.reg.out x hx]
    rfl

theorem totals1 : band 0 top 1 D.e = D.J := by
  unfold e
  rw [band_sub,band_const,rank_one,eleven]
  unfold kept
  rw [band_all 0 1 words D.mu id (fun _ h => h)]
  simp only [id_eq,rank_one]
  rw [D.mu_sum (fun n => n)]
  unfold J
  omega

theorem totals2 : band 0 top 2 D.x = D.X := by
  unfold x
  rw [band_sub,band_const,band_add,D.internal23.1,top2]
  unfold kept
  rw [band_all 0 2 words D.mu id (fun _ h => h)]
  simp only [id_eq,r2]
  rw [D.mu_sum c2]
  rw [show c2 3 = 3 by decide,show c2 4 = 6 by decide,show c2 5 = 10 by decide,show c2 6 = 15 by decide]
  unfold X
  omega

theorem totals3 : band 0 top 3 D.t = D.S := by
  unfold t
  rw [band_sub,band_const,band_add,D.internal23.2,top3]
  unfold raw
  rw [band_all 0 3 words D.M id (fun _ h => h)]
  simp only [id_eq,r3]
  rw [D.raw_sum c3]
  rw [show c3 3 = 1 by decide,show c3 4 = 4 by decide,show c3 5 = 10 by decide,show c3 6 = 20 by decide]
  unfold S
  omega

theorem e_max (w : i ∈ words) (a : weight i=1) :
    D.e i ≤ D.J - weight D.K + 1 := by
  have p : ∀ z ∈ words, I (inBand 0 D.K 1 z) ≤ I (inBand 0 top 1 z) * D.e z := by
    intro z _
    by_cases b : weight z=1
    · have h := D.one_support b
      rw [Ipos (show inBand 0 top 1 z from ⟨empty _,full _,b⟩),Int.one_mul]
      by_cases q : inBand 0 D.K 1 z
      · have := h.2.mp q.2.1
        rw [Ipos q]
        omega
      rw [Ineg q]
      exact h.1
    · simp [inBand,b,I]
  have h := single_loss words p w
  rw [Ipos (show inBand 0 top 1 i from ⟨empty _,full _,a⟩),Int.one_mul] at h
  change D.e i - I _ ≤ band 0 top 1 D.e - number 0 D.K 1 at h
  rw [D.totals1,rank_one] at h
  have := Imax (inBand 0 D.K 1 i)
  omega

theorem J_at_most : D.J ≤ 14 := by
  have a : ∀ k, 0 ≤ sizeCount D.M k := by
    intro k
    unfold sizeCount sum
    apply tot_nonneg words
    intro m h
    exact Int.mul_nonneg (D.lo h) (Inonneg _)
  have p := a 3
  have q := a 4
  have r := a 5
  rw [D.ok.three] at p
  rw [D.ok.four] at q
  rw [D.ok.five] at r
  have := D.shape
  have := D.du
  unfold J f
  omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.totals3
