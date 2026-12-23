import Extensions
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

namespace Instance
variable (D : Instance) {m z i j k p u : Nat}

def budget (L : Mass) := tot words (fun m => L m * delta (weight m))
def below (L : Mass) := ∀ m ∈ words, 0 ≤ L m ∧ L m ≤ D.mu m

theorem charges (h : m ∈ words) (a : 0 < D.mu m) :
    0 ≤ delta (weight m) ∧ delta (weight m) ≤ debit (weight m) := by
  rcases D.length h (by have := D.mu_le h;omega) with t|t|t|t <;> rw [t] <;> decide

theorem load_total : budget D.mu = 3*(D.c-D.drop)+2*D.a+D.b := by
  unfold budget
  rw [D.mu_sum delta]
  simp [delta]
  omega

theorem load_diff {L : Mass} (h : D.below L) (z : Nat) :
    load L z ≤ load D.mu z ∧ load D.mu z - load L z ≤ budget D.mu - budget L := by
  unfold load cost budget
  refine ⟨?_,?_⟩
  · apply tot_mono words
    intro m hm
    have v := h m hm
    by_cases q : 0 < D.mu m
    · exact Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right v.2 (Inonneg _)) (D.charges hm q).1
    have a : D.mu m=0 := by omega
    have b : L m=0 := by omega
    simp [a,b]
  · rw [←tot_sub,←tot_sub]
    apply tot_mono words
    intro m hm
    have v := h m hm
    by_cases q : 0 < D.mu m
    · have b := Int.mul_le_mul_of_nonneg_right v.2 (D.charges hm q).1
      rcases I01 (sub z m) with a|a <;> rw [a] <;> simp only [Int.mul_one,Int.mul_zero,Int.zero_mul] <;> omega
    have a : D.mu m=0 := by omega
    have b : L m=0 := by omega
    simp [a,b]

theorem on_edge {L : Mass} (h : D.below L) (ip : sub i p) :
    load D.mu p - load L p ≤ fee D.mu i - fee L i := by
  unfold load fee cost
  rw [←tot_sub,←tot_sub]
  apply tot_mono words
  intro m hm
  have v := h m hm
  by_cases q : 0 < D.mu m
  · rw [←Int.sub_mul,←Int.sub_mul,←Int.sub_mul,←Int.sub_mul]
    have w := D.charges hm q
    have b := Int.sub_nonneg.mpr v.2
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left (Imono ip.chain) b) w.1)
      (Int.mul_le_mul_of_nonneg_left w.2 (Int.mul_nonneg b (Inonneg _)))
  have a : D.mu m=0 := by omega
  have b : L m=0 := by omega
  simp [a,b]

theorem triple_lower (B : Nat) : 0 ≤ band B top 3 D.t := by
  unfold band
  apply tot_nonneg words
  intro u hu
  by_cases t : inBand B top 3 u
  · rw [Ipos t,Int.one_mul]
    exact D.three_support hu t.2.2
  simp [Ineg t]

theorem compare (ip : sub i p) : band p top 3 D.t ≤ band i top 3 D.t := by
  unfold band
  apply tot_mono words
  intro u hu
  by_cases a : weight u=3
  · exact Int.mul_le_mul_of_nonneg_right (Imono (fun q => ⟨ip.chain q.1,q.2⟩)) (D.three_support hu a)
  simp [inBand,a,I]

theorem point_interval {L : Mass} (lo : D.below L) (w : i ∈ words) (h : weight i=1) :
    -load L i-(budget D.mu-budget L) ≤ band i top 2 D.x - 5*D.e i ∧
    band i top 2 D.x - 5*D.e i ≤ -load L i := by
  have := D.load_diff lo i
  rw [D.point w h]
  omega

theorem pair_interval {L : Mass} (lo : D.below L) (w : p ∈ words) (h : weight p=2) :
    3-D.core p-load L p-(budget D.mu-budget L) ≤ band p top 3 D.t - 4*D.x p ∧
    band p top 3 D.t - 4*D.x p ≤ 3-D.core p-load L p+D.drop := by
  have := D.load_diff lo p
  have := D.split_cap p top rfl
  rw [D.onPair w h]
  omega

theorem pair_low {L : Mass} (lo : D.below L) (w : p ∈ words) (h : weight p=2) :
    (max 0 (D.core p-3+load L p-D.drop) + 3)/4 ≤ D.x p := by
  have := (D.pair_interval lo w h).2
  have := D.triple_lower p
  have := D.two_support w h
  omega

theorem pair_high {L : Mass} (lo : D.below L) (w : p ∈ words) (h : weight p=2)
    (v : i ∈ words) (a : weight i=1) (ip : sub i p) :
    4*D.x p + fee L i ≤ 2+D.core p+10*D.e i+load L p+D.drop := by
  have := D.on_edge lo ip
  have := D.split_cap p top rfl
  have := D.split_cap i top rfl
  have c := D.compare ip
  rw [D.onPoint v a,D.onPair w h] at c
  omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.pair_high
