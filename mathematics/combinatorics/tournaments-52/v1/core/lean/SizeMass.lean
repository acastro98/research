import Given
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

theorem gather (F : Int → Int) :
    tot words (fun m => D.M m * F (weight m)) =
    D.c*F 3 + D.a*F 4 + D.b*F 5 + sizeCount D.M 6*F 6 := by
  rw [←D.ok.three,←D.ok.four,←D.ok.five]
  simp only [sizeCount,sum,←tot_rmul,←tot_add]
  apply tot_congr
  intro m hm
  by_cases z : 0 < D.M m
  · rcases D.length hm z with h|h|h|h <;> simp [h,I]
  have e : D.M m = 0 := by have := D.lo hm; omega
  simp [e]

theorem six : sizeCount D.M 6 = D.f := by
  have E := D.gather (fun _ => 1)
  simp only [Int.mul_one,D.ok.count] at E
  unfold f
  omega

theorem raw_sum (F : Int → Int) :
    tot words (fun m => D.M m * F (weight m)) =
    D.c*F 3 + D.a*F 4 + D.b*F 5 + D.f*F 6 := by
  rw [D.gather,D.six]

theorem mu_sum (F : Int → Int) :
    tot words (fun m => D.mu m * F (weight m)) =
    (D.c-D.drop)*F 3 + D.a*F 4 + D.b*F 5 + D.f*F 6 := by
  simp only [mu,Int.mul_assoc]
  rw [D.raw_sum (fun k => I (D.d ≤ k)*F k)]
  unfold drop
  rcases D.mode with a|⟨a,b,_⟩
  · simp [I,a]
  · simp [I,a,b]

theorem mu_total : tot words D.mu = D.n := by
  have E := D.mu_sum (fun _ => 1)
  simp only [Int.mul_one] at E
  change tot words D.mu = D.c - D.drop + D.a + D.b + D.f at E
  unfold f at E
  unfold n
  omega

theorem split_mu (h : m ∈ words) :
    D.M m = D.mu m + D.drop*(D.M m*I (weight m=3)) := by
  unfold mu drop
  by_cases z : 0 < D.M m
  · rcases D.mode with a|⟨a,_⟩ <;> rcases D.length h z with v|v|v|v <;> simp [I,a,v]
  have e : D.M m = 0 := by have := D.lo h; omega
  simp [e]

theorem trim (z : Nat) :
    D.raw z = D.kept z + D.drop * band z top 3 D.M := by
  unfold raw kept incidence band
  rw [←tot_mul,←tot_add]
  apply tot_congr
  intro m h
  have v := D.split_mu h
  have e : inBand z top 3 m ↔ sub z m ∧ weight m=3 := by
    simp [inBand,full]
  dsimp only [id_eq]
  rw [propext e]
  by_cases g : sub z m
  · rw [Ipos g,Int.mul_one,Int.mul_one,and_iff_right g,Int.mul_comm (I _)]
    exact v
  · simp [I,g]

theorem restore (w : u ∈ words) (a : weight u = 3) :
    D.raw u = D.kept u + D.drop * D.M u := by
  rw [D.trim]
  have e : band u top 3 D.M = D.M u := by
    unfold band
    have q : ∀ s ∈ words, inBand u top 3 s ↔ u=s := by
      intro s hs
      constructor
      · intro t
        exact t.1.equal w hs (a.trans t.2.2.symm)
      · rintro rfl
        exact ⟨ident _,full _,a⟩
    rw [tot_congr words (g:=fun s => I (u=s)*D.M s)
        (fun s hs => by rw [propext (q s hs)]),single_tag words List.nodup_range D.M u,
        Ipos w,Int.one_mul]
  rw [e]

theorem count_le (w : u ∈ words) : D.M u ≤ sizeCount D.M (weight u) := by
  let g (m : Nat) := D.M m*I (weight m = weight u)
  have f : ∀ m ∈ words, 0 ≤ g m := by
    intro m h
    exact Int.mul_nonneg (D.lo h) (Inonneg _)
  have b := one_le_sum words f w
  have E : g u = D.M u := by unfold g; rw [Ipos rfl,Int.mul_one]
  rw [E] at b
  exact b

theorem split_cap {a : Int} (B A : Nat) (g : a=3) :
    0 ≤ D.drop * band B A a D.M ∧ D.drop * band B A a D.M ≤ D.drop := by
  subst a
  have h : 0 ≤ band B A 3 D.M := by
    unfold band
    exact tot_nonneg words (fun s hs => Int.mul_nonneg (Inonneg _) (D.lo hs))
  have p : band B A 3 D.M ≤ sizeCount D.M 3 := by
    unfold band sizeCount sum
    apply tot_mono words
    intro s hs
    rw [Int.mul_comm (I _)]
    exact Int.mul_le_mul_of_nonneg_left (Imono (fun w => w.2.2)) (D.lo hs)
  rw [D.ok.three] at p
  unfold drop
  rcases D.mode with a|⟨a,b,_⟩ <;> rw [a] <;> omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.restore
