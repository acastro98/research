import Tiles

/-! The empirical probability law of a nonempty ruler as a monotone map. -/
namespace ER01.Asym
open Set MeasureTheory
noncomputable section

def ranked (A : Finset ℕ) (n i : ℕ) : ℝ :=
  if h : i < A.card then ((A.orderEmbOfFin rfl ⟨i,h⟩:ℕ):ℝ)/n else 0

def quantile (A : Finset ℕ) (n : ℕ) (u : ℝ) : ℝ := ranked A n (slot A.card u)

lemma ranked_fin (A : Finset ℕ) (n : ℕ) (i : Fin A.card) :
    ranked A n i = ((A.orderIsoOfFin rfl i).val:ℝ)/n := by
  rw [ranked,dif_pos i.isLt,Finset.coe_orderIsoOfFin_apply]

lemma mono_quantile {A : Finset ℕ} (h : 0 < A.card) (n : ℕ) : Monotone (quantile A n) := by
  intro u v huv
  rw [quantile,quantile,ranked,ranked,dif_pos (slot_lt h _),dif_pos (slot_lt h _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast (A.orderEmbOfFin rfl).monotone
    (show (⟨slot A.card u,slot_lt h u⟩:Fin A.card) ≤
      ⟨slot A.card v,slot_lt h v⟩ from slot_mono _ huv)

lemma quantile_support {n : ℕ} {A : Finset ℕ} (sub : A ⊆ Finset.range (n+1)) (u : ℝ) :
    quantile A n u ∈ Icc (0:ℝ) 1 := by
  unfold quantile ranked
  split
  next h =>
    let j : Fin A.card := ⟨_,h⟩
    have le : A.orderEmbOfFin rfl j ≤ n :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (sub (A.orderEmbOfFin_mem rfl j)))
    refine ⟨by positivity,?_⟩
    by_cases v : n = 0
    · simp [v]
    apply (div_le_iff (by positivity : 0 < (n:ℝ))).mpr
    rw [one_mul]
    exact_mod_cast le
  next => simp

theorem quantile_int {A : Finset ℕ} (h : 0 < A.card) (n : ℕ) (f : ℝ → ℝ) :
    (∫ u, f (quantile A n u) ∂U) = (∑ i ∈ A, f ((i:ℝ)/n)) / A.card := by
  rw [show (∫ u, f (quantile A n u) ∂U) =
      (∑ i ∈ Finset.range A.card, f (ranked A n i)) / A.card from
      tile_average h (fun i => f (ranked A n i))]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (ranked A n i)) A.card,
    ← Finset.sum_coe_sort A (fun j => f ((j:ℝ)/n))]
  exact Fintype.sum_equiv (A.orderIsoOfFin rfl).toEquiv _ _ fun i =>
    congrArg f (ranked_fin A n i)

lemma diff_in {x : ℝ → ℝ} (hx : ∀ a, x a ∈ Icc (0:ℝ) 1) (u v : ℝ) :
    x u - x v ∈ Icc (-1:ℝ) 1 := by
  obtain ⟨a,b⟩ := hx u
  obtain ⟨c,d⟩ := hx v
  constructor <;> linarith

theorem quantile_pairs {A : Finset ℕ} {n : ℕ} (h : 0 < A.card)
    (sub : A ⊆ Finset.range (n+1)) {f : ℝ → ℝ} (hf : Continuous f) :
    differences U (quantile A n) f =
      (∑ p ∈ A ×ˢ A, f ((p.1:ℝ)/n - (p.2:ℝ)/n)) / (A.card:ℝ)^2 := by
  let x := quantile A n
  have meas : Measurable x := (mono_quantile h n).measurable
  have hint : Integrable (fun z : ℝ × ℝ => f (x z.1 - x z.2)) (U.prod U) := by
    obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
      hf.continuousOn
    apply (integrable_const K).mono'
      (hf.measurable.comp ((meas.comp measurable_fst).sub
        (meas.comp measurable_snd))).aestronglyMeasurable
    exact Filter.eventually_of_forall fun z => hK _ (diff_in (quantile_support sub) z.1 z.2)
  rw [differences,integral_prod _ hint,Finset.sum_product]
  have inner (u : ℝ) :
      (∫ v, f (x u - x v) ∂U) = (∑ j ∈ A, f (x u - (j:ℝ)/n)) / A.card :=
    quantile_int h n (fun v => f (x u - v))
  simp_rw [inner]
  rw [quantile_int h n (fun u => (∑ j ∈ A, f (u - (j:ℝ)/n)) / A.card)]
  rw [← Finset.sum_div,div_div,sq]

end
end ER01.Asym
#print axioms ER01.Asym.mono_quantile
#print axioms ER01.Asym.quantile_int
#print axioms ER01.Asym.quantile_pairs
