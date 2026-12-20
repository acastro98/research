import Tiles
import Mathlib.Topology.Order.LeftRightLim

/-! A direct Helly selection argument for bounded monotone functions. -/
namespace ER01.Asym
open Set MeasureTheory Filter Topology
noncomputable section

theorem select_mono (Q : ℕ → ℝ → ℝ) (mono : ∀ n, Monotone (Q n))
    (bounds : ∀ n u, Q n u ∈ Icc (0:ℝ) 1) :
    ∃ (x : ℝ → ℝ) (r : ℕ → ℕ), StrictMono r ∧ Monotone x ∧
      (∀ u, x u ∈ Icc (0:ℝ) 1) ∧
      ∀ᵐ u ∂U, Tendsto (fun n => Q (r n) u) atTop (𝓝 (x u)) := by
  let R := fun n (q : ℚ) => Q n q
  have cmp : IsCompact (Set.univ.pi (fun _ : ℚ => Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have incl (n : ℕ) : R n ∈ Set.univ.pi (fun _ : ℚ => Icc (0:ℝ) 1) :=
    fun q _ => bounds n q
  obtain ⟨g,b,r,hr,conv⟩ := cmp.tendsto_subseq incl
  have hg (q : ℚ) : g q ∈ Icc (0:ℝ) 1 := b q (mem_univ _)
  have lim (q : ℚ) : Tendsto (fun n => Q (r n) q) atTop (𝓝 (g q)) :=
    tendsto_pi_nhds.mp conv q
  let S := fun u : ℝ => {y : ℝ | ∃ q : ℚ, (q:ℝ) < u ∧ y = g q}
  have ne (u : ℝ) : (S u).Nonempty := by
    obtain ⟨q,_,h⟩ := exists_rat_btwn (sub_one_lt u)
    exact ⟨g q,q,h,rfl⟩
  have cap (u : ℝ) : ∀ a ∈ S u, a ≤ 1 := by
    rintro a ⟨q,_,rfl⟩
    exact (hg q).2
  have bd (u : ℝ) : BddAbove (S u) := ⟨1,cap u⟩
  let x := fun u => sSup (S u)
  have X : Monotone x := by
    intro u v huv
    apply csSup_le (ne u)
    rintro a ⟨q,hq,rfl⟩
    exact le_csSup (bd v) ⟨q,hq.trans_le huv,rfl⟩
  refine ⟨x,r,hr,X,?_,?_⟩
  · intro u
    obtain ⟨q,_,h⟩ := exists_rat_btwn (sub_one_lt u)
    exact ⟨(hg q).1.trans (le_csSup (bd u) ⟨q,h,rfl⟩),csSup_le (ne u) (cap u)⟩
  have ac : ∀ᵐ u ∂U, ContinuousAt x u :=
    ae_iff.mpr (X.countable_not_continuousAt.measure_zero U)
  filter_upwards [ac] with u hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have H : ∃ q : ℚ, (q:ℝ) < u ∧ a < g q := by
      by_contra! h
      apply ha.not_le
      apply csSup_le (ne u)
      rintro s ⟨q,hq,rfl⟩
      exact h q hq
    obtain ⟨q,hq,h⟩ := H
    filter_upwards [(tendsto_order.mp (lim q)).1 a h] with n hn
    exact hn.trans_le (mono _ hq.le)
  · intro a ha
    have ev : ∀ᶠ v in 𝓝[>] u, x v < a :=
      (hu.continuousWithinAt (s:=Ioi u)).eventually (gt_mem_nhds ha)
    obtain ⟨v,hv,h⟩ := (ev.and self_mem_nhdsWithin).exists
    obtain ⟨q,huq,hqv⟩ := exists_rat_btwn (show u < v from h)
    have less : g q < a := (le_csSup (bd v) ⟨q,hqv,rfl⟩).trans_lt hv
    filter_upwards [(tendsto_order.mp (lim q)).2 a less] with n hn
    exact (mono _ huq.le).trans_lt hn

end
end ER01.Asym
#print axioms ER01.Asym.select_mono
