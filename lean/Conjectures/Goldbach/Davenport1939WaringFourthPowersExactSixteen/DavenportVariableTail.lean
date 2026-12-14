import Mathlib.Analysis.Normed.Group.Tannery
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorWaring.WaringAsymptotic

open Finset MeasureTheory Filter
open scoped Topology
namespace DavenportVariableTail
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def truncatedIntegral (s k : ℕ) (R t : ℝ) : ℂ :=
  ∫ β in (-R)..R, waringOscillatoryIntegral k β ^ s * e (-β*t)

def integralTail (s k : ℕ) (R : ℝ) : ℝ :=
  ∫ β in (Set.Ioc (-R) R)ᶜ, ‖waringOscillatoryIntegral k β ^ s‖

def totalWeight (s k : ℕ) : ℝ := ∫ β : ℝ, ‖waringOscillatoryIntegral k β ^ s‖

theorem totalWeight_nonneg (s k : ℕ) : 0 ≤ totalWeight s k :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem integralTail_le_totalWeight {s k : ℕ} (hk : 0 < k) (hks : k < s) (R : ℝ) :
    integralTail s k R ≤ totalWeight s k :=
  integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => norm_nonneg _)
    (integrable_waringOscillatoryIntegral_pow hk hks).norm

theorem norm_truncated_sub_full {s k : ℕ} (hk : 0 < k) (hks : k < s) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖truncatedIntegral s k R t - waringSingularIntegral s k t‖ ≤ integralTail s k R := by
  rw [norm_sub_rev]
  exact norm_waringSingularIntegral_sub_truncation_le hk hks hR t

private theorem sum_indicator_eq_tsum {s : Finset ℕ} (f : ℕ → ℂ) :
    (∑ q ∈ s, f q) = ∑' q : ℕ, if q ∈ s then f q else 0 := by
  rw [tsum_eq_sum (s := s) (fun q hq => ite_eq_right hq)]
  exact sum_congr rfl (fun q hq => by simp [hq])

theorem variable_window_tendsto {k s : ℕ} (hk : 0 < k) (hks : 2*k<s)
    {ι : Type*} {l : Filter ι} (Q : ι → ℕ) (A t : ι → ℝ) (n : ι → ℕ)
    (hQ : Tendsto Q l atTop) (hA : Tendsto A l atTop) :
    Tendsto (fun i =>
       (∑ q ∈ Icc 1 (Q i),
          waringSingularTerm k s (n i) q * truncatedIntegral s k (A i/q) (t i))
       - waringSingularSeries k s (n i) * waringSingularIntegral s k (t i)) l (𝓝 0) := by
  have hsk : k < s := by omega
  obtain ⟨b,hb,hbound⟩ := waringSeries_majorant (by omega : 1 ≤ k) hks
  have hb₀ (q : ℕ) : 0 ≤ b q := (norm_nonneg _).trans (hbound q 0)
  let F (i : ι) (q : ℕ) : ℂ := if q ∈ Icc 1 (Q i) then
    waringSingularTerm k s (n i) q *
      (truncatedIntegral s k (A i/q) (t i) - waringSingularIntegral s k (t i))
    else 0
  have hdom : ∀ᶠ i in l, ∀ q, ‖F i q‖ ≤ b q*totalWeight s k := by
    filter_upwards [hA.eventually_ge_atTop 0] with i hi q
    unfold F
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul (hbound q (n i))
        ((norm_truncated_sub_full hk hsk (div_nonneg hi (Nat.cast_nonneg _)) _).trans
          (integralTail_le_totalWeight hk hsk _))
        (norm_nonneg _) (hb₀ _)
    · simpa only [norm_zero] using mul_nonneg (hb₀ _) (totalWeight_nonneg _ _)
  have hpoint (q : ℕ) : Tendsto (fun i => F i q) l (𝓝 0) := by
    by_cases hq : q=0
    · subst q
      have hh (i : ι) : F i 0 = 0 := by simp [F]
      simpa only [hh] using (tendsto_const_nhds (x := (0:ℂ)) (f := l))
    have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hAt : Tendsto (fun i => A i / (q:ℝ)) l atTop := by
      rw [show (fun i => A i / (q:ℝ)) = fun i => (q:ℝ)⁻¹ * A i by ext i; ring]
      exact (tendsto_const_mul_atTop_of_pos (inv_pos.mpr hq₀)).mpr hA
    have H := ((tendsto_waringSingularIntegral_tail hk hsk).comp hAt).const_mul (b q)
    rw [mul_zero] at H
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ H
    filter_upwards [hAt.eventually_ge_atTop 0, hQ.eventually_ge_atTop q] with i hi hqi
    have hmem : q ∈ Icc 1 (Q i) := mem_Icc.mpr ⟨by omega,hqi⟩
    simp only [F,hmem,ite_true,norm_mul]
    exact mul_le_mul (hbound q (n i)) (norm_truncated_sub_full hk hsk hi _)
      (norm_nonneg _) (hb₀ _)
  have hF : Tendsto (fun i => ∑' q, F i q) l (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (hb.mul_right (totalWeight s k)) hpoint hdom)
  let S (i : ι) := ∑ q ∈ Icc 1 (Q i), waringSingularTerm k s (n i) q
  have hQS : Tendsto (fun i => Q i+1) l atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) hQ
  have hS : Tendsto (fun i => ‖S i - waringSingularSeries k s (n i)‖) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hQS.eventually (Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_waringSingularSeries (by omega : 1 ≤ k) hks) ε hε)] with i hi
    have H : range (Q i+1) = insert 0 (Icc 1 (Q i)) := by
      ext q
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    simpa [S, H, show waringSingularTerm k s (n i) 0 = 0 by simp [waringSingularTerm,coprimeResidues],
      dist_eq_norm,norm_sub_rev,Real.norm_of_nonneg] using hi (n i)
  have hT : Tendsto (fun i => (S i - waringSingularSeries k s (n i)) *
      waringSingularIntegral s k (t i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_)
      (by simpa only [zero_mul] using hS.mul_const (totalWeight s k))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_waringSingularIntegral_le s k _) (norm_nonneg _)
  have ev (i : ι) :
      (∑' q, F i q) =
        ∑ q ∈ Icc 1 (Q i), waringSingularTerm k s (n i) q * truncatedIntegral s k (A i/q) (t i) -
          S i * waringSingularIntegral s k (t i) := by
    rw [show (∑' q, F i q) = ∑ q ∈ Icc 1 (Q i),
      waringSingularTerm k s (n i) q *
        (truncatedIntegral s k (A i/q) (t i) - waringSingularIntegral s k (t i)) from
          (sum_indicator_eq_tsum _).symm]
    simp only [mul_sub,sum_sub_distrib,S,sum_mul]
  simpa only [zero_add,ev,sub_mul,sub_add_sub_cancel] using hF.add hT

end
end DavenportVariableTail
