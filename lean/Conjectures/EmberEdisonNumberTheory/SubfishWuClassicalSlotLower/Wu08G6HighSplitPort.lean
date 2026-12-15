import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/Wu08G6HighSplit.lean

The archived WuPart096 cut of this same upstream file already supplies
`Wu08G6High.highDomain`, `published_measurable`, `high_measurable`,
`published_denominator`, `high_iff` and `high_x_bounds`.  They are reused
exactly as archived and are deliberately not redeclared here.
-/

/-! Exact same-profile decomposition of the full published reduced G6 domain.
The counting source is NOT enlarged. The high part is a debit, not a producer. -/
namespace Wu08G6High
open Set MeasureTheory QuarterTrim DirectFiniteF6 Wu08G6TableGeometryRecovery
open scoped Classical
noncomputable section

def masked (S : Set (ℝ × ℝ)) (w : Fin 21 → ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ S then kernel (profile w) v.1 v.2 else 0

def published (w : Fin 21 → ℝ) : ℝ := 4 * ∫ v, masked publishedReducedDomain w v

def highLoss (w : Fin 21 → ℝ) : ℝ := 4 * ∫ v, masked highDomain w v

/-- Uniform bound of the published kernel on the published reduced domain.
The denominator floor `2*alpha^2*beta` is the one supplied by the archived
`published_denominator`; the numerator is the finite height cap of the very
same profile that the upstream loss file uses. -/
def kernelCap (w : Fin 21 → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => |w j|)) / (2*alpha^2*beta)

/-- Bundle-local replacement of the upstream `published_kernel_abs`: the archived
cut supplies `published_denominator` but not this absolute kernel bound. -/
theorem published_kernel_abs (w : Fin 21 → ℝ) {v : ℝ × ℝ} (hv : v ∈ publishedReducedDomain) :
    |kernel (profile w) v.1 v.2| ≤ kernelCap w := by
  have hd := published_denominator (x := v.1) (y := v.2) hv
  have hden : 0 < 2*alpha^2*beta := by norm_num [alpha, beta]
  have hcap : 0 ≤ max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => |w j|)) := le_max_left _ _
  have hbound : ∀ j : Fin 21,
      |w j| ≤ max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => |w j|)) :=
    fun j => (Finset.le_sup' (f := fun j => |w j|) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hprof : |profile w (u v.1 v.2)| ≤
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => |w j|)) :=
    eval_map_bounds _ hcap hbound (u v.1 v.2)
  change |profile w (u v.1 v.2)/(v.1*v.2*(1/2-v.1-v.2))| ≤ kernelCap w
  rw [abs_div, abs_of_pos hd.1]
  unfold kernelCap
  exact div_le_div₀ hcap hprof hden hd.2

/-- `published_denominator` is archived; `published_kernel_abs` is supplied above. -/
theorem masked_integrable (w : Fin 21 → ℝ) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hsub : S ⊆ publishedReducedDomain) :
    Integrable (masked S w) := by
  have hr : S ⊆ Icc alpha beta ×ˢ Icc beta (1/2) := by
    intro v hv
    obtain ⟨ha,hb,hc,hd⟩ := hsub hv
    exact ⟨⟨ha,hb⟩,hc,by linarith [alpha_pos]⟩
  apply (integrable_indicator_iff hS).mpr
  apply Measure.integrableOn_of_bounded (M := kernelCap w)
    (ne_of_lt (lt_of_le_of_lt (measure_mono hr) (isCompact_Icc.prod isCompact_Icc).measure_lt_top))
    (measurable_kernel w).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with v hv
  rw [Real.norm_eq_abs]
  exact published_kernel_abs w (hsub hv)

theorem published_integrable (w : Fin 21 → ℝ) : Integrable (masked publishedReducedDomain w) :=
  masked_integrable w published_measurable Subset.rfl

theorem high_integrable (w : Fin 21 → ℝ) : Integrable (masked highDomain w) :=
  masked_integrable w high_measurable inter_subset_left


theorem high_nonneg {w : Fin 21 → ℝ} (hw : ∀ j, 0 ≤ w j) : 0 ≤ highLoss w := by
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro v
  unfold masked
  split_ifs with hv
  · exact div_nonneg (profile_nonneg hw _) (published_denominator hv.1).1.le
  · exact le_rfl

/-- The high y fibre, exactly as in the upstream split file. -/
def highFibre (w : Fin 21 → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (1/4)..(1/2-2*alpha-x), kernel (profile w) x y

theorem inner_high_eq (w : Fin 21 → ℝ) {x : ℝ}
    (hx : x ∈ Icc alpha (1/4-2*alpha)) :
    (∫ y, masked highDomain w (x,y)) = highFibre w x := by
  have he : (fun y => masked highDomain w (x,y)) =
      (Ioc (1/4) (1/2-2*alpha-x)).indicator (kernel (profile w) x) := by
    funext y
    simp only [masked, high_iff, hx, true_and, indicator]
    split_ifs <;> rfl
  rw [he, integral_indicator measurableSet_Ioc]
  exact (intervalIntegral.integral_of_le (by linarith [hx.2])).symm

/-- Full two-dimensional weighted Fubini on precisely the missing triangle. -/
theorem high_eq_fibres (w : Fin 21 → ℝ) :
    highLoss w = 4 * ∫ x in alpha..(1/4-2*alpha), highFibre w x := by
  unfold highLoss
  rw [show (∫ v : ℝ × ℝ, masked highDomain w v) =
    ∫ x, ∫ y, masked highDomain w (x,y) from integral_prod _ (high_integrable w)]
  have hs : Function.support (fun x => ∫ y, masked highDomain w (x,y)) ⊆
      Icc alpha (1/4-2*alpha) := by
    intro x hx
    by_contra hn
    apply hx
    have he : (fun y => masked highDomain w (x,y)) = 0 := by
      funext y
      have hv : (x,y) ∉ highDomain := fun hv => hn ((high_iff x y).mp hv).1
      simp only [masked, ite_eq_right hv, Pi.zero_apply]
    change (∫ y, masked highDomain w (x,y)) = 0
    rw [he]
    simp
  rw [Wu2008DoubleSieve.truncatedSixthMass_integral_eq_interval high_x_bounds hs]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le high_x_bounds] at hx
  exact inner_high_eq w hx

end
end Wu08G6High
