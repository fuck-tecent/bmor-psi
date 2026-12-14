import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellTaperedLattice
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellSmoothingError
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellUnitCharts

/- DoubleSieve5TypeI2ShellTaperedSplit -/
section SourceDoubleSieve5TypeI2ShellTaperedSplit

/- Adapted from A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Compiler version 4.36.0, in namespace WangDS, with only needed auxiliary estimates. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

def taperedStratum (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (q : ℕ) (i : ShellDivisorTuple) : ℝ → ℂ :=
  cutWeightedBox X b (boxTaperFactors X b E δ) (shellMask q i)

def largeDivisorTuples (X q : ℕ) (r : ℝ) : Finset ShellDivisorTuple :=
  (shellDivisorTuples q).filter fun i => x X ^ r ≤ (tripleProduct (shellMultiples i) : ℝ)

def taperedLarge (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ) (q : ℕ)
    (α : ℝ) : ℂ :=
  ∑ i ∈ largeDivisorTuples X q r, shellMobius i * taperedStratum X b E δ q i α

theorem taperedStratum_eq_mix (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (q : ℕ) (i : ShellDivisorTuple) (α : ℝ) :
    taperedStratum X b E δ q i α =
      ∑ k : CutKeys X, (cutMixWeight X (boxTaperFactors X b E δ) k : ℂ) *
        maskedBox X (clippedBox X b k) (shellMultiples i) (shellShortMask q i) α := by
  unfold taperedStratum
  rw [cutWeightedBox_eq_mix]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold maskedBox
  have he : shellMask q i = fun n v w =>
      (shellMultiples i).1 ∣ n ∧ (shellMultiples i).2.1 ∣ v ∧ (shellMultiples i).2.2 ∣ w ∧
        (n / (shellMultiples i).1).Coprime (shellShortMask q i).1 ∧
        (v / (shellMultiples i).2.1).Coprime (shellShortMask q i).2.1 ∧
        (w / (shellMultiples i).2.2).Coprime (shellShortMask q i).2.2 := by
    funext n v w
    apply propext
    constructor
    · rintro ⟨h₀, h₁, h₂, h₃⟩
      exact ⟨h₀, h₂, h₃, h₁, Nat.coprime_one_right _, Nat.coprime_one_right _⟩
    · rintro ⟨h₀, h₁, h₂, h₃, _, _⟩
      exact ⟨h₀, h₃, h₁, h₂⟩
  rw [he]

theorem taperedLarge_eq_mix (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q : ℕ) (α : ℝ) :
    taperedLarge X b E δ r q α =
      ∑ k : CutKeys X, (cutMixWeight X (boxTaperFactors X b E δ) k : ℂ) *
        ∑ i ∈ largeDivisorTuples X q r, shellMobius i *
          maskedBox X (clippedBox X b k) (shellMultiples i) (shellShortMask q i) α := by
  unfold taperedLarge
  simp_rw [taperedStratum_eq_mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem taperedBox_eq_sum_shell (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (q : ℕ) [NeZero q] (α : ℝ) :
    taperedBox X b E δ α =
      ∑ i ∈ shellDivisorTuples q, shellMobius i * taperedStratum X b E δ q i α := by
  unfold taperedBox taperedStratum cutWeightedBox
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := shellDivisorTuples q) (t := dyad X b.short)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm (s := shellDivisorTuples q) (t := dyad X b.left)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm (s := shellDivisorTuples q) (t := dyad X b.right)]
  refine Finset.sum_congr rfl fun w _ => ?_
  let P := (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
    ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X
  let z : ℂ := ((∏ j : Fin 6, boxTaperFactors X b E δ j (cutArguments X v w (n * v * w) j) : ℝ) : ℂ) *
    (b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((n * v * w : ℕ) * α))
  by_cases hp : P
  · have hz : (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
          ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ True :=
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, trivial⟩
    rw [ite_eq_left hz]
    change z = _
    rw [← mobius_atom_expansion (q := q) n v w z]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hm : shellMask q i n v w
    · have hh : (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
          ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ shellMask q i n v w :=
        ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hm⟩
      rw [ite_eq_left hm, ite_eq_left hh]
    · have hh : ¬ ((n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
        ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ shellMask q i n v w) :=
        fun h => hm h.2.2.2.2.2
      rw [ite_eq_right hm, ite_eq_right hh]
  · have hh (M : Prop) : ¬ ((n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
        ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ M) :=
      fun h => hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    rw [ite_eq_right (hh True)]
    symm
    exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (hh (shellMask q i n v w)), mul_zero]

theorem taperedBox_proj_split {X q : ℕ} [NeZero q] {b : TwoSmoothBox} {E : BoxEndpoints}
    {δ β r : ℝ} (hx : 0 < x X) (hδ : 0 < δ) (hleft : 0 < b.left) (hright : 0 < b.right)
    (he : E.Matches b) (hhi : E.productHi ≤ 2 * x X) (a : (ZMod q)ˣ) :
    project (chart (taperedBox X b E δ) β) a =
      project (chart (taperedLarge X b E δ r q) β) a +
        retainedPoissonChart X b r (fun _ => smoothedAmplitude X b E δ β) a := by
  have heq : taperedBox X b E δ = fun α => ∑ i ∈ shellDivisorTuples q, shellMobius i * taperedStratum X b E δ q i α :=
    funext (taperedBox_eq_sum_shell X b E δ q)
  rw [heq]
  have hs (I : Finset ShellDivisorTuple) :
      project (chart (fun α => ∑ i ∈ I, shellMobius i * taperedStratum X b E δ q i α) β) a =
        ∑ i ∈ I, shellMobius i * project (chart (taperedStratum X b E δ q i) β) a := by
    rw [show chart (fun α => ∑ i ∈ I, shellMobius i * taperedStratum X b E δ q i α) β =
      fun a => ∑ i ∈ I, shellMobius i * chart (taperedStratum X b E δ q i) β a from rfl, project_sum]
    exact Finset.sum_congr rfl fun i _ => project_smul _ _ _
  rw [hs]
  unfold taperedLarge
  rw [hs]
  let F (i : ShellDivisorTuple) := shellMobius i * project (chart (taperedStratum X b E δ q i) β) a
  change (∑ i ∈ shellDivisorTuples q, F i) =
    (∑ i ∈ largeDivisorTuples X q r, F i) + retainedPoissonChart X b r _ a
  have hsmall : (shellDivisorTuples q).filter (fun i => ¬ x X ^ r ≤ (tripleProduct (shellMultiples i) : ℝ)) =
      smallDivisorTuples X q r := by simp only [smallDivisorTuples_eq_filter, not_le]
  rw [← Finset.sum_filter_add_sum_filter_not (shellDivisorTuples q)
    (fun i => x X ^ r ≤ (tripleProduct (shellMultiples i) : ℝ)) F, hsmall]
  apply congrArg ((∑ i ∈ largeDivisorTuples X q r, F i) + ·)
  unfold retainedPoissonChart F
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := (Finset.mem_filter.mp (show i ∈ (shellDivisorTuples q).filter _ from
    smallDivisorTuples_eq_filter X q r ▸ hi)).1
  apply congrArg (shellMobius i * ·)
  exact congrArg (fun F => project F a)
    (funext fun u => weighted_shell_chart_eq hx hδ hleft hright he hhi i hi' u)

theorem taperedBox_add_int (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ α : ℝ) (s : ℤ) :
    taperedBox X b E δ (α + s) = taperedBox X b E δ α := by
  unfold taperedBox
  simp_rw [cutWeightedBox_eq_mix, taper_boxSumWith_add_int]

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellTaperedSplit

/- DoubleSieve5TypeI2ShellTaperedTop -/
section SourceDoubleSieve5TypeI2ShellTaperedTop

/- Adapted from Droll et al., goldbach-frontier b9a1090c, Apache-2.0. Top chart definitions and continuity ported to 4.36. -/
namespace WangDS.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory Function DS5Plan
open scoped Classical ContDiff

noncomputable section

def taperedTopUnit (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  if x X ^ (1 / 2 - r) < (q : ℝ) then
    retainedPoissonChart X b r (fun _ => smoothedAmplitude X b E δ β) a
  else 0

def taperedTop (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ) :
    ℕ → ℕ → ℝ → ℂ :=
  onNumerator (taperedTopUnit X b E δ r)

private theorem continuous_smoothedAmplitude_beta (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (n : ℕ) (u v : ℝ) : Continuous (fun β => smoothedAmplitude X b E δ β n u v) := by
  unfold smoothedAmplitude
  split_ifs
  · unfold e
    fun_prop
  · exact continuous_const

theorem continuous_taperedTopUnit (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) : Continuous (taperedTopUnit X b E δ r q a) := by
  have hf (i : ShellDivisorTuple) (v : (ZMod q)ˣ) :
      Continuous (fun β => smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (smoothedAmplitude X b E δ β) v) := by
    unfold smoothChart
    exact continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun w _ =>
      (continuous_const.mul (continuous_smoothedAmplitude_beta X b E δ n _ _)).mul continuous_const
  have hg (i : ShellDivisorTuple) :
      Continuous (fun β => project
        (smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (smoothedAmplitude X b E δ β)) a) := by
    unfold project
    exact (hf i a).sub ((continuous_finsetSum _ fun v _ => hf i v).div_const _)
  by_cases hq : x X ^ (1 / 2 - r) < (q : ℝ)
  · unfold taperedTopUnit
    simp only [ite_eq_left hq, retainedPoissonChart]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hg i)
  · unfold taperedTopUnit
    simp only [ite_eq_right hq]
    exact continuous_const

theorem continuous_taperedTop (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q a : ℕ) : Continuous (taperedTop X b E δ r q a) :=
  continuous_onNumerator _ (continuous_taperedTopUnit X b E δ r) q a

end
end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellTaperedTop
