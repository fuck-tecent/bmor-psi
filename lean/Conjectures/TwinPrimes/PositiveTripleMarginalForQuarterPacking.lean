import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace PositiveTripleMarginalProof

open Filter Topology MeasureTheory Set

noncomputable def coeff (j : ℕ) : ℝ :=
  4 * (2 * (j : ℝ) + 1) / (49 ^ (j + 1) * (2 * (j : ℝ) + 3))

noncomputable def term (j : ℕ) (s : ℝ) : ℝ :=
  coeff j * s ^ (2 * j)

noncomputable def Hfn (s : ℝ) : ℝ :=
  ∑' j : ℕ, term j s

noncomputable def hfn (x : ℝ) : ℝ :=
  Hfn (2 * x - 1)

noncomputable def vfn (x : ℝ) : ℝ :=
  x * hfn x + 2 * (∫ y in (1 - x)..1, hfn y)

noncomputable def gfn (x : ℝ) : ℝ :=
  1 / (4 - x)

noncomputable def maj (j : ℕ) : ℝ :=
  (4 / 49 : ℝ) * (1 / 49 : ℝ) ^ j

lemma coeff_pos (j : ℕ) : 0 < coeff j := by
  unfold coeff
  positivity

lemma coeff_le_maj (j : ℕ) : coeff j ≤ maj j := by
  unfold coeff maj
  have h49 : (0 : ℝ) < 49 ^ (j + 1) := by positivity
  have hden : (0 : ℝ) < 2 * (j : ℝ) + 3 := by positivity
  have hpow : (4 / 49 : ℝ) * (1 / 49 : ℝ) ^ j = 4 / (49 : ℝ) ^ (j + 1) := by
    rw [div_pow, one_pow, pow_succ]
    ring
  rw [hpow, div_le_div_iff₀ (mul_pos h49 hden) h49]
  nlinarith

lemma abs_pow_two_mul_le_one {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ) :
    |s ^ (2 * j)| ≤ 1 := by
  rw [abs_pow]
  have h1 : |s| ≤ 1 := abs_le.mpr hs
  exact pow_le_one₀ (abs_nonneg s) h1

lemma term_nonneg (j : ℕ) (s : ℝ) : 0 ≤ term j s := by
  unfold term
  have hc : 0 ≤ coeff j := le_of_lt (coeff_pos j)
  have hp : 0 ≤ s ^ (2 * j) := by
    rw [pow_mul]
    positivity
  exact mul_nonneg hc hp

lemma norm_term_le_maj {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ) :
    ‖term j s‖ ≤ maj j := by
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg j s)]
  unfold term
  have hc : coeff j ≤ maj j := coeff_le_maj j
  have hp : s ^ (2 * j) ≤ 1 := by
    calc s ^ (2 * j) ≤ |s ^ (2 * j)| := le_abs_self _
    _ ≤ 1 := abs_pow_two_mul_le_one hs j
  calc coeff j * s ^ (2 * j) ≤ coeff j * 1 :=
        mul_le_mul_of_nonneg_left hp (le_of_lt (coeff_pos j))
    _ = coeff j := mul_one _
    _ ≤ maj j := hc

lemma summable_maj : Summable maj := by
  unfold maj
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 / 49 : ℝ)

lemma tsum_maj : ∑' j : ℕ, maj j = 1 / 12 := by
  unfold maj
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma summable_term {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : Summable (fun j => term j s) :=
  Summable.of_norm_bounded summable_maj (fun j => norm_term_le_maj hs j)

lemma Hfn_pos {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : 0 < Hfn s := by
  have h0 : 0 < term 0 s := by
    unfold term coeff
    norm_num
  have hle : term 0 s ≤ Hfn s :=
    (summable_term hs).le_tsum 0 (fun j _ => term_nonneg j s)
  linarith

lemma Hfn_le_one_twelfth {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : Hfn s ≤ 1 / 12 := by
  rw [← tsum_maj]
  exact (summable_term hs).tsum_le_tsum (fun j => by
    have h := norm_term_le_maj hs j
    rwa [Real.norm_eq_abs, abs_of_nonneg (term_nonneg j s)] at h) summable_maj

lemma Hfn_neg (s : ℝ) : Hfn (-s) = Hfn s := by
  unfold Hfn term
  congr 1
  ext j
  rw [(even_two_mul j).neg_pow]

lemma continuousOn_Hfn : ContinuousOn Hfn (Set.Icc (-1 : ℝ) 1) := by
  unfold Hfn
  refine continuousOn_tsum (fun j => ?_) summable_maj (fun j s hs => norm_term_le_maj hs j)
  unfold term
  exact (continuous_const.mul (continuous_pow (2 * j))).continuousOn

lemma continuousOn_hfn : ContinuousOn hfn (Set.Icc (0 : ℝ) 1) := by
  unfold hfn
  refine continuousOn_Hfn.comp (continuous_const.mul continuous_id |>.sub continuous_const).continuousOn ?_
  intro x hx
  constructor <;> linarith [hx.1, hx.2]

lemma two_mul_sub_one_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    2 * x - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> linarith [hx.1, hx.2]

lemma hfn_symm (x : ℝ) : hfn (1 - x) = hfn x := by
  unfold hfn
  have h1 : 2 * (1 - x) - 1 = -(2 * x - 1) := by ring
  rw [h1, Hfn_neg]

lemma vfn_le_quarter {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : vfn x ≤ x / 4 := by
  unfold vfn
  have hsub : Set.uIcc (1 - x) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by linarith [hx.1] : 1 - x ≤ 1)]
    intro y hy
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hint_h : IntervalIntegrable hfn volume (1 - x) 1 :=
    (continuousOn_hfn.mono hsub).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ => (1 / 12 : ℝ)) volume (1 - x) 1 :=
    intervalIntegrable_const
  have hint_le : ∫ y in (1 - x)..1, hfn y ≤ ∫ _ in (1 - x)..1, (1 / 12 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith [hx.1]) hint_h hint_c ?_
    intro y hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact Hfn_le_one_twelfth (two_mul_sub_one_mem hy01)
  have hint_const : ∫ _ in (1 - x)..1, (1 / 12 : ℝ) = x / 12 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hx_h : x * hfn x ≤ x * (1 / 12) :=
    mul_le_mul_of_nonneg_left (Hfn_le_one_twelfth (two_mul_sub_one_mem hx)) hx.1
  linarith

lemma integral_pow_even_symm (s : ℝ) (j : ℕ) :
    ∫ u in (-s)..s, u ^ (2 * j) = 2 * s ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  let F : ℝ → ℝ := fun u => u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hderiv : ∀ u ∈ Set.uIcc (-s) s, HasDerivAt F (u ^ (2 * j)) u := by
    intro u _
    have hden : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow (2 * j + 1) u).div_const (2 * (j : ℝ) + 1)
    convert h1 using 1
    rw [Nat.add_sub_cancel]
    push_cast
    rw [mul_div_cancel_left₀ _ hden]
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (2 * j)) volume (-s) s :=
    (continuous_pow (2 * j)).intervalIntegrable (-s) s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hneg : (-s) ^ (2 * j + 1) = -(s ^ (2 * j + 1)) := by
    rw [pow_succ, (even_two_mul j).neg_pow]
    ring
  rw [hneg]
  ring

lemma integral_term_symm (s : ℝ) (j : ℕ) :
    s * term j s + ∫ u in (-s)..s, term j u = (4 / 49 ^ (j + 1)) * s ^ (2 * j + 1) := by
  unfold term
  rw [intervalIntegral.integral_const_mul, integral_pow_even_symm]
  unfold coeff
  have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  have h3 : (49 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [h1, h2, h3]
  ring

lemma geom_series_symm {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => (4 / 49 ^ (j + 1) : ℝ) * s ^ (2 * j + 1)) (4 * s / (49 - s ^ 2)) := by
  have hs2 : 0 ≤ s ^ 2 / 49 := by positivity
  have hs2_lt : s ^ 2 / 49 < 1 := by
    have hle : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hs2 hs2_lt).mul_left (4 * s / 49 : ℝ)
  have hterm : (fun j : ℕ => (4 * s / 49 : ℝ) * (s ^ 2 / 49) ^ j) =
      (fun j : ℕ => (4 / 49 ^ (j + 1) : ℝ) * s ^ (2 * j + 1)) := by
    ext j
    rw [div_pow, ← pow_mul, pow_succ, pow_succ]
    ring
  rw [hterm] at hgeom
  have hval : (4 * s / 49 : ℝ) * (1 - s ^ 2 / 49)⁻¹ = 4 * s / (49 - s ^ 2) := by
    have hden : 49 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hden2 : 1 - s ^ 2 / 49 ≠ 0 := by linarith
    field_simp [hden, hden2]
  rwa [hval] at hgeom

lemma continuous_term (j : ℕ) : Continuous (term j) := by
  unfold term
  exact continuous_const.mul (continuous_pow (2 * j))

lemma continuous_finSum (n : ℕ) : Continuous (fun u => ∑ j ∈ Finset.range n, term j u) := by
  induction n with
  | zero => simp; exact continuous_const
  | succ m ih =>
      have hstep : (fun u => ∑ j ∈ Finset.range (m + 1), term j u) =
          (fun u => (∑ j ∈ Finset.range m, term j u) + term m u) := by
        ext u; exact Finset.sum_range_succ _ m
      rw [hstep]
      exact ih.add (continuous_term m)

lemma vfn_diff_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    vfn x - vfn (1 - x) = gfn x - gfn (1 - x) := by
  let s : ℝ := 2 * x - 1
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := two_mul_sub_one_mem hx
  have h1mx : 1 - x ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hint_sub : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable hfn volume a b := by
    intro a b ha hb
    refine (continuousOn_hfn.mono ?_).intervalIntegrable
    intro y hy
    rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hadj : (∫ y in (1 - x)..x, hfn y) + (∫ y in x..1, hfn y) = ∫ y in (1 - x)..1, hfn y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (1 - x) x h1mx hx)
      (hint_sub x 1 hx ⟨by norm_num, le_rfl⟩)
  have hv_step1 : vfn x - vfn (1 - x) = s * Hfn s + 2 * ∫ y in (1 - x)..x, hfn y := by
    unfold vfn
    have h1mx_symm : hfn (1 - x) = hfn x := hfn_symm x
    have h11 : 1 - (1 - x) = x := by ring
    rw [h1mx_symm, h11]
    have hsub_int : (∫ y in (1 - x)..1, hfn y) - (∫ y in x..1, hfn y) = ∫ y in (1 - x)..x, hfn y := by
      linarith
    have hhx : hfn x = Hfn s := rfl
    dsimp [s]
    rw [← hhx]
    linarith
  have hchg : 2 * ∫ y in (1 - x)..x, hfn y = ∫ u in (-s)..s, Hfn u := by
    have hc := intervalIntegral.integral_comp_mul_sub (a := 1 - x) (b := x) (c := (2 : ℝ))
      Hfn (by norm_num) (1 : ℝ)
    have ha : 2 * (1 - x) - 1 = -s := by dsimp [s]; ring
    have hb : 2 * x - 1 = s := by dsimp [s]
    rw [ha, hb, smul_eq_mul] at hc
    change 2 * ∫ y in (1 - x)..x, Hfn (2 * y - 1) = ∫ u in (-s)..s, Hfn u
    rw [hc]
    ring
  rw [hv_step1, hchg]
  let F : ℕ → ℝ → ℝ := fun n u => ∑ j ∈ Finset.range n, term j u
  have huIoc_sub : Set.uIoc (-s) s ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    have hmem : u ∈ Set.uIcc (-s) s := Set.uIoc_subset_uIcc hu
    rcases Set.mem_uIcc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      constructor <;> linarith [hs.1, hs.2]
  have htend_int : Tendsto (fun n => ∫ u in (-s)..s, F n u) atTop (𝓝 (∫ u in (-s)..s, Hfn u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 / 12 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall (fun n => (continuous_finSum n).aestronglyMeasurable)
    · refine Eventually.of_forall (fun n => Eventually.of_forall (fun u hu => ?_))
      have hu1 : u ∈ Set.Icc (-1 : ℝ) 1 := huIoc_sub hu
      have hnn : 0 ≤ F n u := Finset.sum_nonneg (fun j _ => term_nonneg j u)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc F n u ≤ ∑' j : ℕ, term j u :=
            (summable_term hu1).sum_le_tsum (Finset.range n) (fun j _ => term_nonneg j u)
        _ = Hfn u := rfl
        _ ≤ 1 / 12 := Hfn_le_one_twelfth hu1
    · refine Eventually.of_forall (fun u hu => ?_)
      have hu1 : u ∈ Set.Icc (-1 : ℝ) 1 := huIoc_sub hu
      exact (summable_term hu1).hasSum.tendsto_sum_nat
  have htend_s : Tendsto (fun n => s * F n s) atTop (𝓝 (s * Hfn s)) :=
    ((summable_term hs).hasSum.tendsto_sum_nat).const_mul s
  have htend_sum : Tendsto (fun n => s * F n s + ∫ u in (-s)..s, F n u) atTop
      (𝓝 (s * Hfn s + ∫ u in (-s)..s, Hfn u)) :=
    htend_s.add htend_int
  have hfn_eq : (fun n => s * F n s + ∫ u in (-s)..s, F n u) =
      (fun n => ∑ j ∈ Finset.range n, (4 / 49 ^ (j + 1) : ℝ) * s ^ (2 * j + 1)) := by
    ext n
    dsimp [F]
    rw [Finset.mul_sum]
    have hint_sum : ∫ u in (-s)..s, ∑ j ∈ Finset.range n, term j u =
        ∑ j ∈ Finset.range n, ∫ u in (-s)..s, term j u := by
      induction n with
      | zero => simp
      | succ m ih =>
          have hstep : (fun u => ∑ j ∈ Finset.range (m + 1), term j u) =
              (fun u => (∑ j ∈ Finset.range m, term j u) + term m u) := by
            ext u; exact Finset.sum_range_succ _ m
          rw [hstep, intervalIntegral.integral_add
            ((continuous_finSum m).intervalIntegrable (-s) s)
            ((continuous_term m).intervalIntegrable (-s) s),
            ih, Finset.sum_range_succ]
    rw [hint_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => integral_term_symm s j)
  rw [hfn_eq] at htend_sum
  have htend_geom : Tendsto (fun n => ∑ j ∈ Finset.range n, (4 / 49 ^ (j + 1) : ℝ) * s ^ (2 * j + 1))
      atTop (𝓝 (4 * s / (49 - s ^ 2))) :=
    (geom_series_symm hs).tendsto_sum_nat
  have heq : s * Hfn s + ∫ u in (-s)..s, Hfn u = 4 * s / (49 - s ^ 2) :=
    tendsto_nhds_unique htend_sum htend_geom
  rw [heq]
  unfold gfn
  dsimp [s]
  have h4x : 4 - x ≠ 0 := by linarith [hx.2]
  have h3x : 4 - (1 - x) ≠ 0 := by linarith [hx.1]
  have h49s : 49 - (2 * x - 1) ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  field_simp [h4x, h3x, h49s]
  ring

lemma vfn_lt_gfn {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : vfn x < gfn x := by
  by_cases hhalf : x ≤ 1 / 2
  · have hv : vfn x ≤ x / 4 := vfn_le_quarter hx
    have hg : 1 / 4 ≤ gfn x := by
      unfold gfn
      have hpos : 0 < 4 - x := by linarith [hx.2]
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith [hx.1]
    linarith
  · push Not at hhalf
    let y : ℝ := 1 - x
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [y]; constructor <;> linarith [hx.1, hx.2]
    have hy_half : y ≤ 1 / 2 := by dsimp [y]; linarith
    have hvy : vfn y ≤ y / 4 := vfn_le_quarter hy
    have hgy : 1 / 4 ≤ gfn y := by
      unfold gfn
      have hpos : 0 < 4 - y := by linarith [hy.2]
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith [hy.1]
    have hlt_y : vfn y < gfn y := by linarith
    have hdiff : vfn x - vfn y = gfn x - gfn y := vfn_diff_eq hx
    linarith

lemma gfn_sub_vfn_symm {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gfn x - vfn x = gfn (1 - x) - vfn (1 - x) := by
  have hdiff := vfn_diff_eq hx
  linarith

end PositiveTripleMarginalProof

theorem Conjectures.TwinPrimes.PositiveTripleMarginalForQuarterPacking : (by
  classical
  exact
    let H := fun s : ℝ => ∑' j : ℕ, 4*(2*(j:ℝ)+1)/(49^(j+1)*(2*(j:ℝ)+3))*s^(2*j)
    let h := fun x : ℝ => H (2*x-1)
    let v := fun x : ℝ => x*h x+2*(∫ y in (1-x)..1, h y)
    let g := fun x : ℝ => 1/(4-x)
    ContinuousOn h (Set.Icc 0 1) ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1,
     0 < h x ∧ h x ≤ 1/12 ∧ h (1-x) = h x ∧ v x ≤ x/4 ∧
     v x < g x ∧ g x-v x = g (1-x)-v (1-x)) := by
  classical
  dsimp only
  refine ⟨PositiveTripleMarginalProof.continuousOn_hfn, fun x hx => ?_⟩
  have hs := PositiveTripleMarginalProof.two_mul_sub_one_mem hx
  exact ⟨PositiveTripleMarginalProof.Hfn_pos hs,
          PositiveTripleMarginalProof.Hfn_le_one_twelfth hs,
          PositiveTripleMarginalProof.hfn_symm x,
          PositiveTripleMarginalProof.vfn_le_quarter hx,
          PositiveTripleMarginalProof.vfn_lt_gfn hx,
          PositiveTripleMarginalProof.gfn_sub_vfn_symm hx⟩
