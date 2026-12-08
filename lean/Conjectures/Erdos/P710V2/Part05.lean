import Conjectures.Erdos.P710V2.Part04

section
open Set MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem binKernel_column_continuousOn (w σ₀ S d c lo θ : ℝ) :
    ContinuousOn (fun x => binKernel w σ₀ S d c lo x (θ - Real.log x)) (Ioi 0) := by
  intro x hx
  have hl : ContinuousAt Real.log x := Real.continuousAt_log hx.ne'
  unfold binKernel
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul
  · exact continuousAt_const.div continuousAt_id hx.ne'
  · exact (tentKernel_continuous w).continuousAt.comp
      ((continuousAt_const.sub hl).sub continuousAt_const |>.sub continuousAt_const |>.add
        (continuousAt_const.mul (hl.sub continuousAt_const)))
set_option maxHeartbeats 4000000 in
theorem histogramKernel_bound {w a l : ℝ} (hw : 0 < w) (ha : 0 < a) (hl : 0 < l)
    (σ₀ : ℝ) (v m : ℕ → ℝ) (N i : ℕ) {x σ : ℝ} (hx : l ≤ x) (hm : 0 ≤ m i) :
    |histogramKernel w a σ₀ v m N i x σ| ≤ (1 / l) * (1 / w) := by
  have hc := transportC_bounds ha hm
  have hx0 := hl.trans_le hx
  have hcv : transportC a (m i) / x ≤ 1 / l :=
    (div_le_div_iff₀ hx0 hl).mpr (by nlinarith [hc.2])
  rw [abs_of_nonneg (histogramKernel_nonneg ha v m N i hx0 σ hm)]
  exact mul_le_mul hcv (tentKernel_bound hw _) (tentKernel_nonneg _ _) (by positivity)
set_option maxHeartbeats 4000000 in
noncomputable def valuationTransportSum (L lo step w a σ₀ : ℝ) (N j : ℕ) (θ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N,
    ∑ p ∈ primeInterval (uniformGrid lo step i * L) (uniformGrid lo step (i + 1) * L),
      ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) *
        histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step j)
          N i ((p : ℝ) / L) (θ - Real.log ((p : ℝ) / L))
set_option maxHeartbeats 4000000 in
theorem valuation_bin_quadrature {L lo step w a : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step) (hw : 0 < w) (ha : 0 < a)
    (σ₀ θ : ℝ) (N j i : ℕ) :
    |(∑ p ∈ primeInterval (uniformGrid lo step i * L) (uniformGrid lo step (i + 1) * L),
        ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) *
          histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step j)
            N i ((p : ℝ) / L) (θ - Real.log ((p : ℝ) / L))) -
      ∫ x in uniformGrid lo step i..uniformGrid lo step (i + 1),
        valuationDensity L lo step j i *
          histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step j) N i x (θ - Real.log x)| ≤
      (kernelOscillationConstant lo w * step) *
        (2 * valuationBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) j) := by
  let v := uniformGrid lo step
  let m := valuationDensity L lo step j
  let g := fun x => histogramKernel w a σ₀ v m N i x (θ - Real.log x)
  have hv (k : ℕ) := uniformGrid_pos hlo hs k
  have hvm := uniformGrid_mono (lo := lo) hs.le
  have hm (k : ℕ) : 0 ≤ m k := valuationDensity_nonneg hL hs j k
  have hq := finite_bin_quadrature (primeInterval (v i * L) (v (i + 1) * L))
    (fun p : ℕ => (j.factorization p : ℝ) * (Real.log (p : ℝ) / L))
    (fun p : ℕ => (p : ℝ) / L) g (v i) (v (i + 1)) (m i)
    (kernelOscillationConstant lo w * step) (hvm (by omega)) (hm i)
    (fun p _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_nat_nonneg p) hL.le))
    (fun p hp => by
      have hp' := (mem_primeInterval (mul_nonneg (hv (i + 1)).le hL.le)).mp hp
      exact ⟨(le_div_iff₀ hL).mpr hp'.2.1.le, (div_le_iff₀ hL).mpr hp'.2.2⟩)
    ((binKernel_column_continuousOn _ _ _ _ _ _ _).mono (fun x hx => (hv i).trans_le hx.1))
    (fun x hx => by
      have hd := transportD_bounds ha (hm i)
      have hc := transportC_bounds ha (hm i)
      have hlv : lo ≤ v i := by
        dsimp [v, uniformGrid]
        linarith [mul_nonneg hs.le (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      simpa only [g, histogramKernel, v, uniformGrid_step] using
        binKernel_column_oscillation hlo hlv hx hw hd.1.le hd.2 hc.1.le hc.2)
  have hmass : m i * (v (i + 1) - v i) = valuationBinMass L (v i) (v (i + 1)) j :=
    valuationDensity_mass hs j i
  change |(∑ p ∈ primeInterval (v i * L) (v (i + 1) * L),
    ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) * g ((p : ℝ) / L)) -
      ∫ x in v i..v (i + 1), m i * g x| ≤ _
  rw [intervalIntegral.integral_const_mul]
  change |(∑ p ∈ primeInterval (v i * L) (v (i + 1) * L),
    ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) * g ((p : ℝ) / L)) -
      m i * ∫ x in v i..v (i + 1), g x| ≤ _
  change |(∑ p ∈ primeInterval (v i * L) (v (i + 1) * L),
    ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) * g ((p : ℝ) / L)) -
      m i * ∫ x in v i..v (i + 1), g x| ≤ _ at hq
  simp only [valuationBinMass] at hmass ⊢
  simpa only [hmass, sub_self, abs_zero, zero_mul, add_zero, ← two_mul] using hq
set_option maxHeartbeats 4000000 in
theorem valuationTransportSum_le {L lo step w a : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step) (hw : 0 < w) (ha : 0 < a)
    (σ₀ θ : ℝ) (N : ℕ) {j : ℕ} (hj : j ≠ 0) :
    valuationTransportSum L lo step w a σ₀ N j θ ≤
      a + 2 * kernelOscillationConstant lo w * step * (Real.log (j : ℝ) / L) := by
  let v := uniformGrid lo step
  let m := valuationDensity L lo step j
  let I := ∑ i ∈ Finset.range N, ∫ x in v i..v (i + 1),
    m i * histogramKernel w a σ₀ v m N i x (θ - Real.log x)
  have hcap : I ≤ a := histogram_column_capacity hw ha σ₀ θ v m N
    (uniformGrid_pos hlo hs) (uniformGrid_mono hs.le) (valuationDensity_nonneg hL hs j)
  have herr : |valuationTransportSum L lo step w a σ₀ N j θ - I| ≤
      2 * kernelOscillationConstant lo w * step *
        (∑ i ∈ Finset.range N, valuationBinMass L (v i) (v (i + 1)) j) := by
    unfold valuationTransportSum I
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ Finset.range N, (kernelOscillationConstant lo w * step) *
          (2 * valuationBinMass L (v i) (v (i + 1)) j) := by
        apply Finset.sum_le_sum
        intro i _
        exact valuation_bin_quadrature hL hlo hs hw ha σ₀ θ N j i
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hmass := valuation_histogram_mass_bound hL hlo hs hj N
  simp only [valuationDensity_mass hs] at hmass
  have he := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ 2 * kernelOscillationConstant lo w * step by
      exact mul_nonneg (mul_nonneg (by norm_num) (kernelOscillationConstant_nonneg hlo hw)) hs.le)
  have hu := le_abs_self (valuationTransportSum L lo step w a σ₀ N j θ - I)
  dsimp only [v] at herr he
  linarith
end OMA.E710
end

-- module OMA.E710.HistogramStability
section
open Set
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def histogramStabilityConstant (lo step w a : ℝ) (N : ℕ) : ℝ :=
  (((1 + a) / a) / lo) * (1 / w) + (1 / lo) *
    ((2 * (N : ℝ) * (1 / a * (step / lo)) + 1 / a * (step / lo)) / w ^ 2)
set_option maxHeartbeats 4000000 in
theorem histogramStabilityConstant_nonneg {lo step w a : ℝ}
    (hlo : 0 < lo) (hs : 0 < step) (hw : 0 < w) (ha : 0 < a) (N : ℕ) :
    0 ≤ histogramStabilityConstant lo step w a N := by
  unfold histogramStabilityConstant
  positivity
set_option maxHeartbeats 4000000 in
theorem histogramKernel_one_prime {L lo step w a : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step) (hw : 0 < w) (ha : 0 < a)
    (σ₀ σ : ℝ) (N i : ℕ) (hi : i < N) {j p : ℕ} (hj : j ≠ 0) (hp : p.Prime)
    {x : ℝ} (hx : x ∈ Icc (uniformGrid lo step i) (uniformGrid lo step (i + 1))) :
    |histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step j) N i x σ -
      histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step (j * p)) N i x σ| ≤
      histogramStabilityConstant lo step w a N * (Real.log (p : ℝ) / L / step) := by
  let v := uniformGrid lo step
  let m := valuationDensity L lo step j
  let n := valuationDensity L lo step (j * p)
  let δ := Real.log (p : ℝ) / L / step
  let R := step / lo
  have hδ : 0 ≤ δ := div_nonneg (div_nonneg (log_nat_nonneg _) hL.le) hs.le
  have hR : 0 ≤ R := div_nonneg hs.le hlo.le
  have hm (k : ℕ) : 0 ≤ m k := valuationDensity_nonneg hL hs j k
  have hn (k : ℕ) : 0 ≤ n k := valuationDensity_nonneg hL hs (j * p) k
  have hdiff (k : ℕ) : |m k - n k| ≤ δ := by
    rw [abs_sub_comm]
    exact valuationDensity_mul_prime_diff hL hs hj hp k
  have hv (k : ℕ) : lo ≤ v k := by
    dsimp [v, uniformGrid]
    linarith [mul_nonneg hs.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hmono : Monotone v := uniformGrid_mono hs.le
  have hω (k : ℕ) : |Real.log (v (k + 1)) - Real.log (v k)| ≤ R := by
    have hh := log_sub_bounds hlo (hv k) (hmono (by omega : k ≤ k + 1))
    rw [abs_of_nonneg hh.1]
    simpa only [v, uniformGrid_step] using hh.2
  have htail := transportTail_lipschitz ha hδ hR (fun k => Real.log (v k)) m n N i
    (by omega) hm hn (fun k _ => hdiff k) (fun k _ => hω k)
  have hdc := (transportC_lipschitz ha (hm i) (hn i)).trans
    (mul_le_mul_of_nonneg_left (hdiff i) (by positivity : 0 ≤ (1 + a) / a))
  have hdd := (transportD_lipschitz ha (hm i) (hn i)).trans
    (mul_le_mul_of_nonneg_left (hdiff i) (inv_nonneg.mpr ha.le))
  have hlog : |Real.log x - Real.log (v i)| ≤ R := by
    have hh := log_sub_bounds hlo (hv i) hx.1
    rw [abs_of_nonneg hh.1]
    apply hh.2.trans
    exact div_le_div_of_nonneg_right (by
      have hs' := uniformGrid_step lo step i
      dsimp only [v] at hx ⊢
      linarith [hx.2]) hlo.le
  have hb := binKernel_stability hw hlo ((hv i).trans hx.1)
    (transportC_bounds ha (hn i)).1.le (transportC_bounds ha (hn i)).2
    (show 0 ≤ ((1 + a) / a) * δ by positivity)
    (show 0 ≤ a⁻¹ * δ by positivity) hdc htail hdd hlog
    (σ₀ := σ₀) (σ := σ)
  change |histogramKernel w a σ₀ v m N i x σ - histogramKernel w a σ₀ v n N i x σ| ≤ _
  unfold histogramKernel histogramTail
  apply hb.trans_eq
  dsimp [histogramStabilityConstant, δ, R]
  ring
end OMA.E710
end

-- module OMA.E710.RowQuadrature
section
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem prime_row_bin_mass (L lo hi : ℝ) (j : ℕ) :
    (∑ p ∈ primeInterval (lo * L) (hi * L),
      (Real.log (p : ℝ) / L) * (1 + (j.factorization p : ℝ))) =
      primeBinMass L lo hi + valuationBinMass L lo hi j := by
  unfold primeBinMass valuationBinMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring
set_option maxHeartbeats 4000000 in
noncomputable def primeRowTransportSum (L lo step w a σ₀ : ℝ) (N j : ℕ) (σ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N,
    ∑ p ∈ primeInterval (uniformGrid lo step i * L) (uniformGrid lo step (i + 1) * L),
      ((Real.log (p : ℝ) / L) * (1 + (j.factorization p : ℝ))) *
        histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step j)
          N i ((p : ℝ) / L) σ
set_option maxHeartbeats 4000000 in
noncomputable def primeRowError (L lo step w B : ℝ) (N : ℕ) : ℝ :=
  (kernelOscillationConstant lo w * step) *
    ((∑ i ∈ Finset.range N, primeBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1))) +
      (N : ℝ) * step + 2 * B) +
    ((1 / lo) * (1 / w)) *
      ∑ i ∈ Finset.range N, |primeBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) - step|
set_option maxHeartbeats 4000000 in
theorem prime_row_bin_quadrature {L lo step w a : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step) (hw : 0 < w) (ha : 0 < a)
    (σ₀ σ : ℝ) (N j i : ℕ) :
    |(∑ p ∈ primeInterval (uniformGrid lo step i * L) (uniformGrid lo step (i + 1) * L),
        ((Real.log (p : ℝ) / L) * (1 + (j.factorization p : ℝ))) *
          histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step j) N i ((p : ℝ) / L) σ) -
      ∫ x in uniformGrid lo step i..uniformGrid lo step (i + 1),
        (1 + valuationDensity L lo step j i) *
          histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step j) N i x σ| ≤
      (kernelOscillationConstant lo w * step) *
        (primeBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) + step +
          2 * valuationBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) j) +
      ((1 / lo) * (1 / w)) *
        |primeBinMass L (uniformGrid lo step i) (uniformGrid lo step (i + 1)) - step| := by
  let v := uniformGrid lo step
  let m := valuationDensity L lo step j
  let g := fun x => histogramKernel w a σ₀ v m N i x σ
  have hv (k : ℕ) := uniformGrid_pos hlo hs k
  have hvm := uniformGrid_mono (lo := lo) hs.le
  have hm (k : ℕ) : 0 ≤ m k := valuationDensity_nonneg hL hs j k
  have hlv : lo ≤ v i := by
    dsimp [v, uniformGrid]
    linarith [mul_nonneg hs.le (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hq := finite_bin_quadrature (primeInterval (v i * L) (v (i + 1) * L))
    (fun p : ℕ => (Real.log (p : ℝ) / L) * (1 + (j.factorization p : ℝ)))
    (fun p : ℕ => (p : ℝ) / L) g (v i) (v (i + 1)) (1 + m i)
    (kernelOscillationConstant lo w * step) (hvm (by omega)) (by linarith [hm i])
    (fun p _ => mul_nonneg (div_nonneg (log_nat_nonneg p) hL.le) (by positivity))
    (fun p hp => by
      have hp' := (mem_primeInterval (mul_nonneg (hv (i + 1)).le hL.le)).mp hp
      exact ⟨(le_div_iff₀ hL).mpr hp'.2.1.le, (div_le_iff₀ hL).mpr hp'.2.2⟩)
    ((binKernel_continuousOn _ _ _ _ _ _ _).mono (fun x hx => (hv i).trans_le hx.1))
    (fun x hx => by
      have hd := transportD_bounds ha (hm i)
      have hc := transportC_bounds ha (hm i)
      simpa only [g, histogramKernel, v, uniformGrid_step] using
        binKernel_row_oscillation hlo hlv hx hw hd.1.le hd.2 hc.1.le hc.2)
  rw [prime_row_bin_mass] at hq
  have hmass : (1 + m i) * (v (i + 1) - v i) =
      step + valuationBinMass L (v i) (v (i + 1)) j := by
    rw [add_mul, one_mul, valuationDensity_mass hs j i, uniformGrid_step]
  rw [hmass] at hq
  have hgb := histogramKernel_bound hw ha hlo σ₀ v m N i hlv (hm i) (σ := σ)
  rw [← intervalIntegral.integral_const_mul] at hq
  change |(∑ p ∈ primeInterval (v i * L) (v (i + 1) * L),
      ((Real.log (p : ℝ) / L) * (1 + (j.factorization p : ℝ))) * g ((p : ℝ) / L)) -
    ∫ x in v i..v (i + 1), (1 + m i) * g x| ≤ _ at hq ⊢
  have he : primeBinMass L (v i) (v (i + 1)) + valuationBinMass L (v i) (v (i + 1)) j -
      (step + valuationBinMass L (v i) (v (i + 1)) j) = primeBinMass L (v i) (v (i + 1)) - step := by ring
  rw [he] at hq
  have hgb' := mul_le_mul_of_nonneg_left hgb
    (abs_nonneg (primeBinMass L (v i) (v (i + 1)) - step))
  nlinarith
set_option maxHeartbeats 4000000 in
theorem primeRowTransportSum_ge {L lo step w a B : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step) (hw : 0 < w) (ha : 0 < a)
    (σ₀ σ : ℝ) (N : ℕ) {j : ℕ} (hj : j ≠ 0) (hB : Real.log (j : ℝ) / L ≤ B)
    (hσlo : σ₀ + w ≤ σ)
    (hσhi : σ ≤ σ₀ + histogramTail a (uniformGrid lo step) (valuationDensity L lo step j) N 0 - w) :
    1 - primeRowError L lo step w B N ≤ primeRowTransportSum L lo step w a σ₀ N j σ := by
  let v := uniformGrid lo step
  let m := valuationDensity L lo step j
  let K := kernelOscillationConstant lo w * step
  let C := (1 / lo) * (1 / w)
  have hcap := histogram_row_capacity hw σ₀ σ v m N (uniformGrid_pos hlo hs)
    (uniformGrid_mono hs.le) hσlo hσhi
  have herr : |primeRowTransportSum L lo step w a σ₀ N j σ - 1| ≤
      K * ((∑ i ∈ Finset.range N, primeBinMass L (v i) (v (i + 1))) +
        (N : ℝ) * step + 2 * (∑ i ∈ Finset.range N, valuationBinMass L (v i) (v (i + 1)) j)) +
      C * ∑ i ∈ Finset.range N, |primeBinMass L (v i) (v (i + 1)) - step| := by
    rw [← hcap]
    unfold primeRowTransportSum
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ Finset.range N, (K * (primeBinMass L (v i) (v (i + 1)) + step +
          2 * valuationBinMass L (v i) (v (i + 1)) j) +
          C * |primeBinMass L (v i) (v (i + 1)) - step|) := by
        apply Finset.sum_le_sum
        intro i _
        exact prime_row_bin_quadrature hL hlo hs hw ha σ₀ σ N j i
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmass := (valuation_histogram_mass_bound hL hlo hs hj N).trans hB
  simp only [valuationDensity_mass hs] at hmass
  have hK : 0 ≤ K := mul_nonneg (kernelOscillationConstant_nonneg hlo hw) hs.le
  have hh := mul_le_mul_of_nonneg_left hmass (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK)
  have hlo' := neg_abs_le (primeRowTransportSum L lo step w a σ₀ N j σ - 1)
  dsimp only [primeRowError, K, C, v] at *
  nlinarith
end OMA.E710
end

-- module OMA.E710.UpperLimits
section
open Filter
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem primeRowError_tendsto {lo step : ℝ} (hlo : 0 < lo) (hs : 0 < step)
    (w B : ℝ) (N : ℕ) :
    Tendsto (fun L : ℝ => primeRowError L lo step w B N) atTop
      (𝓝 (2 * kernelOscillationConstant lo w * step * ((N : ℝ) * step + B))) := by
  have hi (i : ℕ) : Tendsto (fun L : ℝ => primeBinMass L (uniformGrid lo step i)
      (uniformGrid lo step (i + 1))) atTop (𝓝 step) := by
    simpa only [uniformGrid_step] using primeBinMass_tendsto (uniformGrid_pos hlo hs i)
      (uniformGrid_mono hs.le (show i ≤ i + 1 by omega))
  have hP := tendsto_finsetSum (Finset.range N) (fun i _ => hi i)
  have hE := tendsto_finsetSum (Finset.range N) (fun i _ => ((hi i).sub_const step).abs)
  simp only [sub_self, abs_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_zero] at hP hE
  have hh := (((hP.add_const ((N : ℝ) * step)).add_const (2 * B)).const_mul
    (kernelOscillationConstant lo w * step)).add (hE.const_mul ((1 / lo) * (1 / w)))
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · rfl
  · ring
set_option maxHeartbeats 4000000 in
theorem log_mul_div_tendsto_zero {v : ℝ} (hv : 0 < v) :
    Tendsto (fun L : ℝ => Real.log (v * L) / L) atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := Real.log v)).div_atTop tendsto_id
  have ht := hh.add log_div_id_tendsto_zero
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [id_eq, Real.log_mul hv.ne' hL.ne', add_div]
set_option maxHeartbeats 4000000 in
theorem upperWindow_div_log_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => upperWindow c n / Real.log n) atTop (𝓝 0) := by
  have hh := (upperWindow_ratio_tendsto hc).mul
    (log_div_id_tendsto_zero.comp log_nat_tendsto_atTop)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [log_log_nat_tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  dsimp only [Function.comp_apply]
  field_simp
set_option maxHeartbeats 4000000 in
theorem endpoint_log_div_log_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (lowerEndpoint c n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hh := (upperWindow_div_log_tendsto_zero hc).const_add 1
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (lowerEndpoint_tendsto_atTop hc).eventually (eventually_gt_atTop 0)] with n hn hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hT0 : (0 : ℝ) < lowerEndpoint c n := by exact_mod_cast hT
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [upperWindow, Real.log_div hT0.ne' hn0.ne']
  field_simp
  ring
set_option maxHeartbeats 4000000 in
noncomputable def upperMultiplier (b : ℝ) (n : ℕ) : ℕ := ⌊b * Real.sqrt (Real.log n)⌋₊
set_option maxHeartbeats 4000000 in
theorem upperMultiplier_ratio_tendsto {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (upperMultiplier b n : ℝ) / Real.sqrt (Real.log n)) atTop (𝓝 b) := by
  simpa only [Function.comp_def, upperMultiplier] using
    (tendsto_nat_floor_mul_div_atTop hb).comp sqrt_log_nat_tendsto_atTop
set_option maxHeartbeats 4000000 in
theorem upperMultiplier_tendsto_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (upperMultiplier b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (sqrt_log_nat_tendsto_atTop.const_mul_atTop hb)
set_option maxHeartbeats 4000000 in
theorem sqrt_log_div_upperMultiplier_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log n) / upperMultiplier b n) atTop (𝓝 (1 / b)) := by
  simpa only [one_div, inv_div] using (upperMultiplier_ratio_tendsto hb.le).inv₀ hb.ne'
end OMA.E710
end

-- module OMA.E710.UpperParameters
section
open Set MeasureTheory
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem log_sharpConstant : Real.log sharpConstant = Real.log 2 / 2 - 1 := by
  rw [sharpConstant, Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (by norm_num), Real.log_exp]
set_option maxHeartbeats 4000000 in
theorem exists_upper_variational_parameters {c : ℝ} (hc : sharpConstant < c) :
    ∃ b a B w : ℝ, 0 < b ∧ b < c / 2 ∧ b ≤ 1 ∧ 0 < a ∧ a < 1 ∧
      1 < B ∧ 0 < w ∧
      a⁻¹ * (B / 2 + Real.log (2 / b ^ 2) / 2 - 3 / 2 +
        Real.sqrt 2 * Real.sqrt (b ^ 2) - b ^ 2 / 4) < Real.log (c / b) - 4 * w := by
  have hc0 := sharpConstant_pos.trans hc
  let δ := Real.log c - Real.log sharpConstant
  have hδ : 0 < δ := sub_pos.mpr (Real.log_lt_log sharpConstant_pos hc)
  let b := min (c / 4) (min (1 / 2) (δ / (4 * Real.sqrt 2)))
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb : 0 < b := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hbc : b ≤ c / 4 := min_le_left _ _
  have hb1 : b ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbd : b ≤ δ / (4 * Real.sqrt 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : Real.sqrt 2 * b ≤ δ / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt 2)).mp hbd
    nlinarith
  let B := 1 + δ / 2
  let w := δ / 16
  let F := B / 2 + Real.log (2 / b ^ 2) / 2 - 3 / 2 +
    Real.sqrt 2 * Real.sqrt (b ^ 2) - b ^ 2 / 4
  let D := Real.log (c / b) - 4 * w
  have hB : 1 < B := by dsimp [B]; linarith
  have hw : 0 < w := by dsimp [w]; positivity
  have hb2 : b ^ 2 ≤ 2 := by nlinarith
  have hb2pos : 0 < b ^ 2 := sq_pos_of_pos hb
  have hF : 0 < F := by
    have hp : 0 ≤ ∫ v in b ^ 2..(2 : ℝ), upperPenalty v :=
      intervalIntegral.integral_nonneg hb2 (fun v hv => upperPenalty_nonneg (hb2pos.trans_le hv.1))
    rw [upperPenalty_integral_to_two hb2pos hb2] at hp
    dsimp [F]
    linarith
  have hlogs : F - Real.log (c / b) = (B - 1) / 2 - δ + Real.sqrt 2 * b - b ^ 2 / 4 := by
    dsimp [F, δ]
    rw [Real.sqrt_sq hb.le, Real.log_div (by norm_num) (pow_ne_zero 2 hb.ne'),
      Real.log_div hc0.ne' hb.ne', Real.log_pow, log_sharpConstant]
    ring
  have hFD : F < D := by
    dsimp [D, B, w] at *
    nlinarith [sq_nonneg b]
  have hD : 0 < D := hF.trans hFD
  let a := (D + F) / (2 * D)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have ha1 : a < 1 := (div_lt_one (by positivity : 0 < 2 * D)).mpr (by linarith)
  have hFa : a⁻¹ * F < D := by
    rw [inv_mul_eq_div]
    apply (div_lt_iff₀ ha).mpr
    dsimp [a]
    field_simp
    nlinarith
  exact ⟨b, a, B, w, hb, by linarith, by linarith, ha, ha1, hB, hw, hFa⟩
set_option maxHeartbeats 4000000 in
theorem histogram_deficit_identity (a : ℝ) (v m : ℕ → ℝ) (N : ℕ) (hv : ∀ i, 0 < v i) :
    (∑ i ∈ Finset.range N, (1 - transportD a (m i)) * Real.log (v (i + 1) / v i)) =
      Real.log (v N) - Real.log (v 0) - histogramTail a v m N 0 := by
  have hlog (i : ℕ) : Real.log (v (i + 1) / v i) = Real.log (v (i + 1)) - Real.log (v i) :=
    Real.log_div (hv _).ne' (hv _).ne'
  simp_rw [hlog, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i : ℕ => Real.log (v i)) N]
  simp only [histogramTail, transportTail_first]
set_option maxHeartbeats 4000000 in
theorem histogram_deficit_bound {a B : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (v m : ℕ → ℝ) (N : ℕ) (hv : ∀ i, 0 < v i) (hm : ∀ i, 0 ≤ m i)
    (hvm : Monotone v) (hlo : v 0 ≤ 2) (hhi : 2 ≤ v N)
    (hbudget : (∑ i ∈ Finset.range N, m i * (v (i + 1) - v i)) ≤ B) :
    Real.log (v N) - Real.log (v 0) - histogramTail a v m N 0 ≤
      a⁻¹ * (B / 2 + Real.log (2 / v 0) / 2 - 3 / 2 +
        Real.sqrt 2 * Real.sqrt (v 0) - v 0 / 4) := by
  rw [← histogram_deficit_identity a v m N hv]
  exact finite_transport_budget a B v m N ha ha1 (fun i _ => hv i)
    (fun i _ => hvm (by omega)) (fun i _ => hm i) hlo hhi hbudget
end OMA.E710
end

-- module OMA.E710.UpperSetup
section
open Filter
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
structure UpperSetup (c : ℝ) where
  b : ℝ
  a : ℝ
  B : ℝ
  w : ℝ
  α : ℝ
  s₀ : ℝ
  step : ℝ
  N : ℕ
  b_pos : 0 < b
  b_small : b < c / 2
  b_le_one : b ≤ 1
  a_pos : 0 < a
  a_lt_one : a < 1
  B_gt_one : 1 < B
  w_pos : 0 < w
  α_gt_one : 1 < α
  s₀_pos : 0 < s₀
  step_pos : 0 < step
  N_pos : 0 < N
  end_eq : uniformGrid (b ^ 2) step N = c / s₀
  end_ge_two : 2 ≤ uniformGrid (b ^ 2) step N
  gap : a⁻¹ * (B / 2 + Real.log (2 / b ^ 2) / 2 - 3 / 2 +
    Real.sqrt 2 * Real.sqrt (b ^ 2) - b ^ 2 / 4) < Real.log (c / b) - 4 * w
  row_margin : 1 < α * (1 - 2 * kernelOscillationConstant (b ^ 2) w * step * ((N : ℝ) * step + B))
  column_margin : α * (a + 2 * kernelOscillationConstant (b ^ 2) w * step * B) + α * (2 * s₀ / c) < 1
set_option maxHeartbeats 4000000 in
theorem exists_upperSetup {c : ℝ} (hc : sharpConstant < c) : Nonempty (UpperSetup c) := by
  obtain ⟨b, a, B, w, hb, hbc, hb1, ha, ha1, hB, hw, hgap⟩ := exists_upper_variational_parameters hc
  have hc0 := sharpConstant_pos.trans hc
  let α := (1 + a) / (2 * a)
  have hα : 1 < α := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hαa : α * a < 1 := by
    dsimp [α]
    have he : (1 + a) / (2 * a) * a = (1 + a) / 2 := by field_simp
    rw [he]
    linarith
  let η := 1 - α * a
  have hη : 0 < η := sub_pos.mpr hαa
  let s₀ := min (c / 4) (η * c / (16 * α))
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hs₀c : s₀ ≤ c / 4 := min_le_left _ _
  have hs₀η : s₀ ≤ η * c / (16 * α) := min_le_right _ _
  have hsmall : α * (2 * s₀ / c) ≤ η / 8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16 * α)).mp hs₀η
    rw [show α * (2 * s₀ / c) = (2 * α * s₀) / c by ring]
    apply (div_le_div_iff₀ hc0 (by norm_num : (0 : ℝ) < 8)).mpr
    nlinarith
  have hcol0 : α * a + α * (2 * s₀ / c) < 1 := by dsimp [η] at hsmall; linarith
  let V := c / s₀
  have hV : 4 ≤ V := (le_div_iff₀ hs₀).mpr (by linarith)
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  let D := V - b ^ 2
  have hD : 0 < D := by dsimp [D]; linarith
  have ht : Tendsto (fun N : ℕ => D / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop D
  have hr := ((ht.const_mul (2 * kernelOscillationConstant (b ^ 2) w)).mul_const (D + B)).const_sub 1
  have hr' := hr.const_mul α
  simp only [mul_zero, zero_mul, sub_zero, mul_one] at hr'
  have hcol := (((ht.const_mul (2 * kernelOscillationConstant (b ^ 2) w)).mul_const B).const_add a).const_mul α
  have hcol' := hcol.add_const (α * (2 * s₀ / c))
  simp only [mul_zero, zero_mul, add_zero] at hcol'
  obtain ⟨N, hN, hrow, hcolumn⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      ((hr'.eventually (eventually_gt_nhds hα)).and
        (hcol'.eventually (eventually_lt_nhds hcol0)))).exists
  let step := D / (N : ℝ)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hstep : 0 < step := div_pos hD hNR
  have he : (N : ℝ) * step = D := by dsimp [step]; field_simp
  refine ⟨⟨b, a, B, w, α, s₀, step, N, hb, hbc, hb1, ha, ha1, hB, hw, hα, hs₀,
    hstep, hN, ?_, ?_, hgap, ?_, ?_⟩⟩
  · dsimp [uniformGrid]
    rw [mul_comm step, he]
    dsimp [D, V]
    ring
  · dsimp [uniformGrid]
    rw [mul_comm step, he]
    dsimp [D]
    linarith
  · rw [he]
    exact hrow
  · exact hcolumn
end OMA.E710
end

-- module OMA.E710.RegularTransport
section
open Set MeasureTheory
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def sourceCoordinate (L S : ℝ) (i : ℕ) : ℝ := Real.log ((i : ℝ) * L / S)
set_option maxHeartbeats 4000000 in
noncomputable def targetCoordinate (S : ℝ) (j : ℕ) : ℝ := Real.log ((j : ℝ) / S)
set_option maxHeartbeats 4000000 in
theorem multiplication_coordinates {L S : ℝ} (hL : 0 < L) (hS : 0 < S)
    {i p : ℕ} (hi : 0 < i) (hp : 0 < p) :
    sourceCoordinate L S i + Real.log ((p : ℝ) / L) = targetCoordinate S (i * p) := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [sourceCoordinate, targetCoordinate, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
set_option maxHeartbeats 4000000 in
noncomputable def regularPrimeWeight (α L S lo step w a σ₀ : ℝ) (N i p : ℕ) : ℝ :=
  α * ∑ k ∈ Finset.range N,
    if p ∈ primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) then
      (Real.log (p : ℝ) / L) * ((i * p).factorization p : ℝ) *
        histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step i)
          N k ((p : ℝ) / L) (sourceCoordinate L S i)
    else 0
set_option maxHeartbeats 4000000 in
theorem regularPrimeWeight_nonneg {α L lo step w a : ℝ}
    (hα : 0 ≤ α) (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step) (ha : 0 < a)
    (S σ₀ : ℝ) (N i p : ℕ) : 0 ≤ regularPrimeWeight α L S lo step w a σ₀ N i p := by
  apply mul_nonneg hα
  apply Finset.sum_nonneg
  intro k _
  split_ifs with hp
  · have hpk := (mem_primeInterval (mul_nonneg (uniformGrid_pos hlo hs (k + 1)).le hL.le)).mp hp
    have hp0 : 0 < (p : ℝ) / L := div_pos (by exact_mod_cast hpk.1.pos) hL
    exact mul_nonneg (mul_nonneg (div_nonneg (log_nat_nonneg _) hL.le) (Nat.cast_nonneg _))
      (histogramKernel_nonneg ha _ _ _ _ hp0 _ (valuationDensity_nonneg hL hs _ _))
  · exact le_rfl
set_option maxHeartbeats 4000000 in
theorem regularPrimeWeight_row {α L lo step w a : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step)
    (S σ₀ : ℝ) (N : ℕ) {i T : ℕ} (hi : 0 < i)
    (hT : uniformGrid lo step N * L ≤ (T : ℝ)) :
    (∑ p ∈ Nat.primesLE T, regularPrimeWeight α L S lo step w a σ₀ N i p) =
      α * primeRowTransportSum L lo step w a σ₀ N i (sourceCoordinate L S i) := by
  unfold regularPrimeWeight primeRowTransportSum
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k + 1 ≤ N := by have := Finset.mem_range.mp hk; omega
  have hsub : primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) ⊆
      Nat.primesLE T := by
    intro p hp
    have hpk := (mem_primeInterval (mul_nonneg (uniformGrid_pos hlo hs (k + 1)).le hL.le)).mp hp
    refine Nat.mem_primesLE.mpr ⟨?_, hpk.1⟩
    have hv := mul_le_mul_of_nonneg_right (uniformGrid_mono (lo := lo) hs.le hkN) hL.le
    exact_mod_cast hpk.2.2.trans (hv.trans hT)
  have hf : (Nat.primesLE T).filter (fun p : ℕ =>
      p ∈ primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L)) =
      primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hp => hsub hp)
  rw [← Finset.sum_filter, hf]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (mem_primeInterval (mul_nonneg (uniformGrid_pos hlo hs (k + 1)).le hL.le)).mp hp
  rw [factorization_mul_prime hi.ne' hprime.1, ite_eq_left rfl, Nat.cast_add, Nat.cast_one]
  ring
set_option maxHeartbeats 4000000 in
theorem regularPrimeWeight_nonzero {α L S lo step w a : ℝ}
    (σ₀ : ℝ) (N i p : ℕ) (h : regularPrimeWeight α L S lo step w a σ₀ N i p ≠ 0) :
    ∃ k ∈ Finset.range N,
      p ∈ primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) ∧
      histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step i)
        N k ((p : ℝ) / L) (sourceCoordinate L S i) ≠ 0 := by
  have hh : (∑ k ∈ Finset.range N,
    if p ∈ primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) then
      (Real.log (p : ℝ) / L) * ((i * p).factorization p : ℝ) *
        histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step i)
          N k ((p : ℝ) / L) (sourceCoordinate L S i) else 0) ≠ 0 := by
    intro hz
    exact h (by simp [regularPrimeWeight, hz])
  obtain ⟨k, hk, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  by_cases hp : p ∈ primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L)
  · refine ⟨k, hk, hp, ?_⟩
    intro hz
    exact hn (by simp [hp, hz])
  · exact False.elim (hn (by simp [hp]))
set_option maxHeartbeats 4000000 in
theorem regularPrimeWeight_log_support {α L S lo step w a : ℝ}
    (hL : 0 < L) (hS : 0 < S) (hlo : 0 < lo) (hs : 0 < step)
    (hw : 0 < w) (ha : 0 < a) (σ₀ : ℝ) (N : ℕ) {i p : ℕ} (hi : 0 < i)
    (h : regularPrimeWeight α L S lo step w a σ₀ N i p ≠ 0) :
    σ₀ + Real.log lo + histogramTail a (uniformGrid lo step) (valuationDensity L lo step i) N 0 - w <
        targetCoordinate S (i * p) ∧
      targetCoordinate S (i * p) < σ₀ + Real.log (uniformGrid lo step N) + w := by
  obtain ⟨k, hk, hp, hn⟩ := regularPrimeWeight_nonzero σ₀ N i p h
  have hpk := (mem_primeInterval (mul_nonneg (uniformGrid_pos hlo hs (k + 1)).le hL.le)).mp hp
  have hx : (p : ℝ) / L ∈ Icc (uniformGrid lo step k) (uniformGrid lo step (k + 1)) :=
    ⟨(le_div_iff₀ hL).mpr hpk.2.1.le, (div_le_iff₀ hL).mpr hpk.2.2⟩
  have ht := histogramKernel_support hw ha σ₀ (uniformGrid lo step) (valuationDensity L lo step i)
    N k (Finset.mem_range.mp hk) (uniformGrid_pos hlo hs) (uniformGrid_mono hs.le)
    (valuationDensity_nonneg hL hs i) hx hn
  simpa only [multiplication_coordinates hL hS hi hpk.1.pos, uniformGrid, Nat.cast_zero, mul_zero, add_zero] using ht
end OMA.E710
end

-- module OMA.E710.RegularColumns
section
open Set
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def perturbedValuationSum (L S lo step w a σ₀ : ℝ) (N j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    ∑ p ∈ primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L),
      if p ∣ j then ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) *
        histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step (j / p))
          N k ((p : ℝ) / L) (sourceCoordinate L S (j / p)) else 0
set_option maxHeartbeats 4000000 in
theorem perturbedValuationSum_le {L S lo step w a : ℝ}
    (hL : 0 < L) (hS : 0 < S) (hlo : 0 < lo) (hs : 0 < step) (hw : 0 < w) (ha : 0 < a)
    (σ₀ : ℝ) (N : ℕ) {j : ℕ} (hj : j ≠ 0)
    (hV : 1 ≤ uniformGrid lo step N * L) :
    perturbedValuationSum L S lo step w a σ₀ N j ≤
      a + (2 * kernelOscillationConstant lo w * step +
        histogramStabilityConstant lo step w a N * (Real.log (uniformGrid lo step N * L) / L / step)) *
          (Real.log (j : ℝ) / L) := by
  let v := uniformGrid lo step
  let C := histogramStabilityConstant lo step w a N
  let E := Real.log (v N * L) / L / step
  let θ := targetCoordinate S j
  have hC : 0 ≤ C := histogramStabilityConstant_nonneg hlo hs hw ha N
  have hE : 0 ≤ E := div_nonneg (div_nonneg (Real.log_nonneg hV) hL.le) hs.le
  have hpoint (k : ℕ) (hk : k < N) (p : ℕ)
      (hp : p ∈ primeInterval (v k * L) (v (k + 1) * L)) :
      (if p ∣ j then ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) *
        histogramKernel w a σ₀ v (valuationDensity L lo step (j / p)) N k ((p : ℝ) / L)
          (sourceCoordinate L S (j / p)) else 0) ≤
        ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) *
          histogramKernel w a σ₀ v (valuationDensity L lo step j) N k ((p : ℝ) / L)
            (θ - Real.log ((p : ℝ) / L)) +
        C * E * ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) := by
    by_cases hd : p ∣ j
    · rw [ite_eq_left hd]
      have hpk := (mem_primeInterval (mul_nonneg (uniformGrid_pos hlo hs (k + 1)).le hL.le)).mp hp
      have hip : 0 < j / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hd) hpk.1.pos
      have hx : (p : ℝ) / L ∈ Icc (v k) (v (k + 1)) :=
        ⟨(le_div_iff₀ hL).mpr hpk.2.1.le, (div_le_iff₀ hL).mpr hpk.2.2⟩
      have hc := histogramKernel_one_prime hL hlo hs hw ha σ₀ (sourceCoordinate L S (j / p))
        N k hk hip.ne' hpk.1 hx
      rw [Nat.div_mul_cancel hd] at hc
      have hc0 := multiplication_coordinates hL hS hip hpk.1.pos
      rw [Nat.div_mul_cancel hd] at hc0
      have hcoord : sourceCoordinate L S (j / p) = θ - Real.log ((p : ℝ) / L) := by
        dsimp [θ]
        linarith
      rw [hcoord] at hc
      have hvN : (p : ℝ) ≤ v N * L := hpk.2.2.trans
        (mul_le_mul_of_nonneg_right (uniformGrid_mono hs.le (by omega : k + 1 ≤ N)) hL.le)
      have hlog : Real.log (p : ℝ) / L / step ≤ E :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast hpk.1.pos) hvN) hL.le) hs.le
      have hc' := hc.trans (mul_le_mul_of_nonneg_left hlog hC)
      have hh := le_abs_self
        (histogramKernel w a σ₀ v (valuationDensity L lo step (j / p)) N k ((p : ℝ) / L)
          (θ - Real.log ((p : ℝ) / L)) -
        histogramKernel w a σ₀ v (valuationDensity L lo step j) N k ((p : ℝ) / L)
          (θ - Real.log ((p : ℝ) / L)))
      have hm : 0 ≤ (j.factorization p : ℝ) * (Real.log (p : ℝ) / L) :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_nat_nonneg _) hL.le)
      have hm' := mul_le_mul_of_nonneg_left (hh.trans hc') hm
      rw [hcoord]
      nlinarith
    · rw [ite_eq_right hd, Nat.factorization_eq_zero_of_not_dvd hd]
      simp
  have hsum : perturbedValuationSum L S lo step w a σ₀ N j ≤
      valuationTransportSum L lo step w a σ₀ N j θ +
        C * E * (∑ k ∈ Finset.range N, valuationBinMass L (v k) (v (k + 1)) j) := by
    unfold perturbedValuationSum valuationTransportSum
    calc
      _ ≤ ∑ k ∈ Finset.range N,
        ∑ p ∈ primeInterval (v k * L) (v (k + 1) * L),
          (((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) *
            histogramKernel w a σ₀ v (valuationDensity L lo step j) N k ((p : ℝ) / L)
              (θ - Real.log ((p : ℝ) / L)) +
            C * E * ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L))) := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro p hp
        exact hpoint k (Finset.mem_range.mp hk) p hp
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, valuationBinMass, v]
  have hmass := valuation_histogram_mass_bound hL hlo hs hj N
  simp only [valuationDensity_mass hs] at hmass
  have hmass' := mul_le_mul_of_nonneg_left hmass (mul_nonneg hC hE)
  have href := valuationTransportSum_le hL hlo hs hw ha σ₀ θ N hj
  dsimp only [v, C, E] at *
  nlinarith
set_option maxHeartbeats 4000000 in
theorem regularPrimeWeight_column {α L lo step w a : ℝ}
    (hL : 0 < L) (hlo : 0 < lo) (hs : 0 < step)
    (S σ₀ : ℝ) (N : ℕ) {j T : ℕ}
    (hT : uniformGrid lo step N * L ≤ (T : ℝ)) :
    (∑ p ∈ Nat.primesLE T, if p ∣ j then regularPrimeWeight α L S lo step w a σ₀ N (j / p) p else 0) =
      α * perturbedValuationSum L S lo step w a σ₀ N j := by
  have hpterm (p : ℕ) :
      (if p ∣ j then regularPrimeWeight α L S lo step w a σ₀ N (j / p) p else 0) =
      α * ∑ k ∈ Finset.range N,
        if p ∈ primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) then
          if p ∣ j then ((j.factorization p : ℝ) * (Real.log (p : ℝ) / L)) *
            histogramKernel w a σ₀ (uniformGrid lo step) (valuationDensity L lo step (j / p))
              N k ((p : ℝ) / L) (sourceCoordinate L S (j / p)) else 0
        else 0 := by
    by_cases hd : p ∣ j
    · simp only [ite_eq_left hd, regularPrimeWeight, Nat.div_mul_cancel hd]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> ring
    · simp [hd]
  simp_rw [hpterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  unfold perturbedValuationSum
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hsub : primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) ⊆ Nat.primesLE T := by
    intro p hp
    have hpk := (mem_primeInterval (mul_nonneg (uniformGrid_pos hlo hs (k + 1)).le hL.le)).mp hp
    have hv := mul_le_mul_of_nonneg_right (uniformGrid_mono (lo := lo) hs.le
      (by have := Finset.mem_range.mp hk; omega : k + 1 ≤ N)) hL.le
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpk.2.2.trans (hv.trans hT), hpk.1⟩
  have hf : (Nat.primesLE T).filter (fun p : ℕ => p ∈ primeInterval
      (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L)) =
      primeInterval (uniformGrid lo step k * L) (uniformGrid lo step (k + 1) * L) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hp => hsub hp)
  rw [← Finset.sum_filter, hf]
end OMA.E710
end

-- module OMA.E710.SetupConsequences
section
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem setup_c_pos {c : ℝ} (u : UpperSetup c) : 0 < c := by
  linarith [u.b_pos, u.b_small]
set_option maxHeartbeats 4000000 in
theorem setup_base_pos {c : ℝ} (u : UpperSetup c) : 0 < u.b ^ 2 := sq_pos_of_pos u.b_pos
set_option maxHeartbeats 4000000 in
theorem setup_tail_lower {c L : ℝ} (u : UpperSetup c) (hL : 0 < L)
    {i : ℕ} (hi : i ≠ 0) (hB : Real.log (i : ℝ) / L ≤ u.B) :
    -Real.log u.s₀ - Real.log u.b + 4 * u.w <
      histogramTail u.a (uniformGrid (u.b ^ 2) u.step)
        (valuationDensity L (u.b ^ 2) u.step i) u.N 0 := by
  have hb2 : u.b ^ 2 ≤ 2 := by nlinarith [u.b_pos, u.b_le_one]
  have hmass := (valuation_histogram_mass_bound hL (setup_base_pos u) u.step_pos hi u.N).trans hB
  have hd := histogram_deficit_bound u.a_pos u.a_lt_one.le
    (uniformGrid (u.b ^ 2) u.step) (valuationDensity L (u.b ^ 2) u.step i) u.N
    (uniformGrid_pos (setup_base_pos u) u.step_pos) (valuationDensity_nonneg hL u.step_pos i)
    (uniformGrid_mono u.step_pos.le) (by simpa [uniformGrid] using hb2) u.end_ge_two hmass
  simp only [uniformGrid, Nat.cast_zero, mul_zero, add_zero] at hd
  have hend : u.b ^ 2 + u.step * u.N = c / u.s₀ := u.end_eq
  rw [hend] at hd
  have hg := hd.trans_lt u.gap
  rw [Real.log_div (setup_c_pos u).ne' u.s₀_pos.ne', Real.log_pow,
    Real.log_div (setup_c_pos u).ne' u.b_pos.ne'] at hg
  norm_num only [Nat.cast_ofNat] at hg
  linarith
set_option maxHeartbeats 4000000 in
theorem setup_regular_support {c L S α : ℝ} (u : UpperSetup c)
    (hL : 0 < L) (hS : 0 < S) {i p : ℕ} (hi : 0 < i)
    (hB : Real.log (i : ℝ) / L ≤ u.B)
    (h : regularPrimeWeight α L S (u.b ^ 2) u.step u.w u.a
      (Real.log u.s₀ - 2 * u.w) u.N i p ≠ 0) :
    Real.log u.b + u.w < targetCoordinate S (i * p) ∧
      targetCoordinate S (i * p) < Real.log c - u.w := by
  have ht := regularPrimeWeight_log_support hL hS (setup_base_pos u) u.step_pos u.w_pos u.a_pos
    (Real.log u.s₀ - 2 * u.w) u.N hi h
  have htail := setup_tail_lower u hL hi.ne' hB
  rw [Real.log_pow, u.end_eq, Real.log_div (setup_c_pos u).ne' u.s₀_pos.ne'] at ht
  norm_num only [Nat.cast_ofNat] at ht
  constructor <;> linarith [ht.1, ht.2]
set_option maxHeartbeats 4000000 in
theorem setup_row_bound {c L S : ℝ} (u : UpperSetup c) (hL : 0 < L)
    {i T : ℕ} (hi : 0 < i) (hB : Real.log (i : ℝ) / L ≤ u.B)
    (hT : uniformGrid (u.b ^ 2) u.step u.N * L ≤ (T : ℝ))
    (hlo : Real.log u.s₀ ≤ sourceCoordinate L S i)
    (hhi : sourceCoordinate L S i ≤ -Real.log u.b + u.w)
    (herr : 1 ≤ u.α * (1 - primeRowError L (u.b ^ 2) u.step u.w u.B u.N)) :
    1 ≤ ∑ p ∈ Nat.primesLE T,
      regularPrimeWeight u.α L S (u.b ^ 2) u.step u.w u.a (Real.log u.s₀ - 2 * u.w) u.N i p := by
  rw [regularPrimeWeight_row hL (setup_base_pos u) u.step_pos S
    (Real.log u.s₀ - 2 * u.w) u.N hi hT]
  have ht := setup_tail_lower u hL hi.ne' hB
  have hh := primeRowTransportSum_ge hL (setup_base_pos u) u.step_pos u.w_pos u.a_pos
    (Real.log u.s₀ - 2 * u.w) (sourceCoordinate L S i) u.N hi.ne' hB
    (by linarith [u.w_pos]) (by linarith)
  exact herr.trans (mul_le_mul_of_nonneg_left hh (zero_lt_one.trans u.α_gt_one).le)
end OMA.E710
end

-- module OMA.E710.PrimeFlow
section
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def primeFlow (P : Finset ℕ) (R : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ p ∈ P, if i * p = j then R i p else 0
set_option maxHeartbeats 4000000 in
theorem primeFlow_nonneg (P : Finset ℕ) (R : ℕ → ℕ → ℝ)
    (hR : ∀ i p, 0 ≤ R i p) (i j : ℕ) : 0 ≤ primeFlow P R i j := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact hR i p
  · exact le_rfl
set_option maxHeartbeats 4000000 in
theorem primeFlow_row_sum (P T : Finset ℕ) (R : ℕ → ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ T, primeFlow P R i j) = ∑ p ∈ P, if i * p ∈ T then R i p else 0 := by
  unfold primeFlow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.sum_ite_eq T (i * p) (fun _ => R i p)
set_option maxHeartbeats 4000000 in
theorem primeFlow_row_complete (P T : Finset ℕ) (R : ℕ → ℕ → ℝ) (i : ℕ)
    (hT : ∀ p ∈ P, R i p ≠ 0 → i * p ∈ T) :
    (∑ j ∈ T, primeFlow P R i j) = ∑ p ∈ P, R i p := by
  rw [primeFlow_row_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : R i p = 0
  · simp [h]
  · simp [hT p hp h]
set_option maxHeartbeats 4000000 in
theorem primeFlow_column_le (P S : Finset ℕ) (R : ℕ → ℕ → ℝ)
    (hP : ∀ p ∈ P, 0 < p) (hR : ∀ i p, 0 ≤ R i p) (j : ℕ) :
    (∑ i ∈ S, primeFlow P R i j) ≤ ∑ p ∈ P, R (j / p) p := by
  unfold primeFlow
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p hp
  calc
    _ ≤ ∑ i ∈ S, if i = j / p then R (j / p) p else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i * p = j
      · have he : i = j / p := by rw [← hi, Nat.mul_div_cancel i (hP p hp)]
        rw [ite_eq_left hi, ite_eq_left he, he]
      · rw [ite_eq_right hi]
        split_ifs
        · exact hR _ _
        · rfl
    _ = if j / p ∈ S then R (j / p) p else 0 := Finset.sum_ite_eq' S (j / p) (fun _ => R (j / p) p)
    _ ≤ R (j / p) p := by
      split_ifs
      · exact le_rfl
      · exact hR _ _
set_option maxHeartbeats 4000000 in
theorem primeFlow_vanishes_unless_dvd (P : Finset ℕ) (R : ℕ → ℕ → ℝ) {i j : ℕ}
    (hij : ¬ i ∣ j) : primeFlow P R i j = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  apply ite_eq_right
  intro h
  exact hij ⟨p, h.symm⟩
set_option maxHeartbeats 4000000 in
theorem primeFlow_column_le_dvd (P S : Finset ℕ) (R : ℕ → ℕ → ℝ)
    (hP : ∀ p ∈ P, 0 < p) (hR : ∀ i p, 0 ≤ R i p) (j : ℕ) :
    (∑ i ∈ S, primeFlow P R i j) ≤
      ∑ p ∈ P, if p ∣ j then R (j / p) p else 0 := by
  unfold primeFlow
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hdiv : p ∣ j
  · rw [ite_eq_left hdiv]
    have hh := primeFlow_column_le ({p} : Finset ℕ) S R
      (by simpa using hP p hp) hR j
    simpa only [primeFlow, Finset.sum_singleton] using hh
  · rw [ite_eq_right hdiv]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    intro he
    exact hdiv ⟨i, by rw [Nat.mul_comm]; exact he.symm⟩
end OMA.E710
end

-- module OMA.E710.TinyTransport
section
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def tinyPrimeWeight (α : ℝ) (T i p : ℕ) : ℝ :=
  if p ∈ primeInterval ((T : ℝ) / (2 * i)) ((T : ℝ) / i) then
    α * (2 * i / T) * Real.log (p : ℝ) * ((i * p).factorization p : ℝ)
  else 0
set_option maxHeartbeats 4000000 in
noncomputable def tinyCutWeight (α : ℝ) (T : ℕ) (I : ℝ) (i p : ℕ) : ℝ :=
  if (i : ℝ) ≤ I then tinyPrimeWeight α T i p else 0
set_option maxHeartbeats 4000000 in
theorem tinyPrimeWeight_nonneg {α : ℝ} (hα : 0 ≤ α) (T i p : ℕ) :
    0 ≤ tinyPrimeWeight α T i p := by
  unfold tinyPrimeWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg hα (by positivity)) (log_nat_nonneg _)) (Nat.cast_nonneg _)
  · exact le_rfl
set_option maxHeartbeats 4000000 in
theorem tinyCutWeight_nonneg {α : ℝ} (hα : 0 ≤ α) (T : ℕ) (I : ℝ) (i p : ℕ) :
    0 ≤ tinyCutWeight α T I i p := by
  unfold tinyCutWeight
  split_ifs
  · exact tinyPrimeWeight_nonneg hα _ _ _
  · exact le_rfl
set_option maxHeartbeats 4000000 in
theorem tinyPrimeWeight_support {α : ℝ} {T i p : ℕ} (hi : 0 < i) (hT : 0 < T)
    (hw : tinyPrimeWeight α T i p ≠ 0) : (T : ℝ) / 2 < (i * p : ℕ) ∧ i * p ≤ T := by
  have him : (0 : ℝ) < i := by exact_mod_cast hi
  have hTm : (0 : ℝ) < T := by exact_mod_cast hT
  have hp : p ∈ primeInterval ((T : ℝ) / (2 * i)) ((T : ℝ) / i) := by
    by_contra hc
    exact hw (by simp [tinyPrimeWeight, hc])
  have hh := (mem_primeInterval (div_nonneg hTm.le him.le)).mp hp
  have hlow := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) * i)).mp hh.2.1
  have hhigh := (le_div_iff₀ him).mp hh.2.2
  constructor
  · push_cast
    nlinarith
  · have hh : p * i ≤ T := by exact_mod_cast hhigh
    simpa only [Nat.mul_comm] using hh
set_option maxHeartbeats 4000000 in
theorem tinyPrimeWeight_le {α I : ℝ} (hα : 0 ≤ α) {T i p j : ℕ}
    (hT : 0 < T) (hi : (i : ℝ) ≤ I) (hj : i * p = j) :
    tinyPrimeWeight α T i p ≤ α * (2 * I / T) * Real.log (p : ℝ) * (j.factorization p : ℝ) := by
  have hTm : (0 : ℝ) < T := by exact_mod_cast hT
  have hI : 0 ≤ I := (Nat.cast_nonneg i).trans hi
  unfold tinyPrimeWeight
  split_ifs
  · rw [hj]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hTm.le) hα
  · exact mul_nonneg (mul_nonneg (mul_nonneg hα (by positivity)) (log_nat_nonneg _)) (Nat.cast_nonneg _)
set_option maxHeartbeats 4000000 in
theorem tinyCutWeight_column_le {α I : ℝ} (hα : 0 ≤ α) (hI : 0 ≤ I)
    {T j : ℕ} (hT : 0 < T) (hj : j ≠ 0) :
    (∑ p ∈ Nat.primesLE T, if p ∣ j then tinyCutWeight α T I (j / p) p else 0) ≤
      α * (2 * I / T) * Real.log (j : ℝ) := by
  have hTm : (0 : ℝ) < T := by exact_mod_cast hT
  calc
    _ ≤ ∑ p ∈ Nat.primesLE T,
        α * (2 * I / T) * ((j.factorization p : ℝ) * Real.log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hpj : p ∣ j
      · rw [ite_eq_left hpj]
        unfold tinyCutWeight
        split_ifs with hi
        · have hh := tinyPrimeWeight_le hα hT hi (Nat.div_mul_cancel hpj)
          convert hh using 1
          all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
          ring
        · exact mul_nonneg (mul_nonneg hα (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _))
      · rw [ite_eq_right hpj]
        exact mul_nonneg (mul_nonneg hα (by positivity))
          (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _))
    _ = α * (2 * I / T) * (∑ p ∈ Nat.primesLE T, (j.factorization p : ℝ) * Real.log (p : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (valuation_log_mass_le hj _) (by positivity)
set_option maxHeartbeats 4000000 in
theorem tinyPrimeWeight_row_lower {α : ℝ} (hα : 0 ≤ α) {T i : ℕ}
    (hT : 0 < T) (hi : 0 < i) :
    α * (2 * i / T) * (Chebyshev.theta ((T : ℝ) / i) - Chebyshev.theta ((T : ℝ) / (2 * i))) ≤
      ∑ p ∈ Nat.primesLE T, tinyPrimeWeight α T i p := by
  have hTm : (0 : ℝ) < T := by exact_mod_cast hT
  have him : (0 : ℝ) < i := by exact_mod_cast hi
  let A := (T : ℝ) / (2 * i)
  let B := (T : ℝ) / i
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ≤ B := by dsimp [A, B]; apply div_le_div_of_nonneg_left hTm.le him; linarith
  have hsub : primeInterval A B ⊆ Nat.primesLE T := by
    intro p hp
    have hh := (mem_primeInterval (hA.trans hAB)).mp hp
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, hh.1⟩
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hBT : B ≤ (T : ℝ) := (div_le_self hTm.le hi1)
    exact_mod_cast hh.2.2.trans hBT
  have hsum : (∑ p ∈ Nat.primesLE T, tinyPrimeWeight α T i p) =
      ∑ p ∈ primeInterval A B,
        α * (2 * i / T) * Real.log (p : ℝ) * ((i * p).factorization p : ℝ) := by
    have hf : (Nat.primesLE T).filter (fun p : ℕ => p ∈ primeInterval A B) = primeInterval A B := by
      ext p
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hp => hsub hp)
    rw [← hf, Finset.sum_filter]
    rfl
  rw [hsum, ← primeInterval_log_sum hA hAB, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := ((mem_primeInterval (hA.trans hAB)).mp hp).1
  have hf : (1 : ℝ) ≤ ((i * p).factorization p : ℝ) := by
    rw [factorization_mul_prime hi.ne' hprime]
    simp
  have hc : 0 ≤ α * (2 * i / T) * Real.log (p : ℝ) :=
    mul_nonneg (mul_nonneg hα (by positivity)) (log_nat_nonneg _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hc
end OMA.E710
end

-- module OMA.E710.UpperAllocation
section
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem endpoint_matching_of_weights (n T : ℕ) (hnT : n ≤ T) (w : ℕ → ℕ → ℝ)
    (hpos : ∀ i j, 0 ≤ w i j)
    (hdiv : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Ioc n T, ¬ i ∣ j → w i j = 0)
    (hrow : ∀ i ∈ Finset.Icc 1 n, 1 ≤ ∑ j ∈ Finset.Ioc n T, w i j)
    (hcol : ∀ j ∈ Finset.Ioc n T, (∑ i ∈ Finset.Icc 1 n, w i j) ≤ 1) :
    HasEndpointMatching n T := by
  apply (endpoint_iff_length hnT).mpr
  let W := fun i : Fin n => fun j : ℕ => if j ∈ Finset.Ioc n T then w (i.val + 1) j else 0
  apply hasMatching_of_fractional_weights n (T - n + 1) W
  · intro i j
    dsimp [W]
    split_ifs
    · exact hpos _ _
    · exact le_rfl
  · intro i
    have hi : i.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
    have he : Finset.Ioo n (n + (T - n + 1)) = Finset.Ioc n T := by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_Ioc]
      omega
    rw [neighbors, he, Finset.sum_filter]
    apply (hrow _ hi).trans_eq
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [W]
    by_cases hd : (i.val + 1) ∣ j
    · simp [hd, hj]
    · simp [hd, hdiv _ hi _ hj hd]
  · intro j
    by_cases hj : j ∈ Finset.Ioc n T
    · simp only [W, ite_eq_left hj]
      rw [sum_fin_successors (fun i => w i j) n]
      exact hcol j hj
    · simp only [W, ite_eq_right hj, Finset.sum_const_zero]
      norm_num
set_option maxHeartbeats 4000000 in
noncomputable def splitPrimeWeight (n q : ℕ) (P : Finset ℕ) (R : ℕ → ℕ → ℝ)
    (i j : ℕ) : ℝ :=
  if i ≤ n / q then primeFlow P R i j else if i * q = j then 1 else 0
set_option maxHeartbeats 4000000 in
theorem endpoint_matching_of_split_primes (n q T : ℕ) (hq : 0 < q) (hqT : n * q ≤ T)
    (P : Finset ℕ) (R : ℕ → ℕ → ℝ) (hP : ∀ p ∈ P, 0 < p)
    (hR : ∀ i p, 0 ≤ R i p)
    (hrow : ∀ i, 1 ≤ i → i ≤ n / q → 1 ≤ ∑ p ∈ P, R i p)
    (hsupport : ∀ i, 1 ≤ i → i ≤ n / q → ∀ p ∈ P, R i p ≠ 0 → n * q < i * p ∧ i * p ≤ T)
    (hcol : ∀ j, n * q < j → j ≤ T → (∑ p ∈ P, if p ∣ j then R (j / p) p else 0) ≤ 1) :
    HasEndpointMatching n T := by
  have hnq : n ≤ n * q := by nlinarith [Nat.mul_le_mul_left n hq]
  apply endpoint_matching_of_weights n T (hnq.trans hqT) (splitPrimeWeight n q P R)
  · intro i j
    unfold splitPrimeWeight
    split_ifs
    · exact primeFlow_nonneg P R hR _ _
    · norm_num
    · exact le_rfl
  · intro i hi j _ hnd
    unfold splitPrimeWeight
    split_ifs with hik he
    · exact primeFlow_vanishes_unless_dvd P R hnd
    · exact False.elim (hnd ⟨q, he.symm⟩)
    · rfl
  · intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    by_cases hik : i ≤ n / q
    · have he : (∑ j ∈ Finset.Ioc n T, splitPrimeWeight n q P R i j) = ∑ p ∈ P, R i p := by
        simp only [splitPrimeWeight, ite_eq_left hik]
        apply primeFlow_row_complete
        intro p hp hRp
        have hh := hsupport i hi1 hik p hp hRp
        exact Finset.mem_Ioc.mpr ⟨hnq.trans_lt hh.1, hh.2⟩
      rw [he]
      exact hrow i hi1 hik
    · have hj : i * q ∈ Finset.Ioc n T := Finset.mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul hq).mp (by omega), (Nat.mul_le_mul_right q hin).trans hqT⟩
      simp only [splitPrimeWeight, ite_eq_right hik, Finset.sum_ite_eq, ite_eq_left hj, le_refl]
  · intro j hj
    by_cases hjq : n * q < j
    · calc
        _ ≤ ∑ i ∈ Finset.Icc 1 n, primeFlow P R i j := by
          apply Finset.sum_le_sum
          intro i hi
          unfold splitPrimeWeight
          split_ifs with hik he
          · exact le_rfl
          · have hin := (Finset.mem_Icc.mp hi).2
            have hle := Nat.mul_le_mul_right q hin
            omega
          · exact primeFlow_nonneg P R hR _ _
        _ ≤ ∑ p ∈ P, if p ∣ j then R (j / p) p else 0 := primeFlow_column_le_dvd P _ R hP hR j
        _ ≤ 1 := hcol j hjq (Finset.mem_Ioc.mp hj).2
    · calc
        _ ≤ ∑ i ∈ Finset.Icc 1 n, primeFlow {q} (fun _ _ => 1) i j := by
          apply Finset.sum_le_sum
          intro i hi
          unfold splitPrimeWeight
          by_cases hik : i ≤ n / q
          · rw [ite_eq_left hik]
            have hz : primeFlow P R i j = 0 := by
              apply Finset.sum_eq_zero
              intro p hp
              by_cases he : i * p = j
              · have hr : R i p = 0 := by
                  by_contra hh
                  have ht := (hsupport i (Finset.mem_Icc.mp hi).1 hik p hp hh).1
                  omega
                simp [he, hr]
              · simp [he]
            rw [hz]
            exact primeFlow_nonneg _ _ (by intros; norm_num) _ _
          · rw [ite_eq_right hik]
            simp only [primeFlow, Finset.sum_singleton, le_refl]
        _ ≤ ∑ p ∈ ({q} : Finset ℕ), (1 : ℝ) :=
          primeFlow_column_le _ _ _ (by simpa using hq) (by intros; norm_num) j
        _ = 1 := by simp
end OMA.E710
end

-- module OMA.E710.UpperMatching
section
open scoped BigOperators Classical
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def combinedPrimeWeight {c : ℝ} (u : UpperSetup c)
    (L S I : ℝ) (T i p : ℕ) : ℝ :=
  tinyCutWeight u.α T I i p +
    if I < (i : ℝ) then regularPrimeWeight u.α L S (u.b ^ 2) u.step u.w u.a
      (Real.log u.s₀ - 2 * u.w) u.N i p else 0
set_option maxHeartbeats 4000000 in
theorem combinedPrimeWeight_nonneg {c : ℝ} (u : UpperSetup c) {L : ℝ} (hL : 0 < L)
    (S I : ℝ) (T i p : ℕ) : 0 ≤ combinedPrimeWeight u L S I T i p := by
  apply add_nonneg (tinyCutWeight_nonneg (zero_lt_one.trans u.α_gt_one).le _ _ _ _)
  split_ifs
  · exact regularPrimeWeight_nonneg (zero_lt_one.trans u.α_gt_one).le hL (setup_base_pos u)
      u.step_pos u.a_pos S _ _ _ _
  · exact le_rfl
set_option maxHeartbeats 4000000 in
theorem upper_matching_of_numerical_conditions {c L S I : ℝ} (u : UpperSetup c)
    (n q T : ℕ) (hn : 0 < n) (hq : 0 < q) (hT : 0 < T)
    (hL : 0 < L) (hS : 0 < S) (hI : 0 ≤ I)
    (hprime : uniformGrid (u.b ^ 2) u.step u.N * L ≤ (T : ℝ))
    (hV : 1 ≤ uniformGrid (u.b ^ 2) u.step u.N * L)
    (hbudget : Real.log (T : ℝ) / L ≤ u.B)
    (hhalf : 2 * (n * q) < T)
    (hlower : ((n * q : ℕ) : ℝ) / S ≤ u.b)
    (hupper : Real.log c - u.w ≤ targetCoordinate S T)
    (hsource : ∀ i, 1 ≤ i → i ≤ n / q → Real.log (i : ℝ) / L ≤ u.B)
    (hcoord : ∀ i, 1 ≤ i → i ≤ n / q → I < (i : ℝ) →
      Real.log u.s₀ ≤ sourceCoordinate L S i ∧ sourceCoordinate L S i ≤ -Real.log u.b + u.w)
    (hrow : 1 ≤ u.α * (1 - primeRowError L (u.b ^ 2) u.step u.w u.B u.N))
    (htiny : ∀ i, 1 ≤ i → i ≤ n / q → 1 ≤ ∑ p ∈ Nat.primesLE T, tinyPrimeWeight u.α T i p)
    (hcolumn : u.α * (u.a + (2 * kernelOscillationConstant (u.b ^ 2) u.w * u.step +
      histogramStabilityConstant (u.b ^ 2) u.step u.w u.a u.N *
        (Real.log (uniformGrid (u.b ^ 2) u.step u.N * L) / L / u.step)) * u.B) +
      u.α * (2 * I / T) * Real.log (T : ℝ) ≤ 1) : HasEndpointMatching n T := by
  let R := combinedPrimeWeight u L S I T
  have hα : 0 ≤ u.α := (zero_lt_one.trans u.α_gt_one).le
  have hTm : (0 : ℝ) < T := by exact_mod_cast hT
  have hnq : (0 : ℝ) < (n * q : ℕ) := by exact_mod_cast Nat.mul_pos hn hq
  apply endpoint_matching_of_split_primes n q T hq (by omega) (Nat.primesLE T) R
    (fun p hp => (Nat.prime_of_mem_primesLE hp).pos) (combinedPrimeWeight_nonneg u hL S I T)
  · intro i hi hik
    by_cases hsmall : (i : ℝ) ≤ I
    · have hnonsmall : ¬I < (i : ℝ) := not_lt.mpr hsmall
      simpa only [R, combinedPrimeWeight, tinyCutWeight, ite_eq_left hsmall,
        ite_eq_right hnonsmall, add_zero] using htiny i hi hik
    · have hlarge : I < (i : ℝ) := lt_of_not_ge hsmall
      have hh := setup_row_bound u hL (by omega) (hsource i hi hik)
        hprime (hcoord i hi hik hlarge).1 (hcoord i hi hik hlarge).2 hrow
      simpa only [R, combinedPrimeWeight, tinyCutWeight, ite_eq_right hsmall,
        ite_eq_left hlarge, zero_add] using hh
  · intro i hi hik p hp hnonzero
    have hi0 : 0 < i := by omega
    have hp0 := (Nat.prime_of_mem_primesLE hp).pos
    by_cases hz : tinyCutWeight u.α T I i p = 0
    · have hreg : regularPrimeWeight u.α L S (u.b ^ 2) u.step u.w u.a
          (Real.log u.s₀ - 2 * u.w) u.N i p ≠ 0 := by
        intro he
        exact hnonzero (by simp [R, combinedPrimeWeight, hz, he])
      have hh := setup_regular_support u hL hS hi0 (hsource i hi hik) hreg
      have hip : (0 : ℝ) < (i * p : ℕ) := by exact_mod_cast Nat.mul_pos hi0 hp0
      have hlo : Real.log (((n * q : ℕ) : ℝ) / S) < targetCoordinate S (i * p) := by
        have hlog := Real.log_le_log (div_pos hnq hS) hlower
        linarith [u.w_pos]
      have hhi : targetCoordinate S (i * p) < Real.log ((T : ℝ) / S) := hh.2.trans_le hupper
      have hlo' := (Real.log_lt_log_iff (div_pos hnq hS) (div_pos hip hS)).mp hlo
      have hhi' := (Real.log_lt_log_iff (div_pos hip hS) (div_pos hTm hS)).mp hhi
      constructor
      · exact_mod_cast (div_lt_div_iff_of_pos_right hS).mp hlo'
      · have hr : ((i * p : ℕ) : ℝ) < T := (div_lt_div_iff_of_pos_right hS).mp hhi'
        exact_mod_cast hr.le
    · have htiny' : tinyPrimeWeight u.α T i p ≠ 0 := by
        intro he
        exact hz (by simp [tinyCutWeight, he])
      have hh := tinyPrimeWeight_support hi0 hT htiny'
      have hhalfR : (2 : ℝ) * (n * q : ℕ) < T := by exact_mod_cast hhalf
      refine ⟨?_, hh.2⟩
      have hl : ((n * q : ℕ) : ℝ) < (i * p : ℕ) := by linarith [hh.1]
      exact_mod_cast hl
  · intro j hjq hjT
    have hj : j ≠ 0 := by omega
    have hlogj : Real.log (j : ℝ) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hj)) (by exact_mod_cast hjT)
    have hlogB : Real.log (j : ℝ) / L ≤ u.B := by
      exact (div_le_div_of_nonneg_right hlogj hL.le).trans hbudget
    have hreg := perturbedValuationSum_le hL hS (setup_base_pos u) u.step_pos u.w_pos u.a_pos
      (Real.log u.s₀ - 2 * u.w) u.N hj hV
    have hE : 0 ≤ Real.log (uniformGrid (u.b ^ 2) u.step u.N * L) / L / u.step :=
      div_nonneg (div_nonneg (Real.log_nonneg hV) hL.le) u.step_pos.le
    have hC : 0 ≤ 2 * kernelOscillationConstant (u.b ^ 2) u.w * u.step +
        histogramStabilityConstant (u.b ^ 2) u.step u.w u.a u.N *
          (Real.log (uniformGrid (u.b ^ 2) u.step u.N * L) / L / u.step) := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (kernelOscillationConstant_nonneg (setup_base_pos u) u.w_pos)) u.step_pos.le)
        (mul_nonneg (histogramStabilityConstant_nonneg (setup_base_pos u) u.step_pos u.w_pos u.a_pos u.N) hE)
    have hreg' : (∑ p ∈ Nat.primesLE T, if p ∣ j then
        regularPrimeWeight u.α L S (u.b ^ 2) u.step u.w u.a (Real.log u.s₀ - 2 * u.w) u.N (j / p) p else 0) ≤
        u.α * (u.a + (2 * kernelOscillationConstant (u.b ^ 2) u.w * u.step +
          histogramStabilityConstant (u.b ^ 2) u.step u.w u.a u.N *
            (Real.log (uniformGrid (u.b ^ 2) u.step u.N * L) / L / u.step)) * u.B) := by
      rw [regularPrimeWeight_column hL (setup_base_pos u) u.step_pos S _ u.N hprime]
      apply mul_le_mul_of_nonneg_left _ hα
      exact hreg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogB hC))
    have htiny' := tinyCutWeight_column_le hα hI hT hj
    have htiny'' := htiny'.trans (mul_le_mul_of_nonneg_left hlogj
      (mul_nonneg hα (div_nonneg (mul_nonneg (by norm_num) hI) hTm.le)))
    have hsum : (∑ p ∈ Nat.primesLE T, if p ∣ j then R (j / p) p else 0) ≤
        (∑ p ∈ Nat.primesLE T, if p ∣ j then tinyCutWeight u.α T I (j / p) p else 0) +
        (∑ p ∈ Nat.primesLE T, if p ∣ j then regularPrimeWeight u.α L S (u.b ^ 2) u.step u.w u.a
          (Real.log u.s₀ - 2 * u.w) u.N (j / p) p else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      by_cases hpj : p ∣ j
      · simp only [ite_eq_left hpj, R, combinedPrimeWeight]
        split_ifs
        · exact le_rfl
        · have hr := regularPrimeWeight_nonneg (w := u.w) hα hL (setup_base_pos u) u.step_pos u.a_pos S
            (Real.log u.s₀ - 2 * u.w) u.N (j / p) p
          linarith
      · simp only [ite_eq_right hpj, zero_add, le_refl]
    exact hsum.trans ((add_le_add htiny'' hreg').trans (by linarith [hcolumn]))
end OMA.E710
end

-- module OMA.E710.TinyAsymptotics
section
open Filter
open scoped Topology BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem dyadic_prime_transport_tendsto (α : ℝ) :
    Tendsto (fun X : ℝ => α * (2 / X) * (Chebyshev.theta X - Chebyshev.theta (X / 2)))
      atTop (𝓝 α) := by
  have hh := (prime_bin_theta_tendsto (a := (1 / 2 : ℝ)) (b := 1)
    (by norm_num) (by norm_num)).const_mul (2 * α)
  norm_num only [one_mul, one_sub_div, mul_one, div_self (by norm_num : (2 : ℝ) ≠ 0)] at hh
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · funext X
    rw [show (1 / 2 : ℝ) * X = X / 2 by ring]
    ring
  · ring
set_option maxHeartbeats 4000000 in
theorem lowerEndpoint_mul_multiplier_div_nat_atTop {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (lowerEndpoint c n : ℝ) * upperMultiplier b n / n) atTop atTop := by
  have hh := (lowerEndpoint_div_nat_tendsto hc).atTop_mul_atTop₀
    (tendsto_natCast_atTop_atTop.comp (upperMultiplier_tendsto_atTop hb))
  apply hh.congr
  intro n
  dsimp only [Function.comp_apply]
  ring
set_option maxHeartbeats 4000000 in
theorem tiny_rows_eventually {c b α : ℝ} (hc : 0 < c) (hb : 0 < b) (hα : 1 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 1 ≤ i → i ≤ n / upperMultiplier b n →
      1 ≤ ∑ p ∈ Nat.primesLE (lowerEndpoint c n), tinyPrimeWeight α (lowerEndpoint c n) i p := by
  have htheta := (dyadic_prime_transport_tendsto α).eventually (eventually_gt_nhds hα)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp htheta
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (lowerEndpoint_tendsto_atTop hc).eventually (eventually_gt_atTop 0),
    (upperMultiplier_tendsto_atTop hb).eventually (eventually_gt_atTop 0),
    (lowerEndpoint_mul_multiplier_div_nat_atTop hc hb).eventually (eventually_ge_atTop X₀)]
    with n hn hT hq hX i hi hik
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hTR : (0 : ℝ) < lowerEndpoint c n := by exact_mod_cast hT
  have himul : (i : ℝ) * upperMultiplier b n ≤ n := by
    exact_mod_cast (Nat.le_div_iff_mul_le hq).mp hik
  have hXi : X₀ ≤ (lowerEndpoint c n : ℝ) / i := by
    apply hX.trans
    apply (div_le_div_iff₀ hnR hiR).mpr
    nlinarith [mul_le_mul_of_nonneg_left himul hTR.le]
  have hh := (hX₀ _ hXi).le
  have harg : ((lowerEndpoint c n : ℝ) / i) / 2 = (lowerEndpoint c n : ℝ) / (2 * i) := by ring
  rw [harg] at hh
  have hcoeff : α * (2 / ((lowerEndpoint c n : ℝ) / i)) = α * (2 * i / lowerEndpoint c n) := by
    field_simp
  rw [hcoeff] at hh
  exact hh.trans (tinyPrimeWeight_row_lower (zero_lt_one.trans hα).le hT (by omega))
end OMA.E710
end

-- module OMA.E710.UpperElementary
section
open Filter
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem source_log_budget {n i : ℕ} (hn : 2 ≤ n) (hi : 0 < i) (hin : i ≤ n) :
    Real.log (i : ℝ) / Real.log n ≤ 1 := by
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply (div_le_one hL).mpr
  exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hin)
set_option maxHeartbeats 4000000 in
theorem multiplier_target_lower {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    ((n * upperMultiplier b n : ℕ) : ℝ) / scale n ≤ b := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hsq : 0 ≤ Real.sqrt (Real.log n) := Real.sqrt_nonneg _
  have hq : (upperMultiplier b n : ℝ) ≤ b * Real.sqrt (Real.log n) :=
    Nat.floor_le (mul_nonneg hb.le hsq)
  apply (div_le_iff₀ (scale_pos hn)).mpr
  rw [Nat.cast_mul]
  have hh := mul_le_mul_of_nonneg_left hq hn0
  dsimp [scale]
  nlinarith
set_option maxHeartbeats 4000000 in
theorem source_coordinate_upper {n q i : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (hik : i ≤ n / q) :
    (i : ℝ) * Real.log n / scale n ≤ Real.sqrt (Real.log n) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hiq : (i : ℝ) * q ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le hq).mp hik
  apply (div_le_div_iff₀ (scale_pos hn) hqR).mpr
  calc
    _ = ((i : ℝ) * q) * Real.log n := by ring
    _ ≤ (n : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hiq hL.le
    _ = _ := by
      unfold scale
      nlinarith [Real.sq_sqrt hL.le]
set_option maxHeartbeats 4000000 in
theorem source_coordinates_on_cut {n q i : ℕ} {b s₀ w : ℝ}
    (hn : 2 ≤ n) (hq : 0 < q) (hi : 0 < i) (hik : i ≤ n / q)
    (hb : 0 < b) (hs₀ : 0 < s₀)
    (hmax : Real.sqrt (Real.log n) / q ≤ Real.exp w / b)
    (hcut : s₀ * scale n / Real.log n < (i : ℝ)) :
    Real.log s₀ ≤ sourceCoordinate (Real.log n) (scale n) i ∧
      sourceCoordinate (Real.log n) (scale n) i ≤ -Real.log b + w := by
  have hS := scale_pos hn
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hratio : 0 < (i : ℝ) * Real.log n / scale n := by positivity
  constructor
  · apply Real.log_le_log hs₀
    apply (le_div_iff₀ hS).mpr
    have hc := (div_lt_iff₀ hL).mp hcut
    linarith
  · have hh := Real.log_le_log hratio ((source_coordinate_upper hn hq hik).trans hmax)
    rw [Real.log_div (Real.exp_pos _).ne' hb.ne', Real.log_exp] at hh
    dsimp [sourceCoordinate]
    linarith
set_option maxHeartbeats 4000000 in
theorem source_coordinate_ceiling_eventually {b w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (Real.log n) / upperMultiplier b n ≤ Real.exp w / b := by
  have hlim : 1 / b < Real.exp w / b :=
    (div_lt_div_iff_of_pos_right hb).mpr (Real.one_lt_exp_iff.mpr hw)
  exact ((sqrt_log_div_upperMultiplier_tendsto hb).eventually (eventually_lt_nhds hlim)).mono
    (fun _ h => h.le)
set_option maxHeartbeats 4000000 in
theorem prime_cover_eventually {c V : ℝ} (hc : 0 < c) (hV : 0 ≤ V) :
    ∀ᶠ n : ℕ in atTop, V * Real.log n ≤ (lowerEndpoint c n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (lowerEndpoint_div_nat_tendsto hc).eventually (eventually_ge_atTop V)] with n hn hratio
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log (n : ℝ) ≤ n := by
    have hh := Real.log_le_sub_one_of_pos hnR
    linarith
  exact (mul_le_mul_of_nonneg_left hlog hV).trans ((le_div_iff₀ hnR).mp hratio)
set_option maxHeartbeats 4000000 in
theorem multiplier_half_eventually {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hbc : b < c / 2) :
    ∀ᶠ n : ℕ in atTop, 2 * (n * upperMultiplier b n) < lowerEndpoint c n := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (lowerEndpoint_ratio_tendsto hc.le).eventually (eventually_gt_nhds (by linarith : 2 * b < c))]
    with n hn hratio
  have hq := multiplier_target_lower hb hn
  have hS := scale_pos hn
  have hq' := (div_le_iff₀ hS).mp hq
  have hT := (lt_div_iff₀ hS).mp hratio
  have hh : (2 : ℝ) * (n * upperMultiplier b n : ℕ) < lowerEndpoint c n := by linarith
  exact_mod_cast hh
end OMA.E710
end

-- module OMA.E710.UpperEventual
section
open Filter
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def smallSourceCut {c : ℝ} (u : UpperSetup c) (n : ℕ) : ℝ :=
  u.s₀ * scale n / Real.log n
set_option maxHeartbeats 4000000 in
noncomputable def upperColumnExpression {c : ℝ} (u : UpperSetup c) (n : ℕ) : ℝ :=
  u.α * (u.a + (2 * kernelOscillationConstant (u.b ^ 2) u.w * u.step +
    histogramStabilityConstant (u.b ^ 2) u.step u.w u.a u.N *
      (Real.log (uniformGrid (u.b ^ 2) u.step u.N * Real.log n) / Real.log n / u.step)) * u.B) +
    u.α * (2 * smallSourceCut u n / lowerEndpoint c n) * Real.log (lowerEndpoint c n : ℝ)
set_option maxHeartbeats 4000000 in
theorem tiny_column_factor_tendsto {c : ℝ} (hc : 0 < c) (α s₀ : ℝ) :
    Tendsto (fun n : ℕ => α * (2 * (s₀ * scale n / Real.log n) / lowerEndpoint c n) *
      Real.log (lowerEndpoint c n : ℝ)) atTop (𝓝 (α * (2 * s₀ / c))) := by
  have hS : Tendsto (fun n : ℕ => scale n / lowerEndpoint c n) atTop (𝓝 (1 / c)) := by
    simpa only [one_div, inv_div] using (lowerEndpoint_ratio_tendsto hc.le).inv₀ hc.ne'
  have hh := (hS.mul (endpoint_log_div_log_tendsto hc)).const_mul (α * (2 * s₀))
  convert hh using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · funext n
    ring
  · ring
set_option maxHeartbeats 4000000 in
theorem upperColumnExpression_tendsto {c : ℝ} (u : UpperSetup c) :
    Tendsto (upperColumnExpression u) atTop
      (𝓝 (u.α * (u.a + 2 * kernelOscillationConstant (u.b ^ 2) u.w * u.step * u.B) +
        u.α * (2 * u.s₀ / c))) := by
  have hV : 0 < uniformGrid (u.b ^ 2) u.step u.N := by linarith [u.end_ge_two]
  have hE := ((log_mul_div_tendsto_zero hV).comp log_nat_tendsto_atTop).div_const u.step
  have hreg := (((hE.const_mul (histogramStabilityConstant (u.b ^ 2) u.step u.w u.a u.N)).const_add
    (2 * kernelOscillationConstant (u.b ^ 2) u.w * u.step)).mul_const u.B).const_add u.a
  have hh := (hreg.const_mul u.α).add (tiny_column_factor_tendsto (setup_c_pos u) u.α u.s₀)
  simp only [Function.comp_def, zero_div, mul_zero, add_zero] at hh
  exact hh
set_option maxHeartbeats 4000000 in
theorem upper_row_margin_eventually {c : ℝ} (u : UpperSetup c) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ u.α * (1 - primeRowError (Real.log n) (u.b ^ 2) u.step u.w u.B u.N) := by
  have hh := (((primeRowError_tendsto (setup_base_pos u) u.step_pos u.w u.B u.N).comp
    log_nat_tendsto_atTop).const_sub 1).const_mul u.α
  exact (hh.eventually (eventually_gt_nhds u.row_margin)).mono (fun _ h => h.le)
set_option maxHeartbeats 4000000 in
theorem upper_setup_eventual_matching {c : ℝ} (u : UpperSetup c) :
    ∀ᶠ n : ℕ in atTop, HasEndpointMatching n (lowerEndpoint c n) := by
  have hc := setup_c_pos u
  have hV : 0 < uniformGrid (u.b ^ 2) u.step u.N := by linarith [u.end_ge_two]
  have hlogL : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
    log_nat_tendsto_atTop.eventually (eventually_gt_atTop 0)
  have hcover := prime_cover_eventually hc hV.le
  have hVone := (log_nat_tendsto_atTop.const_mul_atTop hV).eventually (eventually_ge_atTop (1 : ℝ))
  have hbudget := (endpoint_log_div_log_tendsto hc).eventually (eventually_lt_nhds u.B_gt_one)
  have hupper := (lowerEndpoint_log_ratio_tendsto hc).eventually
    (eventually_gt_nhds (show Real.log c - u.w < Real.log c by linarith [u.w_pos]))
  have hcolumn := (upperColumnExpression_tendsto u).eventually (eventually_lt_nhds u.column_margin)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlogL,
    (lowerEndpoint_tendsto_atTop hc).eventually (eventually_gt_atTop 0),
    (upperMultiplier_tendsto_atTop u.b_pos).eventually (eventually_gt_atTop 0),
    hcover, hVone, hbudget, hupper, hcolumn, upper_row_margin_eventually u,
    multiplier_half_eventually hc u.b_pos u.b_small,
    source_coordinate_ceiling_eventually u.b_pos u.w_pos,
    tiny_rows_eventually hc u.b_pos u.α_gt_one]
    with n hn hL hT hq hprime hVn hBn hUn hCn hRn hhalf hmax htiny
  have hS := scale_pos hn
  apply upper_matching_of_numerical_conditions u n (upperMultiplier u.b n) (lowerEndpoint c n)
    (by omega) hq hT hL hS (show 0 ≤ smallSourceCut u n by
      exact div_nonneg (mul_nonneg u.s₀_pos.le hS.le) hL.le)
    hprime hVn hBn.le hhalf (multiplier_target_lower u.b_pos hn) hUn.le
  · intro i hi hik
    exact (source_log_budget hn (by omega) (hik.trans (Nat.div_le_self _ _))).trans u.B_gt_one.le
  · intro i hi hik hcut
    exact source_coordinates_on_cut hn hq (by omega) hik u.b_pos u.s₀_pos hmax hcut
  · exact hRn
  · exact htiny
  · exact hCn.le
end OMA.E710
end

-- module OMA.E710.UpperBound
section
open Filter
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem upperEstimate : UpperEstimate := by
  intro C hC
  obtain ⟨c, hc, hcC⟩ := exists_between hC
  obtain ⟨u⟩ := exists_upperSetup hc
  have hc0 := sharpConstant_pos.trans hc
  have hlength := (endpointLength_ratio_tendsto hc0).eventually (eventually_lt_nhds hcC)
  have hTn := (lowerEndpoint_div_nat_tendsto hc0).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [upper_setup_eventual_matching u, hlength, hTn, eventually_ge_atTop (2 : ℕ)]
    with n hmatch hlen hT hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnT : n ≤ lowerEndpoint c n := by exact_mod_cast (one_le_div hnR).mp hT
  have hf := f_le_of_endpoint hnT hmatch
  have hlen' := (div_lt_iff₀ (scale_pos hn)).mp hlen
  have hf' : (f n : ℝ) ≤ endpointLength c n := by exact_mod_cast hf
  exact hf'.trans hlen'.le
end OMA.E710
end

-- module OMA.E710.Final
section
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem asymptoticFormula : AsymptoticFormula :=
  asymptoticFormula_of_estimates lowerEstimate upperEstimate
set_option maxHeartbeats 4000000 in
theorem erdos_710 : SourceAsymptoticFormula :=
  asymptotic_iff_source.mp asymptoticFormula
end OMA.E710
end

-- ---------------------------------------------------------------------------
-- Final target statement, bridged from the OMA proof above.
-- `SourceStatement.f` is definitionally the let-bound `f` below.
-- ---------------------------------------------------------------------------
set_option maxHeartbeats 4000000 in
theorem erdos_710_target :
    (let f : ℕ → ℕ := fun n =>
      sInf {L : ℕ | ∃ a : Fin n → ℕ, Function.Injective a ∧
        ∀ i : Fin n, n < a i ∧ a i < n + L ∧ (i.val + 1) ∣ a i};
    Asymptotics.IsEquivalent Filter.atTop (fun n => (f n : ℝ))
      (fun n => Real.sqrt 2 / Real.exp 1 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) := by
  show OMA.E710.SourceAsymptoticFormula
  exact OMA.E710.erdos_710


-- ---------------------------------------------------------------------------
-- Frozen target as proposed in platform PR #7637 (L-erdos-p710).
-- ---------------------------------------------------------------------------
open Filter

set_option maxHeartbeats 4000000 in
theorem Conjectures.Erdos.P710 :
    (open scoped Classical in
    letI := Classical.propDecidable;
    open Filter in
    let f (n : ℕ) := sInf {h : ℕ | ∃ a : Fin n → ℕ, Function.Injective a ∧
      ∀ i, n < a i ∧ a i < n+h ∧ (i.val+1) ∣ a i};
    Tendsto (fun n : ℕ => (f n : ℝ) / ((n : ℝ) * Real.sqrt (Real.log n)))
      atTop (nhds (Real.sqrt 2 / Real.exp 1))) := by
  show Tendsto (fun n : ℕ => ((OMA.E710.SourceStatement.f n : ℝ) / ((n : ℝ) * Real.sqrt (Real.log (n : ℝ)))))
    Filter.atTop (nhds (Real.sqrt 2 / Real.exp 1))
  have h := OMA.E710.erdos_710
  have hv : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt 2 / Real.exp 1 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hl : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hr : (0 : ℝ) < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hl
    exact mul_ne_zero (mul_ne_zero (by positivity) hn0) hr.ne'
  have h1 : Tendsto (fun n : ℕ => (OMA.E710.SourceStatement.f n : ℝ) /
        (Real.sqrt 2 / Real.exp 1 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))))
      Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hv).mp h
  have h2 := h1.mul_const (Real.sqrt 2 / Real.exp 1)
  have h2' : Tendsto (fun n : ℕ =>
        ((OMA.E710.SourceStatement.f n : ℝ) /
          (Real.sqrt 2 / Real.exp 1 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) *
          (Real.sqrt 2 / Real.exp 1))
      Filter.atTop (nhds (Real.sqrt 2 / Real.exp 1)) := by
    simpa using h2
  have heq : (fun n : ℕ =>
        ((OMA.E710.SourceStatement.f n : ℝ) /
          (Real.sqrt 2 / Real.exp 1 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) *
          (Real.sqrt 2 / Real.exp 1))
      =ᶠ[Filter.atTop]
      (fun n : ℕ => (OMA.E710.SourceStatement.f n : ℝ) / ((n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hl : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hr : (0 : ℝ) < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 hl
    have hc : Real.sqrt 2 / Real.exp 1 ≠ 0 := by positivity
    have hcv : Real.sqrt 2 / Real.exp 1 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc hn0) hr.ne'
    field_simp
  exact Tendsto.congr' heq h2'
