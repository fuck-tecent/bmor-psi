import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P065
import Conjectures.QuantumProblems.SicAllDimensions.P066
import Conjectures.QuantumProblems.SicAllDimensions.P067

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
namespace SIC
open NumberField IsDedekindDomain Filter Topology Asymptotics
variable {K : Type*} [Field K] [NumberField K]
def HasPrimeDensity (T : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  (fun s : ℝ => T.primeIdealZetaSum s - δ * Real.log (1 / (s - 1))) =O[𝓝[>] 1]
    fun _ => (1 : ℝ)
theorem summable_absNorm_rpow_primes (T : Set (HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    Summable fun 𝔭 : T => (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) := by
  exact (summable_absNorm_rpow_heightOneSpectrum K hs).comp_injective Subtype.val_injective
theorem hasPrimeDensity_of_finite {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) :
    HasPrimeDensity T 0 := by
  change (fun s : ℝ => T.primeIdealZetaSum s - 0 * Real.log (1 / (s - 1))) =O[𝓝[>] 1]
    fun _ => (1 : ℝ)
  simpa only [zero_mul, sub_zero] using
    (Asymptotics.isBigO_iff.mpr ⟨(T.ncard : ℝ), by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      have hs1 : 1 < s := by simpa only [Set.mem_Ioi] using hs
      have hs' : 0 ≤ s := le_trans (by norm_num) hs1.le
      simpa only [Real.norm_eq_abs, abs_of_nonneg (T.primeIdealZetaSum_nonneg s),
        norm_one, mul_one] using T.primeIdealZetaSum_le_card_of_finite hT hs'⟩)
private theorem primeIdealZetaSum_union {T₁ T₂ : Set (HeightOneSpectrum (𝓞 K))}
    (hd : Disjoint T₁ T₂) {s : ℝ} (hs : 1 < s) :
    (T₁ ∪ T₂).primeIdealZetaSum s =
      T₁.primeIdealZetaSum s + T₂.primeIdealZetaSum s := by
  have hsum := Summable.tsum_union_disjoint
    (f := fun 𝔭 : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) hd
    (by simpa only [Function.comp_def] using summable_absNorm_rpow_primes T₁ hs)
    (by simpa only [Function.comp_def] using summable_absNorm_rpow_primes T₂ hs)
  exact hsum
theorem HasPrimeDensity.union {T₁ T₂ : Set (HeightOneSpectrum (𝓞 K))} {δ₁ δ₂ : ℝ}
    (h₁ : HasPrimeDensity T₁ δ₁) (h₂ : HasPrimeDensity T₂ δ₂) (hd : Disjoint T₁ T₂) :
    HasPrimeDensity (T₁ ∪ T₂) (δ₁ + δ₂) := by
  apply (h₁.add h₂).congr' _ (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [primeIdealZetaSum_union hd hs]
  ring
theorem HasPrimeDensity.diff {T T₁ : Set (HeightOneSpectrum (𝓞 K))} {δ δ₁ : ℝ}
    (h : HasPrimeDensity T δ) (h₁ : HasPrimeDensity T₁ δ₁) (hsub : T₁ ⊆ T) :
    HasPrimeDensity (T \ T₁) (δ - δ₁) := by
  have hd : Disjoint T₁ (T \ T₁) := Set.disjoint_left.mpr (by
    intro x hx hy
    exact hy.2 hx)
  have heq : T₁ ∪ (T \ T₁) = T := Set.union_sdiff_cancel hsub
  apply (h.sub h₁).congr' _ (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hsum := primeIdealZetaSum_union hd hs
  rw [heq] at hsum
  rw [hsum]
  ring
theorem HasPrimeDensity.congr_finite {T T' : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (h : HasPrimeDensity T δ) (h₁ : (T \ T').Finite) (h₂ : (T' \ T).Finite) :
    HasPrimeDensity T' δ := by
  have hcommon : HasPrimeDensity (T ∩ T') δ := by
    have hdiff := h.diff (hasPrimeDensity_of_finite h₁) Set.sdiff_subset
    simpa only [sub_zero, Set.sdiff_sdiff_right_self] using hdiff
  have hnew := hcommon.union (hasPrimeDensity_of_finite h₂) (by
    exact Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.1))
  have heq : (T ∩ T') ∪ (T' \ T) = T' := by
    rw [Set.inter_comm T T']
    exact Set.inter_union_sdiff T' T
  simpa only [heq, add_zero] using hnew
theorem HasPrimeDensity.unique {T : Set (HeightOneSpectrum (𝓞 K))} {δ δ' : ℝ}
    (h : HasPrimeDensity T δ) (h' : HasPrimeDensity T δ') : δ = δ' := by
  by_contra hne
  have hmul : (fun s : ℝ => (δ - δ') * Real.log (1 / (s - 1))) =O[𝓝[>] 1]
      fun _ => (1 : ℝ) := by
    apply (h'.sub h).congr' _ (Filter.Eventually.of_forall fun _ => rfl)
    exact Filter.Eventually.of_forall (fun s => by dsimp; ring)
  have hlog : (fun s : ℝ => Real.log (1 / (s - 1))) =O[𝓝[>] 1]
      fun _ => (1 : ℝ) := (isBigO_const_mul_left_iff (sub_ne_zero.mpr hne)).mp hmul
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ => s - 1) := continuous_id.sub continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show 1 < s from hs)
  have htop : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
    simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero.comp hsub)
  exact (not_isBoundedUnder_of_tendsto_atTop (tendsto_norm_atTop_atTop.comp htop))
    ((isBigO_one_iff ℝ).mp hlog)
theorem HasPrimeDensity.infinite {T : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (h : HasPrimeDensity T δ) (hδ : δ ≠ 0) : T.Infinite := by
  intro hfinite
  exact hδ (h.unique (hasPrimeDensity_of_finite hfinite))
private lemma summable_neg_log_prime {s : ℝ} (hs : 1 < s) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) =>
      -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
  have hxsum := summable_absNorm_rpow_heightOneSpectrum K hs
  simpa only [sub_eq_add_neg] using
    (Real.summable_log_one_add_of_summable hxsum.neg).neg
private theorem log_ideal_sum_eq_tsum_prime {s : ℝ} (hs : 1 < s) :
    Real.log (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s)) =
      ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
  let x (𝔭 : HeightOneSpectrum (𝓞 K)) : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)
  have hxlt (𝔭 : HeightOneSpectrum (𝓞 K)) : x 𝔭 < 1 := by
    have hn : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
    exact Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
  have hpos (𝔭 : HeightOneSpectrum (𝓞 K)) : 0 < (1 - x 𝔭)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (hxlt 𝔭))
  have hlogsum : Summable (fun 𝔭 => -Real.log (1 - x 𝔭)) :=
    summable_neg_log_prime hs
  have hprod : HasProd (fun 𝔭 => (1 - x 𝔭)⁻¹)
      (Real.exp (∑' 𝔭, -Real.log (1 - x 𝔭))) := by
    apply Real.hasProd_of_hasSum_log hpos
    simpa only [Real.log_inv] using hlogsum.hasSum
  have hZ := hasProd_inv_one_sub_absNorm_rpow (K := K) hs
  have hEq : (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s)) =
      Real.exp (∑' 𝔭, -Real.log (1 - x 𝔭)) := by
    exact hZ.unique hprod
  rw [hEq, Real.log_exp]
private lemma neg_log_one_sub_error_le {x : ℝ} (hx : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by
  have hden : 0 < 1 - x := by linarith
  have hlog1 := Real.log_le_sub_one_of_pos hden
  have hlog2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
  rw [Real.log_inv] at hlog2
  have hinv : (1 - x)⁻¹ ≤ 2 := by
    calc
      (1 - x)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := (inv_le_inv₀ hden (by norm_num)).mpr (by linarith)
      _ = 2 := by norm_num
  constructor
  · linarith
  · calc
      -Real.log (1 - x) - x ≤ (1 - x)⁻¹ - 1 - x := by linarith
      _ = x ^ 2 * (1 - x)⁻¹ := by field_simp; ring
      _ ≤ 2 * x ^ 2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hinv)]
private lemma prime_rpow_le_half {s : ℝ} (hs : 1 < s)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 := by
  have hn : (2 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hn1 : (1 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := by linarith
  calc
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = (Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_one]
    _ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ (by positivity) (by norm_num)).mpr hn
    _ = 1 / 2 := by norm_num
private lemma prime_rpow_sq_le_two {s : ℝ} (hs : 1 < s)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ^ 2 ≤
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hn : (2 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hn1 : (1 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := by linarith
  have hx : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hx0 : 0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) := Real.rpow_nonneg (by linarith) _
  have hy0 : 0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  have hsq : ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) ^ 2 ≤
      ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2 := by nlinarith
  calc
    _ ≤ ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2 := hsq
    _ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith :
        0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ))]
      norm_num
private lemma prime_log_error_pointwise {s : ℝ} (hs : 1 < s)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    0 ≤ -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ∧
    -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
        2 * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have h := neg_log_one_sub_error_le (prime_rpow_le_half hs 𝔭)
  refine ⟨h.1, h.2.trans ?_⟩
  gcongr
  exact prime_rpow_sq_le_two hs 𝔭
private lemma prime_log_error_tsum_bound {s : ℝ} (hs : 1 < s) :
    0 ≤ (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s))) ∧
    (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s))) ≤
      2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hsumx := summable_absNorm_rpow_heightOneSpectrum K hs
  have hsum2 := summable_absNorm_rpow_heightOneSpectrum K (s := 2) (by norm_num)
  have hrem := (summable_neg_log_prime (K := K) hs).sub hsumx
  constructor
  · exact tsum_nonneg (fun 𝔭 => (prime_log_error_pointwise hs 𝔭).1)
  · simpa only [tsum_mul_left] using
      (Summable.tsum_le_tsum (fun 𝔭 => (prime_log_error_pointwise hs 𝔭).2)
        hrem (hsum2.mul_left 2))
private theorem prime_log_error_bounded :
    (fun s : ℝ =>
      Real.log (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s)) -
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
      fun _ => (1 : ℝ) := by
  let C : ℝ := 2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-2 : ℝ)
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hsumx := summable_absNorm_rpow_heightOneSpectrum K hs
  have hlog := summable_neg_log_prime (K := K) hs
  have heq : Real.log (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s)) -
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s =
        ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
          (-Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) -
            (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) := by
    rw [log_ideal_sum_eq_tsum_prime hs]
    rw [NumberField.Set.primeIdealZetaSum_def]
    have huniv : (∑' 𝔭 : (Set.univ : Set (HeightOneSpectrum (𝓞 K))),
        (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) =
        ∑' 𝔭 : HeightOneSpectrum (𝓞 K), (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) :=
      tsum_univ (fun 𝔭 : HeightOneSpectrum (𝓞 K) =>
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s))
    rw [huniv]
    exact (hlog.tsum_sub hsumx).symm
  have hb := prime_log_error_tsum_bound (K := K) hs
  rw [heq, Real.norm_eq_abs, abs_of_nonneg hb.1, norm_one, mul_one]
  exact hb.2
private theorem log_ideal_sum_sub_log_pole_bounded :
    (fun s : ℝ =>
      Real.log (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s)) -
        Real.log (1 / (s - 1))) =O[𝓝[>] 1] fun _ => (1 : ℝ) := by
  have hresComplex := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hres : Tendsto (fun s : ℝ =>
      (s - 1) * ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s))
      (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
    have hre := (Complex.continuous_re.tendsto
      ((dedekindZeta_residue K : ℝ) : ℂ)).comp hresComplex
    apply hre.congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    change (((s : ℂ) - 1) * dedekindZeta K s).re = _
    rw [dedekindZeta_ofReal K hs]
    simp [Complex.mul_re]
  have hlogres := hres.log (dedekindZeta_residue_pos K).ne'
  have hpos : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      0 < (s - 1) * ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) :=
    hres.eventually (Ioi_mem_nhds (dedekindZeta_residue_pos K))
  apply (hlogres.isBigO_one ℝ).congr' _ (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_mem_nhdsWithin, hpos] with s hs hzs
  have hs0 : s - 1 ≠ 0 := (sub_pos.mpr hs).ne'
  have hz0 : (∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s)) ≠ 0 := by
    have hz : 0 < ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) :=
      (mul_pos_iff_of_pos_left (sub_pos.mpr hs)).mp hzs
    exact hz.ne'
  rw [Real.log_mul hs0 hz0, one_div, Real.log_inv]
  ring
theorem hasPrimeDensity_univ : HasPrimeDensity (Set.univ : Set (HeightOneSpectrum (𝓞 K))) 1 := by
  have h := (log_ideal_sum_sub_log_pole_bounded (K := K)).sub
    (prime_log_error_bounded (K := K))
  apply h.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
  exact Filter.Eventually.of_forall (fun s => by dsimp [HasPrimeDensity]; ring)
private noncomputable def rationalPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) : Nat.Primes := by
  letI : (𝔭.asIdeal).IsPrime := 𝔭.isPrime
  letI : NeZero 𝔭.asIdeal := ⟨𝔭.ne_bot⟩
  exact ⟨Ideal.absNorm (𝔭.asIdeal.under ℤ), Nat.absNorm_under_prime 𝔭.asIdeal⟩
private lemma prime_absNorm_eq_pow_below (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm 𝔭.asIdeal = (rationalPrimeBelow 𝔭).1 ^ 𝔭.asIdeal.inertiaDeg ℤ := by
  have : (𝔭.asIdeal).LiesOver
      (Ideal.span {((rationalPrimeBelow 𝔭).1 : ℤ)}) := Int.liesOver_span_absNorm 𝔭.asIdeal
  exact (Ideal.pow_inertiaDeg (rationalPrimeBelow 𝔭).1 𝔭.asIdeal).symm
private lemma two_le_inertiaDeg_of_not_prime (𝔭 : HeightOneSpectrum (𝓞 K))
    (h𝔭 : ¬ (Ideal.absNorm 𝔭.asIdeal).Prime) : 2 ≤ 𝔭.asIdeal.inertiaDeg ℤ := by
  have hpos : 0 < 𝔭.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
  by_contra h
  have hf : 𝔭.asIdeal.inertiaDeg ℤ = 1 := by omega
  have hnorm : Ideal.absNorm 𝔭.asIdeal = (rationalPrimeBelow 𝔭).1 := by
    simpa only [hf, pow_one] using prime_absNorm_eq_pow_below 𝔭
  exact h𝔭 (hnorm ▸ (rationalPrimeBelow 𝔭).2)
private lemma prime_rpow_le_below_sq {s : ℝ} (hs : 1 ≤ s)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : ¬ (Ideal.absNorm 𝔭.asIdeal).Prime) :
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤ ((rationalPrimeBelow 𝔭).1 : ℝ) ^ (-2 : ℝ) := by
  have hnorm : ((rationalPrimeBelow 𝔭).1 : ℝ) ^ 2 ≤ Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast (show (rationalPrimeBelow 𝔭).1 ^ 2 ≤ Ideal.absNorm 𝔭.asIdeal by
      rw [prime_absNorm_eq_pow_below]
      exact pow_le_pow_right₀ (rationalPrimeBelow 𝔭).2.one_lt.le
        (two_le_inertiaDeg_of_not_prime 𝔭 h𝔭))
  have hp0 : (0 : ℝ) < (rationalPrimeBelow 𝔭).1 := by
    exact_mod_cast (rationalPrimeBelow 𝔭).2.pos
  have hp : 0 < ((rationalPrimeBelow 𝔭).1 : ℝ) ^ 2 := by positivity
  have hn : 1 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭).le
  calc
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s) ≤
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    _ ≤ (((rationalPrimeBelow 𝔭).1 : ℝ) ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hp hnorm (by norm_num)
    _ = ((rationalPrimeBelow 𝔭).1 : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
private lemma prime_fiber_card_le (T : Set (HeightOneSpectrum (𝓞 K))) (F : Finset T)
    (q : Nat.Primes) :
    (F.filter fun 𝔭 => rationalPrimeBelow 𝔭.1 = q).card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  let Q : Ideal ℤ := Ideal.span {(q.1 : ℤ)}
  have hQprime : Q.IsPrime := by
    dsimp [Q]
    apply (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr
    exact Nat.prime_iff_prime_int.mp q.2
  have hQmax : Q.IsMaximal := hQprime.isMaximal (by
    dsimp [Q]
    simpa using q.2.ne_zero)
  have hcard : Fintype.card (Q.primesOver (𝓞 K)) ≤ Module.finrank ℤ (𝓞 K) := by
    calc
      Fintype.card (Q.primesOver (𝓞 K)) = ∑ P : Q.primesOver (𝓞 K), (1 : ℕ) := by simp
      _ ≤ ∑ P : Q.primesOver (𝓞 K), P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
        apply Finset.sum_le_sum
        intro P _
        have hP : P.1.IsPrime := P.2.1
        have hram : 0 < P.1.ramificationIdx ℤ := P.1.ramificationIdx_pos ℤ
        have hinertia : 0 < P.1.inertiaDeg ℤ := P.1.inertiaDeg_pos ℤ
        nlinarith
      _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank Q (𝓞 K)
  have hinj : (F.filter fun 𝔭 => rationalPrimeBelow 𝔭.1 = q).card ≤
      Fintype.card (Q.primesOver (𝓞 K)) := by
    rw [← Fintype.card_coe]
    let e : (F.filter fun 𝔭 => rationalPrimeBelow 𝔭.1 = q) → Q.primesOver (𝓞 K) :=
      fun 𝔭 => ⟨𝔭.1.1.asIdeal, by
        have hbelow : rationalPrimeBelow 𝔭.1.1 = q := (Finset.mem_filter.mp 𝔭.2).2
        have hlie : 𝔭.1.1.asIdeal.LiesOver
            (Ideal.span {(((rationalPrimeBelow 𝔭.1.1).1 : ℕ) : ℤ)}) :=
          Int.liesOver_span_absNorm 𝔭.1.1.asIdeal
        rw [hbelow] at hlie
        exact ⟨𝔭.1.1.isPrime, hlie⟩⟩
    apply Fintype.card_le_of_injective e
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact HeightOneSpectrum.asIdeal_injective (congrArg Subtype.val hab)
  exact hinj.trans hcard
private lemma sum_not_prime_le (F : Finset
    {𝔭 : HeightOneSpectrum (𝓞 K) | ¬ (Ideal.absNorm 𝔭.asIdeal).Prime})
    {s : ℝ} (hs : 1 ≤ s) :
    ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) ≤
      (Module.finrank ℤ (𝓞 K) : ℝ) *
        ∑' q : Nat.Primes, (q.1 : ℝ) ^ (-2 : ℝ) := by
  classical
  let g : {𝔭 : HeightOneSpectrum (𝓞 K) | ¬ (Ideal.absNorm 𝔭.asIdeal).Prime} →
      Nat.Primes := fun 𝔭 => rationalPrimeBelow 𝔭.1
  let U : Finset Nat.Primes := F.image g
  have hgroup : ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) =
      ∑ q ∈ U, ∑ 𝔭 ∈ F with g 𝔭 = q,
        (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s) := by
    exact (Finset.sum_fiberwise_of_maps_to
      (s := F) (t := U) (g := g) (fun 𝔭 h𝔭 => Finset.mem_image_of_mem g h𝔭)
      (fun 𝔭 => (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s))).symm
  rw [hgroup]
  calc
    (∑ q ∈ U, ∑ 𝔭 ∈ F with g 𝔭 = q,
        (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) ≤
        ∑ q ∈ U, (Module.finrank ℤ (𝓞 K) : ℝ) * (q.1 : ℝ) ^ (-2 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        (∑ 𝔭 ∈ F with g 𝔭 = q,
            (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-s)) ≤
            ∑ 𝔭 ∈ F with g 𝔭 = q, (q.1 : ℝ) ^ (-2 : ℝ) := by
          apply Finset.sum_le_sum
          intro 𝔭 h𝔭
          have hbelow : g 𝔭 = q := (Finset.mem_filter.mp h𝔭).2
          simpa only [g, hbelow] using prime_rpow_le_below_sq hs 𝔭.1 𝔭.2
        _ = ((F.filter fun 𝔭 => g 𝔭 = q).card : ℝ) * (q.1 : ℝ) ^ (-2 : ℝ) := by
          simp [mul_comm]
        _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * (q.1 : ℝ) ^ (-2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast prime_fiber_card_le _ F q
    _ = (Module.finrank ℤ (𝓞 K) : ℝ) * ∑ q ∈ U, (q.1 : ℝ) ^ (-2 : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) *
        ∑' q : Nat.Primes, (q.1 : ℝ) ^ (-2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (Nat.Primes.summable_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).sum_le_tsum U
        (fun _ _ => by positivity)
theorem hasPrimeDensity_nonprimeNorm :
    HasPrimeDensity {𝔭 : HeightOneSpectrum (𝓞 K) | ¬ (Ideal.absNorm 𝔭.asIdeal).Prime} 0 := by
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {𝔭 | ¬ (Ideal.absNorm 𝔭.asIdeal).Prime}
  let C : ℝ := (Module.finrank ℤ (𝓞 K) : ℝ) *
    ∑' q : Nat.Primes, (q.1 : ℝ) ^ (-2 : ℝ)
  change (fun s : ℝ => T.primeIdealZetaSum s - 0 * Real.log (1 / (s - 1))) =O[𝓝[>] 1]
    fun _ => (1 : ℝ)
  simpa only [zero_mul, sub_zero] using
    (isBigO_iff.mpr ⟨C, by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      have hbound : T.primeIdealZetaSum s ≤ C := by
        exact Real.tsum_le_of_sum_le (fun 𝔭 => Real.rpow_nonneg (by positivity) _)
          (fun F => sum_not_prime_le F (le_of_lt hs))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (T.primeIdealZetaSum_nonneg s),
        norm_one, mul_one] using hbound⟩)
theorem hasPrimeDensity_degreeOne :
    HasPrimeDensity {𝔭 : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm 𝔭.asIdeal).Prime} 1 := by
  have h := (hasPrimeDensity_univ (K := K)).diff (hasPrimeDensity_nonprimeNorm (K := K))
    (Set.subset_univ _)
  convert h using 1
  · ext 𝔭
    simp
  · norm_num
end SIC
end

section
namespace SIC
open NumberField IsDedekindDomain Filter Topology Asymptotics
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L]
  [Algebra K L]
private theorem degreeOne_below (w : HeightOneSpectrum (𝓞 L))
    (hw : (Ideal.absNorm w.asIdeal).Prime) :
    (Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal).Prime ∧
      w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg
    (FinitePlace.below (K := K) w).asIdeal w.asIdeal
  have hpow : (Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal ^
      w.asIdeal.inertiaDeg (𝓞 K)).Prime := by
    rw [hnorm]
    exact hw
  have hf := Nat.Prime.eq_one_of_pow hpow
  have heq : Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal =
      Ideal.absNorm w.asIdeal := by simpa [hf] using hnorm
  exact ⟨heq.symm ▸ hw, hf⟩
private theorem degreeOne_above_split [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (hv : (Ideal.absNorm v.asIdeal).Prime) (hsplit : FinitePlace.SplitsCompletely L v) :
    (Ideal.absNorm w.asIdeal).Prime := by
  rw [hsplit.absNorm_eq w]
  exact hv
private noncomputable def degreeOneUnramifiedEquiv [IsGalois K L] :
    (Σ v : {v : HeightOneSpectrum (𝓞 K) |
          (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v ∧
            v ∉ FinitePlace.ramifiedSet K L},
        {w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w = v.1}) ≃
      {w : HeightOneSpectrum (𝓞 L) |
        (Ideal.absNorm w.asIdeal).Prime ∧
          FinitePlace.below (K := K) w ∉ FinitePlace.ramifiedSet K L} := by
  refine Equiv.sigmaSubtypeFiberEquivSubtype
    (f := FinitePlace.below (K := K) (L := L)) ?_
  intro w
  constructor
  · intro hw
    have hdegree := degreeOne_below (K := K) L w hw.1
    have hsplit : FinitePlace.SplitsCompletely L (FinitePlace.below (K := K) w) :=
      (FinitePlace.splitsCompletely_iff (FinitePlace.below (K := K) w) w).2
        ⟨FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet (K := K) w hw.2,
          hdegree.2⟩
    exact ⟨hdegree.1, hsplit, hw.2⟩
  · intro hv
    have hdegree := degreeOne_above_split (K := K) L
      (FinitePlace.below (K := K) w) w hv.1 hv.2.1
    exact ⟨hdegree, hv.2.2⟩
private theorem primeIdealZetaSum_fiber [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (hv : FinitePlace.SplitsCompletely L v) (s : ℝ) :
    (∑' w : {w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w = v},
      (Ideal.absNorm w.1.asIdeal : ℝ) ^ (-s)) =
      (Module.finrank K L : ℝ) * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
  classical
  let ev := FinitePlace.PrimeAbove.equivFiber (L := L) v
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) |
      FinitePlace.below (K := K) w = v} := Fintype.ofEquiv _ ev
  have hcard : Fintype.card {w : HeightOneSpectrum (𝓞 L) |
      FinitePlace.below (K := K) w = v} = Module.finrank K L := by
    calc
      _ = Fintype.card (FinitePlace.PrimeAbove (L := L) v) :=
        (Fintype.card_congr ev).symm
      _ = (v.asIdeal.primesOver (𝓞 L)).ncard := Set.fintypeCard_eq_ncard _
      _ = Module.finrank K L := hv
  have hnorm (w : {w : HeightOneSpectrum (𝓞 L) |
      FinitePlace.below (K := K) w = v}) :
      Ideal.absNorm w.1.asIdeal = Ideal.absNorm v.asIdeal := by
    have : w.1.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
    exact hv.absNorm_eq w.1
  simp_rw [hnorm]
  simp [tsum_fintype, Finset.sum_const, hcard, nsmul_eq_mul]
private theorem primeIdealZetaSum_splitsCompletely [IsGalois K L] {s : ℝ} (hs : 1 < s) :
    ({w : HeightOneSpectrum (𝓞 L) |
        (Ideal.absNorm w.asIdeal).Prime ∧
          FinitePlace.below (K := K) w ∉ FinitePlace.ramifiedSet K L} :
        Set (HeightOneSpectrum (𝓞 L))).primeIdealZetaSum s =
      (Module.finrank K L : ℝ) *
        ({v : HeightOneSpectrum (𝓞 K) |
            (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v ∧
              v ∉ FinitePlace.ramifiedSet K L} :
          Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s := by
  classical
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v ∧
      v ∉ FinitePlace.ramifiedSet K L}
  let U : Set (HeightOneSpectrum (𝓞 L)) :=
    {w | (Ideal.absNorm w.asIdeal).Prime ∧
      FinitePlace.below (K := K) w ∉ FinitePlace.ramifiedSet K L}
  let e : (Σ v : S,
      {w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w = v.1}) ≃ U :=
    degreeOneUnramifiedEquiv (K := K) L
  have he (p : Σ v : S,
      {w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w = v.1}) :
      (e p).1 = p.2.1 := rfl
  have hsum : Summable (fun w : U => (Ideal.absNorm w.1.asIdeal : ℝ) ^ (-s)) :=
    summable_absNorm_rpow_primes U hs
  have hSigma : Summable (fun p : Σ v : S,
      {w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w = v.1} =>
        (Ideal.absNorm p.2.1.asIdeal : ℝ) ^ (-s)) := by
    have h := (e.summable_iff).2 hsum
    exact h.congr (fun p => by simp only [Function.comp_apply, he p])
  change U.primeIdealZetaSum s = (Module.finrank K L : ℝ) * S.primeIdealZetaSum s
  calc
    U.primeIdealZetaSum s =
        ∑' p : Σ v : S,
          {w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w = v.1},
            (Ideal.absNorm p.2.1.asIdeal : ℝ) ^ (-s) := by
      exact (e.tsum_eq (fun w : U => (Ideal.absNorm w.1.asIdeal : ℝ) ^ (-s))).symm
    _ = ∑' v : S, ∑' w : {w : HeightOneSpectrum (𝓞 L) |
          FinitePlace.below (K := K) w = v.1},
            (Ideal.absNorm w.1.asIdeal : ℝ) ^ (-s) := hSigma.tsum_sigma
    _ = ∑' v : S, (Module.finrank K L : ℝ) *
          (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s) := by
      apply tsum_congr
      intro v
      exact primeIdealZetaSum_fiber (K := K) L v.1 v.2.2.1 s
    _ = (Module.finrank K L : ℝ) * S.primeIdealZetaSum s := by
      rw [tsum_mul_left]
      rfl
private theorem hasPrimeDensity_degreeOne_awayRamification :
    HasPrimeDensity {w : HeightOneSpectrum (𝓞 L) |
      (Ideal.absNorm w.asIdeal).Prime ∧
        FinitePlace.below (K := K) w ∉ FinitePlace.ramifiedSet K L} 1 := by
  classical
  let R := FinitePlace.ramifiedSet K L
  have hRamAbove :
      {w : HeightOneSpectrum (𝓞 L) | FinitePlace.below (K := K) w ∈ R}.Finite := by
    convert (FinitePlace.placesAbove (L := L) R).finite_toSet using 1
    ext w
    simp [R]
  apply (hasPrimeDensity_degreeOne (K := L)).congr_finite
  · exact hRamAbove.subset (fun _ hw => by
      by_contra hr
      exact hw.2 ⟨hw.1, hr⟩)
  · exact Set.finite_empty.subset (fun _ hw => hw.2 hw.1.1)
private theorem hasPrimeDensity_split_awayRamification [IsGalois K L] :
    HasPrimeDensity {v : HeightOneSpectrum (𝓞 K) |
      (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v ∧
        v ∉ FinitePlace.ramifiedSet K L} (Module.finrank K L : ℝ)⁻¹ := by
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v ∧
      v ∉ FinitePlace.ramifiedSet K L}
  let U : Set (HeightOneSpectrum (𝓞 L)) :=
    {w | (Ideal.absNorm w.asIdeal).Prime ∧
      FinitePlace.below (K := K) w ∉ FinitePlace.ramifiedSet K L}
  have hU : HasPrimeDensity U 1 :=
    hasPrimeDensity_degreeOne_awayRamification (K := K) L
  have hn : (Module.finrank K L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  unfold HasPrimeDensity at hU ⊢
  have hscaled := hU.const_mul_left (Module.finrank K L : ℝ)⁻¹
  apply hscaled.congr'
  · have hs : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Ioi 1), 1 < s := by
      simpa only [Set.mem_Ioi] using
        (eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1))
    filter_upwards [hs] with s hs
    rw [primeIdealZetaSum_splitsCompletely (K := K) L hs]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, one_mul]
  · exact Filter.EventuallyEq.rfl
theorem hasPrimeDensity_splitsCompletely [IsGalois K L] :
    HasPrimeDensity {v : HeightOneSpectrum (𝓞 K) |
        (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v}
      (Module.finrank K L : ℝ)⁻¹ := by
  classical
  let R := FinitePlace.ramifiedSet K L
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v ∧ v ∉ R}
  have hS : HasPrimeDensity S (Module.finrank K L : ℝ)⁻¹ :=
    hasPrimeDensity_split_awayRamification (K := K) L
  apply hS.congr_finite
  · exact Set.finite_empty.subset (fun _ hv => hv.2 ⟨hv.1.1, hv.1.2.1⟩)
  · exact R.finite_toSet.subset (fun _ hv => by
      by_contra hr
      exact hv.2 ⟨hv.1.1, hv.1.2, hr⟩)
end SIC
end

section
namespace SIC
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]
  [Algebra K L]
private theorem finrank_eq_one_of_splitsCompletely [IsGalois K L]
    (h : {v : HeightOneSpectrum (𝓞 K) |
      (Ideal.absNorm v.asIdeal).Prime ∧ ¬ FinitePlace.SplitsCompletely L v}.Finite) :
    Module.finrank K L = 1 := by
  let D : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | (Ideal.absNorm v.asIdeal).Prime}
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | (Ideal.absNorm v.asIdeal).Prime ∧ ¬ FinitePlace.SplitsCompletely L v}
  have hTD : T ⊆ D := fun _ hv => hv.1
  have hsplit : D \ T = {v | (Ideal.absNorm v.asIdeal).Prime ∧
      FinitePlace.SplitsCompletely L v} := by
    ext v
    simp only [D, T, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  have hden : HasPrimeDensity (D \ T) 1 := by
    apply (hasPrimeDensity_degreeOne (K := K)).congr_finite
    · change T.Finite at h
      change (D \ (D \ T)).Finite
      rwa [Set.sdiff_sdiff_cancel_left hTD]
    · have he : (D \ T) \ D = ∅ := Set.sdiff_eq_empty.mpr Set.sdiff_subset
      rw [he]
      exact Set.finite_empty
  have hinv : (1 : ℝ) = (Module.finrank K L : ℝ)⁻¹ := by
    rw [hsplit] at hden
    exact hden.unique (hasPrimeDensity_splitsCompletely L)
  exact_mod_cast (inv_eq_one.mp hinv.symm)
private theorem fixedField_splits_degreeOne_outside [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (H : Subgroup (L ≃ₐ[K] L)) [H.Normal]
    (hH : ∀ (g : L ≃ₐ[K] L) (Q : HeightOneSpectrum (𝓞 L)),
      FinitePlace.below (K := K) Q ∉ S →
      (Ideal.absNorm (FinitePlace.below (K := K) Q).asIdeal).Prime →
      IsFrobeniusAt K L g (FinitePlace.below (K := K) Q).asIdeal Q.asIdeal → g ∈ H)
    (v : HeightOneSpectrum (𝓞 K)) (hvS : v ∉ S)
    (hvprime : (Ideal.absNorm v.asIdeal).Prime)
    (hvram : v ∉ FinitePlace.ramifiedSet K L) :
    FinitePlace.SplitsCompletely (IntermediateField.fixedField H) v := by
  let E := IntermediateField.fixedField H
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
  obtain ⟨q⟩ := (inferInstance : Nonempty (FinitePlace.PrimeAbove (L := L) v))
  let Q := FinitePlace.PrimeAbove.place v q
  have hbelow : FinitePlace.below (K := K) Q = v :=
    FinitePlace.below_eq_of_liesOver v Q
  obtain ⟨g, hg⟩ :=
    exists_isFrobeniusAt (K := K) (H := L) v.asIdeal Q.asIdeal v.ne_bot
  have hgH : g ∈ H := hH g Q (by simpa only [hbelow] using hvS)
    (by simpa only [hbelow] using hvprime) (by simpa only [hbelow] using hg)
  have hres : g.restrictNormal E = 1 :=
    (AlgEquiv.restrictNormal_eq_one_iff E g).mpr
      (fun x hx => (IntermediateField.mem_fixedField_iff H x).mp hx g hgH)
  exact (hg.restrictNormal_eq_one_iff_splitsCompletely E
    (FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet Q
      (by simpa only [hbelow] using hvram))).mp hres
theorem closure_degreeOne_frobenius_eq_top [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup.closure {g : L ≃ₐ[K] L | ∃ w : HeightOneSpectrum (𝓞 L),
      FinitePlace.below (K := K) w ∉ S ∧
        (Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal).Prime ∧
          IsFrobeniusAt K L g (FinitePlace.below (K := K) w).asIdeal w.asIdeal} = ⊤ := by
  classical
  let H : Subgroup (L ≃ₐ[K] L) := Subgroup.closure {g | ∃ w : HeightOneSpectrum (𝓞 L),
    (FinitePlace.below (K := K) w ∉ S ∧
      (Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal).Prime) ∧
        IsFrobeniusAt K L g (FinitePlace.below (K := K) w).asIdeal w.asIdeal}
  have : H.Normal := closure_isFrobeniusAt_normal
    (K := K) (H := L) (fun v => v ∉ S ∧ (Ideal.absNorm v.asIdeal).Prime)
  let E := IntermediateField.fixedField H
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
  have hfinite : {v : HeightOneSpectrum (𝓞 K) |
      (Ideal.absNorm v.asIdeal).Prime ∧ ¬ FinitePlace.SplitsCompletely E v}.Finite := by
    apply ((S.finite_toSet).union (FinitePlace.ramifiedSet K L).finite_toSet).subset
    intro v ⟨hvprime, hvnonsplit⟩
    by_cases hvS : v ∈ S
    · exact Set.mem_union_left _ hvS
    by_cases hvram : v ∈ FinitePlace.ramifiedSet K L
    · exact Set.mem_union_right _ hvram
    exact (hvnonsplit (fixedField_splits_degreeOne_outside S H
      (fun g Q hS hp hg => Subgroup.subset_closure ⟨Q, ⟨hS, hp⟩, hg⟩)
      v hvS hvprime hvram)).elim
  have hdegree : Module.finrank K E = 1 :=
    finrank_eq_one_of_splitsCompletely hfinite
  have hE : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp hdegree
  have htop : H = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    change E.fixingSubgroup = ⊤
    rw [hE, IntermediateField.fixingSubgroup_bot]
  convert htop using 1
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  tauto
private theorem exists_isFrobeniusAt_of_infinite_primes [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Infinite) :
    ∃ Q : HeightOneSpectrum (𝓞 L), ∃ g : L ≃ₐ[K] L,
      FinitePlace.below (K := K) Q ∈ T ∧ FinitePlace.below (K := K) Q ∉ S ∧
      FinitePlace.below (K := K) Q ∉ FinitePlace.ramifiedSet K L ∧
        IsFrobeniusAt K L g (FinitePlace.below (K := K) Q).asIdeal Q.asIdeal := by
  classical
  obtain ⟨v, hv, hvout⟩ :=
    hT.exists_notMem_finset (S ∪ FinitePlace.ramifiedSet K L)
  obtain ⟨q⟩ := (inferInstance : Nonempty (FinitePlace.PrimeAbove (L := L) v))
  let Q := FinitePlace.PrimeAbove.place v q
  have hbelow : FinitePlace.below (K := K) Q = v :=
    FinitePlace.below_eq_of_liesOver v Q
  obtain ⟨g, hg⟩ :=
    exists_isFrobeniusAt (K := K) (H := L) v.asIdeal Q.asIdeal v.ne_bot
  refine ⟨Q, g, by simpa only [hbelow] using hv,
    by simpa only [hbelow] using (fun h => hvout (Finset.mem_union_left _ h)),
    by simpa only [hbelow] using (fun h => hvout (Finset.mem_union_right _ h)), ?_⟩
  simpa only [hbelow] using hg
private theorem hasPrimeDensity_quadratic_split_difference [IsGalois K L]
    (E : IntermediateField K L) [IsGalois K E] (hcodegree : Module.finrank E L = 2) :
    HasPrimeDensity
      ({v : HeightOneSpectrum (𝓞 K) |
          (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely E v} \
        {v : HeightOneSpectrum (𝓞 K) |
          (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v})
      (Module.finrank K L : ℝ)⁻¹ := by
  have hBA : {v : HeightOneSpectrum (𝓞 K) |
      (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely L v} ⊆
      {v | (Ideal.absNorm v.asIdeal).Prime ∧ FinitePlace.SplitsCompletely E v} := by
    rintro v ⟨hvprime, hvsplit⟩
    exact ⟨hvprime, FinitePlace.splitsCompletely_subextension E v hvsplit⟩
  have hden :=
    (hasPrimeDensity_splitsCompletely E).diff (hasPrimeDensity_splitsCompletely L) hBA
  have hdegree : (Module.finrank K L : ℝ) = 2 * (Module.finrank K E : ℝ) := by
    exact_mod_cast (by simpa only [hcodegree, mul_comm] using
      (Module.finrank_mul_finrank K E L).symm)
  have hEne : (Module.finrank K E : ℝ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  have hdelta : (Module.finrank K E : ℝ)⁻¹ - (Module.finrank K L : ℝ)⁻¹ =
      (Module.finrank K L : ℝ)⁻¹ := by
    rw [hdegree]
    field_simp
    ring
  simpa only [hdelta] using hden
private theorem frobenius_eq_involution_of_fixedField_split [IsAbelianGalois K L]
    {b g : L ≃ₐ[K] L} (horder : orderOf b = 2)
    {v : HeightOneSpectrum (𝓞 K)} {Q : HeightOneSpectrum (𝓞 L)}
    (hg : IsFrobeniusAt K L g v.asIdeal Q.asIdeal)
    (hQram : Q.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hEsplit : FinitePlace.SplitsCompletely
      (IntermediateField.fixedField (Subgroup.zpowers b)) v)
    (hLnot : ¬ FinitePlace.SplitsCompletely L v) : g = b := by
  let H : Subgroup (L ≃ₐ[K] L) := Subgroup.zpowers b
  have : H.Normal := Subgroup.normal_of_isMulCommutative H
  let E := IntermediateField.fixedField H
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
  have hres : g.restrictNormal E = 1 :=
    (hg.restrictNormal_eq_one_iff_splitsCompletely E hQram).mpr hEsplit
  have hgfix : g ∈ E.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff E g).mpr
      ((AlgEquiv.restrictNormal_eq_one_iff E g).mp hres)
  have hgH : g ∈ H := by
    change g ∈ (IntermediateField.fixedField H).fixingSubgroup at hgfix
    rwa [IntermediateField.fixingSubgroup_fixedField H] at hgfix
  have hgne : g ≠ 1 := fun h =>
    hLnot ((hg.eq_one_iff_splitsCompletely hQram).mp h)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hgH
  rcases Int.emod_two_eq_zero_or_one n with hzero | hone
  · have hg1 : g = 1 := by
      rw [← hn, ← zpow_mod_orderOf b n]
      simp [horder, hzero]
    exact (hgne hg1).elim
  · calc
      g = b ^ n := hn.symm
      _ = b ^ (n % (orderOf b : ℤ)) := (zpow_mod_orderOf b n).symm
      _ = b := by simp [horder, hone]
theorem exists_degreeOne_isFrobeniusAt_of_sq_eq_one [IsAbelianGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {b : L ≃ₐ[K] L} (hb : b ^ 2 = 1) :
    ∃ w : HeightOneSpectrum (𝓞 L), FinitePlace.below (K := K) w ∉ S ∧
      (Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal).Prime ∧
        IsFrobeniusAt K L b (FinitePlace.below (K := K) w).asIdeal w.asIdeal := by
  classical
  have hLne : (Module.finrank K L : ℝ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  by_cases hb1 : b = 1
  · subst b
    have hInfinite :=
      (hasPrimeDensity_splitsCompletely L).infinite (inv_ne_zero hLne)
    obtain ⟨Q, g, ⟨hvprime, hvsplit⟩, hvS, hvram, hg⟩ :=
      exists_isFrobeniusAt_of_infinite_primes (K := K) (L := L) S hInfinite
    have hQram : Q.asIdeal.ramificationIdx (𝓞 K) = 1 :=
      FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet Q hvram
    have hg1 : g = 1 := (hg.eq_one_iff_splitsCompletely hQram).mpr hvsplit
    exact ⟨Q, hvS, hvprime, hg1 ▸ hg⟩
  · let H : Subgroup (L ≃ₐ[K] L) := Subgroup.zpowers b
    have : H.Normal := Subgroup.normal_of_isMulCommutative H
    let E := IntermediateField.fixedField H
    have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
    have horder : orderOf b = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime hb hb1
    have hcardH : Nat.card H = 2 := by
      simpa only [H, Nat.card_zpowers] using horder
    have hcodegree : Module.finrank E L = 2 := by
      rw [IntermediateField.finrank_fixedField_eq_card]
      exact hcardH
    have hInfinite :=
      (hasPrimeDensity_quadratic_split_difference E hcodegree).infinite
        (inv_ne_zero hLne)
    obtain ⟨Q, g, ⟨⟨hvprime, hvEsplit⟩, hvnotB⟩, hvS, hvram, hg⟩ :=
      exists_isFrobeniusAt_of_infinite_primes (K := K) (L := L) S hInfinite
    have hvLnot : ¬ FinitePlace.SplitsCompletely L (FinitePlace.below (K := K) Q) :=
      fun h => hvnotB ⟨hvprime, h⟩
    have hQram : Q.asIdeal.ramificationIdx (𝓞 K) = 1 :=
      FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet Q hvram
    have hgb := frobenius_eq_involution_of_fixedField_split horder hg hQram
      hvEsplit hvLnot
    exact ⟨Q, hvS, hvprime, hgb ▸ hg⟩
theorem isFrobeniusAt_one_of_absNorm_prime (w : HeightOneSpectrum (𝓞 L))
    (hw : (Ideal.absNorm w.asIdeal).Prime) :
    IsFrobeniusAt K L 1 (FinitePlace.below (K := K) w).asIdeal w.asIdeal := by
  have : w.asIdeal.IsMaximal :=
    Ideal.isMaximal_of_isPrime_of_ne_bot w.asIdeal w.ne_bot
  let _ : Field ((𝓞 L) ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : Fintype ((𝓞 L) ⧸ w.asIdeal) := Fintype.ofFinite _
  refine IsFrobeniusAt.intro w.isPrime (FinitePlace.liesOver_below w) ?_
  intro x
  change x - x ^ Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal ∈ w.asIdeal
  rw [FinitePlace.absNorm_below_eq_of_prime w hw, ← Ideal.Quotient.eq]
  simpa only [map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_eq_fintype_card] using
    (FiniteField.pow_card (Ideal.Quotient.mk w.asIdeal x)).symm
private def badConjugatePrimes (z : 𝓞 L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {w | ∃ g : L ≃ₐ[K] L, RingOfIntegers.mapRingEquiv g.toRingEquiv z ≠ z ∧
    RingOfIntegers.mapRingEquiv g.toRingEquiv z - z ∈ w.asIdeal}
private theorem finite_primes_of_conjugate_difference (z : 𝓞 L) :
    (badConjugatePrimes (K := K) z).Finite := by
  classical
  let D (g : L ≃ₐ[K] L) : Set (HeightOneSpectrum (𝓞 L)) :=
    {w | RingOfIntegers.mapRingEquiv g.toRingEquiv z ≠ z ∧
      RingOfIntegers.mapRingEquiv g.toRingEquiv z - z ∈ w.asIdeal}
  have hD (g : L ≃ₐ[K] L) : (D g).Finite := by
    by_cases hg : RingOfIntegers.mapRingEquiv g.toRingEquiv z = z
    · simp [D, hg]
    have hdiff : RingOfIntegers.mapRingEquiv g.toRingEquiv z - z ≠ 0 :=
      sub_ne_zero.mpr hg
    exact (finite_primes_containing hdiff).subset (fun _ hw => hw.2)
  apply (Set.finite_iUnion hD).subset
  rintro w ⟨g, hg⟩
  exact Set.mem_iUnion.mpr ⟨g, hg⟩
omit [NumberField L] in
private theorem frobenius_fixed_outside_bad (z : 𝓞 L) (g : L ≃ₐ[K] L)
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w ∉ badConjugatePrimes (K := K) z)
    (hg : IsFrobeniusAt K L g (FinitePlace.below (K := K) w).asIdeal w.asIdeal)
    (hz : z ^ Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal - z ∈ w.asIdeal) :
    g (z : L) = (z : L) := by
  have hdiff : RingOfIntegers.mapRingEquiv g.toRingEquiv z - z ∈ w.asIdeal := by
    simpa only [sub_add_sub_cancel] using w.asIdeal.add_mem (hg.sub_mem z) hz
  have heq : RingOfIntegers.mapRingEquiv g.toRingEquiv z = z := by
    by_contra hne
    exact hw ⟨g, hne, hdiff⟩
  simpa only [RingOfIntegers.mapRingEquiv_apply, AlgEquiv.coe_ringEquiv] using congrArg
    (fun x : 𝓞 L => (x : L)) heq
theorem mem_range_of_pow_absNorm_sub_mem [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (z : 𝓞 L)
    (hz : ∀ w : HeightOneSpectrum (𝓞 L), FinitePlace.below (K := K) w ∉ S →
      (Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal).Prime →
        z ^ Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal - z ∈ w.asIdeal) :
    (z : L) ∈ (algebraMap K L).range := by
  classical
  have hT := finite_primes_of_conjugate_difference (K := K) z
  let S' : Finset (HeightOneSpectrum (𝓞 K)) :=
    S ∪ (hT.image (FinitePlace.below (K := K))).toFinset
  let F : Set (L ≃ₐ[K] L) := {g | ∃ w : HeightOneSpectrum (𝓞 L),
    FinitePlace.below (K := K) w ∉ S' ∧
      (Ideal.absNorm (FinitePlace.below (K := K) w).asIdeal).Prime ∧
        IsFrobeniusAt K L g (FinitePlace.below (K := K) w).asIdeal w.asIdeal}
  have hfix (g : L ≃ₐ[K] L) (hgF : g ∈ F) : g (z : L) = (z : L) := by
    obtain ⟨w, hwS, hwprime, hg⟩ := hgF
    have hwS₀ : FinitePlace.below (K := K) w ∉ S :=
      fun h => hwS (Finset.mem_union_left _ h)
    apply frobenius_fixed_outside_bad z g w ?_ hg (hz w hwS₀ hwprime)
    intro hwT
    have hbelowT : FinitePlace.below (K := K) w ∈
        (hT.image (FinitePlace.below (K := K))).toFinset := by
      simpa only [Set.Finite.mem_toFinset] using
        Set.mem_image_of_mem (FinitePlace.below (K := K)) hwT
    exact hwS (Finset.mem_union_right S hbelowT)
  have hclosure : Subgroup.closure F ≤
      MulAction.stabilizer (L ≃ₐ[K] L) (z : L) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact MulAction.mem_stabilizer_iff.mpr (hfix g hg)
  apply (IsGalois.mem_range_algebraMap_iff_fixed (z : L)).mpr
  intro g
  have hg : g ∈ Subgroup.closure F := by
    rw [closure_degreeOne_frobenius_eq_top S']
    trivial
  exact MulAction.mem_stabilizer_iff.mp (hclosure hg)
end SIC
end

section
noncomputable section
namespace SIC
open NumberField
open scoped SIC.LiesOverCompat
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]
  [Algebra K L]
theorem globalArtin_ofCompletion_mem_stabilizer [IsAbelianGalois K L] (v : InfinitePlace K)
    (w : InfinitePlace L) [w.LiesOver v] (x : v.Completionˣ) :
    globalArtin L (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x) ∈
      MulAction.stabilizer (L ≃ₐ[K] L) w := by
  let D := MulAction.stabilizer (L ≃ₐ[K] L) w
  let E := IntermediateField.fixedField D
  let u := InfinitePlace.below (K := E) w
  have hu : u.LiesOver v := InfinitePlace.liesOver_below_of_liesOver (L := E) v w
  let _ : u.LiesOver v := hu
  have hunram : u.IsUnramified K :=
    InfinitePlace.isUnramified_fixedField_stabilizer v w
  have hdegree : Module.finrank v.Completion u.Completion = 1 := hunram.finrank_eq_one v
  have hnorm := IdeleClassGroup.range_ofCompletion_le_range_norm v u hdegree
  have hArtE : globalArtin E (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x) = 1 := by
    obtain ⟨y, hy⟩ := hnorm ⟨x, rfl⟩
    rw [← hy]
    exact globalArtin_norm y
  have hres : (globalArtin L
      (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x)).restrictNormal E = 1 := by
    rw [globalArtin_restrictNormal (L := L) E, hArtE]
  have hfix : globalArtin L (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x) ∈
      E.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff E _).mpr
      ((AlgEquiv.restrictNormal_eq_one_iff E _).mp hres)
  change globalArtin L (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x) ∈ D
  rw [← IntermediateField.fixingSubgroup_fixedField D]
  exact hfix
theorem globalArtin_ofCompletion_eq_one_or_isConj [IsAbelianGalois K L] (v : InfinitePlace K)
    (ρ : L →+* ℂ) [(InfinitePlace.mk ρ).LiesOver v] (x : v.Completionˣ) :
    globalArtin L (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x) = 1 ∨
      ComplexEmbedding.IsConj ρ
        (globalArtin L (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x)) := by
  exact (InfinitePlace.mem_stabilizer_mk_iff ρ _).mp
    (globalArtin_ofCompletion_mem_stabilizer v (InfinitePlace.mk ρ) x)
end SIC
end
end

section
noncomputable section
namespace SIC
open IsDedekindDomain NumberField
universe u
variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
theorem exists_degreeOne_hasSignedRayGenerator (F : RealQuadraticFieldData K)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (ε : InfinitePlace K → ℤˣ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ (Ideal.absNorm v.asIdeal).Prime ∧
      HasSignedRayGenerator m ε v.asIdeal := by
  classical
  obtain ⟨H, hNF, hAb, hU⟩ := exists_narrowRayClassField F hm
  have : NumberField H := hNF
  have : IsAbelianGalois K H := hAb
  have hb : (globalArtin H (signIdeleClass ε)) ^ 2 = 1 := by
    rw [← map_pow]
    apply (MonoidHom.mem_ker (f := globalArtin H)).mp
    rw [ker_globalArtin (K := K) (L := H), hU]
    exact signIdeleClass_sq_mem ε m
  obtain ⟨w, hwS, hwprime, hwFrob⟩ :=
    exists_degreeOne_isFrobeniusAt_of_sq_eq_one
      (K := K) (L := H) (S ∪ FinitePlace.modulusSupport m) hb
  let v := FinitePlace.below (K := K) w
  have hvS : v ∉ S := fun hv => hwS (Finset.mem_union_left _ hv)
  have hvSupport : v ∉ FinitePlace.modulusSupport m :=
    fun hv => hwS (Finset.mem_union_right _ hv)
  have hvCoprime : IsCoprime v.asIdeal m :=
    (FinitePlace.isCoprime_iff_modulusExponent_eq_zero hm v).mpr
      (not_ne_iff.mp ((FinitePlace.mem_modulusSupport).not.mp hvSupport))
  have : w.asIdeal.LiesOver v.asIdeal := FinitePlace.liesOver_below w
  exact ⟨v, hvS, hwprime,
    (isFrobeniusAt_globalArtin_signIdeleClass_iff hU ε hvCoprime w).mp hwFrob⟩
omit [NumberField.IsTotallyReal K] in
theorem globalArtin_signIdeleClass_eq_one_or_isConj {H : Type*} [Field H] [NumberField H]
    [Algebra K H] [IsAbelianGalois K H] {ε : InfinitePlace K → ℤˣ} {w : InfinitePlace K}
    (hε : ∀ w' : InfinitePlace K, w' ≠ w → ε w' = 1) (ρ : H →+* ℂ)
    [(InfinitePlace.mk ρ).LiesOver w] :
    globalArtin H (signIdeleClass ε) = 1 ∨
      ComplexEmbedding.IsConj ρ (globalArtin H (signIdeleClass ε)) := by
  classical
  let x := Units.map (Int.castRingHom w.Completion : ℤ →* w.Completion) (ε w)
  have hsign : signIdele ε = NumberField.IdeleGroup.ofCompletion (𝓞 K) K w x := by
    rw [signIdele, Finset.prod_eq_single w]
    · intro w' _ hw'
      rw [hε w' hw']
      simp
    · simp
  have hclass : signIdeleClass ε = NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K w x := by
    rw [signIdeleClass, hsign, NumberField.IdeleClassGroup.ofCompletion_apply]
  rw [hclass]
  exact globalArtin_ofCompletion_eq_one_or_isConj w ρ x
end SIC
end
end
