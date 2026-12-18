import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part011
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Hecke
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloCoeffs
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.PSeries
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part002
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part008
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part010
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

-- RayMertens
section
/-!
# Mertens comparison for degree-one prime ideals

The input from CMGold is its absolutely convergent logarithm of the Dedekind
zeta function and the elementary bound on the sum of vm in one norm layer.
The unsmoothing uses two evaluations of the logarithm at real points.
-/
open NumberField CMGold Filter Topology
open scoped Classical
noncomputable section
namespace Seven

variable (K : Type) [Field K] [NumberField K]

def mertensCoeff (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else (∑ I ∈ idealLayer K n, vm I) / Real.log n

lemma mertensCoeff_nonneg (n : ℕ) : 0 ≤ mertensCoeff K n := by
  unfold mertensCoeff
  split
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun I _ => vm_nonneg I)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))

lemma mertensCoeff_complex (n : ℕ) :
    (mertensCoeff K n : ℂ) = qLogCoeff (idealOne K) n := by
  by_cases hn : n ≤ 1
  · simp [mertensCoeff, qLogCoeff, hn]
  simp only [mertensCoeff, qLogCoeff, hn, ite_false, qPrimeCoeff, Complex.ofReal_div,
    Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  rw [idealOne_apply (mem_idealLayer.mp hI).1, mul_one]

lemma mertensCoeff_hasSum {σ : ℝ} (hs : 1 < σ) :
    HasSum (fun n : ℕ => mertensCoeff K n / (n : ℝ) ^ σ)
      (Real.log ‖dedekindZeta K (σ : ℂ)‖) := by
  have hr : 1 < (σ : ℂ).re := hs
  have he := LSeries_qDirCoeff_eq_exp_qLogCoeff (norm_idealOne_le_one (K := K)) hr
  rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_dedekindZeta] at he
  rw [he, Complex.norm_exp, Real.log_exp]
  have hsum : Summable (LSeries.term (qLogCoeff (idealOne K)) (σ : ℂ)) :=
    LSeriesSummable_qLogCoeff norm_idealOne_le_one hr
  convert! Complex.reCLM.hasSum hsum.hasSum using 1
  funext n
  change _ = (LSeries.term _ _ n).re
  by_cases hn : n = 0
  · simp [hn, mertensCoeff, LSeries.term]
  rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← mertensCoeff_complex,
    ← Complex.ofReal_div, Complex.ofReal_re]

private lemma mertens_cutoff_point {R : ℝ} (hR : 0 < R) (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hzero : n = 0 → b = 0) :
    |(if n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊ then b / n else 0) -
      b / (n : ℝ) ^ (1 + 1 / R)| ≤
      3 * (b / (n : ℝ) ^ (1 + 1 / (2*R)) - b / (n : ℝ) ^ (1 + 1 / R)) := by
  by_cases hn : n = 0
  · simp [hzero hn]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) < n := by linarith
  let u := (n : ℝ) ^ (1 / (2*R))
  have hu : 1 ≤ u := Real.one_le_rpow hn1 (by positivity)
  have hup : 0 < u := by linarith
  have h2 : (n : ℝ) ^ (1 + 1 / R) = n * u^2 := by
    rw [Real.rpow_add hn0, Real.rpow_one]
    unfold u
    rw [sq, ← Real.rpow_add hn0, show 1 / (2 * R) + 1 / (2 * R) = 1 / R by ring]
  have h1 : (n : ℝ) ^ (1 + 1 / (2 * R)) = n * u := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  have hh : (Real.exp R) ^ (1 / (2*R)) = Real.exp (1/2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      show R * (1 / (2 * R)) = 1 / 2 by field_simp]
  have he : |(if n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊ then u^2 else 0) - 1| ≤ 3*(u-1) := by
    simp only [Finset.mem_Icc, and_iff_right hn', Nat.le_floor_iff (Real.exp_pos _).le]
    split
    · rename_i h
      have hle := Real.rpow_le_rpow hn0.le h (show 0 ≤ 1 / (2 * R) by positivity)
      rw [hh] at hle
      have hsq : Real.exp (1/2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hu2 : u ≤ 2 := hle.trans (by nlinarith [Real.exp_one_lt_three])
      rw [abs_of_nonneg (by nlinarith : 0 ≤ u^2 - 1)]
      nlinarith
    · rename_i h
      have hle := Real.rpow_le_rpow (Real.exp_pos _).le (le_of_not_ge h)
        (show 0 ≤ 1 / (2 * R) by positivity)
      rw [hh] at hle
      have hu2 : 1/2+1 ≤ u := (Real.add_one_le_exp _).trans hle
      norm_num
      linarith
  rw [h2, h1]
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ b / ((n : ℝ)*u^2) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ b / ((n : ℝ)*u^2) by positivity), ← abs_mul,
    abs_of_nonneg (show 0 ≤ b / ((n : ℝ)*u^2) by positivity)] at he'
  convert! he' using 1
  · congr 1
    split <;> field_simp
    ring
  · field_simp

def mertensLog (R : ℝ) : ℝ :=
  Real.log ‖dedekindZeta K ((1 + 1 / R : ℝ) : ℂ)‖

lemma mertens_cutoff {R : ℝ} (hR : 0 < R) :
    |(∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, mertensCoeff K n / (n : ℝ)) -
      mertensLog K R| ≤ 3 * (mertensLog K (2*R) - mertensLog K R) := by
  let S := Finset.Icc 1 ⌊Real.exp R⌋₊
  have hi : HasSum (fun n => if n ∈ S then mertensCoeff K n / (n : ℝ) else 0)
      (∑ n ∈ S, mertensCoeff K n / (n : ℝ)) := by
    rw [show (∑ n ∈ S, mertensCoeff K n / (n : ℝ)) =
        ∑ n ∈ S, if n ∈ S then mertensCoeff K n / (n : ℝ) else 0 from
        Finset.sum_congr rfl (fun n hn => (ite_eq_left hn).symm)]
    exact hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
  have hs := mertensCoeff_hasSum K (show 1 < 1 + 1 / R by exact lt_add_of_pos_right _ (by positivity))
  have hw := mertensCoeff_hasSum K
    (show 1 < 1 + 1 / (2 * R) by exact lt_add_of_pos_right _ (by positivity))
  have hp (n : ℕ) := abs_le.mp (mertens_cutoff_point hR n (mertensCoeff_nonneg K n)
    (fun hn => by simp [hn, mertensCoeff]))
  exact abs_le.mpr ⟨hasSum_le (fun n => (hp n).1) (((hw.sub hs).mul_left 3).neg) (hi.sub hs),
    hasSum_le (fun n => (hp n).2) (hi.sub hs) ((hw.sub hs).mul_left 3)⟩

lemma mertensLog_tendsto :
    Tendsto (fun R => mertensLog K R - Real.log R) atTop
      (𝓝 (Real.log ‖(dedekindZeta_residue K : ℂ)‖)) := by
  have ht : Tendsto (fun R : ℝ => 1 + 1 / R) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [one_div, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact lt_add_of_pos_right (1 : ℝ) (one_div_pos.mpr hR)
  have hr : ‖(dedekindZeta_residue K : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  apply ((((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp ht).norm).log hr).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hσ : 1 < ((1 + 1 / R : ℝ) : ℂ).re := lt_add_of_pos_right _ (one_div_pos.mpr hR)
  have hn : dedekindZeta K ((1 + 1 / R : ℝ) : ℂ) ≠ 0 := by
    rw [← LSeries_qRepCount_eq_dedekindZeta, ← qDirCoeff_idealOne,
      LSeries_qDirCoeff_eq_exp_qLogCoeff norm_idealOne_le_one hσ]
    exact Complex.exp_ne_zero _
  simp only [Function.comp_apply, mertensLog, norm_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hR)]
  rw [Real.log_mul (one_div_pos.mpr hR).ne' (norm_ne_zero_iff.mpr hn),
    Real.log_div one_ne_zero hR.ne', Real.log_one]
  ring

theorem mertens_all_powers :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      |(∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, mertensCoeff K n / (n : ℝ)) -
        Real.log R| ≤ C := by
  let c := Real.log ‖(dedekindZeta_residue K : ℂ)‖
  have he : ∀ᶠ R : ℝ in atTop, |mertensLog K R - Real.log R - c| < 1 := by
    simpa only [Real.dist_eq] using (mertensLog_tendsto K).eventually
      (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨x, hx⟩ := eventually_atTop.1 he
  refine ⟨|c| + 10 + 3*Real.log 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop x, eventually_gt_atTop (0 : ℝ)] with R hRx hR
  have h1 := abs_lt.mp (hx R hRx)
  have h2 := abs_lt.mp (hx (2*R) (by linarith))
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hR.ne'] at h2
  have hh := abs_le.mp (mertens_cutoff K hR)
  exact abs_le.mpr ⟨by linarith [neg_le_abs c], by linarith [le_abs_self c]⟩

/-- Only prime powers occur in the logarithm.  This argument follows
    CMGold.CycloCoeffs and does not require a cyclotomic field. -/
lemma mertensCoeff_le (n : ℕ) :
    mertensCoeff K n ≤ (deg K : ℝ) / Real.log 2 * ArithmeticFunction.vonMangoldt n := by
  have hb : 0 ≤ (deg K : ℝ) / Real.log 2 * ArithmeticFunction.vonMangoldt n :=
    mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
  unfold mertensCoeff
  split
  · exact hb
  rename_i hn
  by_cases hp : IsPrimePow n
  · have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlo : Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hp]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.minFac_prime
        (show n ≠ 1 by omega)).two_le)
    refine ((div_le_iff₀ hl).mpr (sum_idealLayer_vm_le (K := K) n)).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.log 2)]
    exact mul_le_mul_of_nonneg_left hlo (by positivity)
  · have hz : ∑ I ∈ idealLayer K n, vm I = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      by_contra hv
      have hpp : IsPrimePow I := by
        by_contra h
        exact hv (by rw [vm, dite_eq_right h])
      obtain ⟨P, k, hP, hk, rfl⟩ := hpp
      have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
      obtain ⟨q, j, hj, _, hq, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
      apply hp
      rw [← (mem_idealLayer.mp hI).2, map_pow, he]
      exact (hq.isPrimePow.pow hj.ne').pow hk.ne'
    rw [hz, zero_div]
    exact hb

lemma mertens_nonprime_summable :
    Summable fun n : ℕ => (if n.Prime then 0 else mertensCoeff K n) / (n : ℝ) := by
  have hh := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  refine Summable.of_nonneg_of_le (fun n => div_nonneg ?_ (Nat.cast_nonneg n)) ?_
    (hh.mul_left ((deg K : ℝ) / Real.log 2))
  · split
    · exact le_rfl
    · exact mertensCoeff_nonneg K n
  intro n
  have he : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      ArithmeticFunction.vonMangoldt n :=
    Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod 1) = 0} from Subsingleton.elim _ _) _
  simp only [he, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  split
  · simp
  · exact mertensCoeff_le K n

def oneDegreePrimes (R : ℝ) : Finset (Ideal (𝓞 K)) :=
  (idealBall K ⌊Real.exp R⌋₊).filter (fun I => (Ideal.absNorm I).Prime)

lemma mem_oneDegreePrimes {I : Ideal (𝓞 K)} {R : ℝ} :
    I ∈ oneDegreePrimes K R ↔
      (Ideal.absNorm I).Prime ∧ (Ideal.absNorm I : ℝ) ≤ Real.exp R := by
  simp only [oneDegreePrimes, Finset.mem_filter, mem_idealBall,
    Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · rintro ⟨hp, he⟩
    exact ⟨⟨fun h => hp.ne_zero (by rw [h, map_zero]), he⟩, hp⟩

lemma prime_of_prime_norm {I : Ideal (𝓞 K)} (hp : (Ideal.absNorm I).Prime) :
    Prime I :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (Ideal.irreducible_of_irreducible_absNorm
    (Nat.irreducible_iff_prime.mpr (Nat.prime_iff.mp hp)))

lemma mertensCoeff_at_prime {n : ℕ} (hp : n.Prime) :
    mertensCoeff K n = ((idealLayer K n).card : ℝ) := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
  have he (I : Ideal (𝓞 K)) (h : I ∈ idealLayer K n) : vm I = Real.log n := by
    have heq := (mem_idealLayer.mp h).2
    rw [vm_prime (prime_of_prime_norm K (heq.symm ▸ hp)), heq]
  rw [mertensCoeff, ite_eq_right (not_le.mpr hp.one_lt), Finset.sum_congr rfl he,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel_right₀ _ hlog.ne']

lemma oneDegreePrimes_sum (R : ℝ) :
    (∑ I ∈ oneDegreePrimes K R, 1 / (Ideal.absNorm I : ℝ)) =
     ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, (if n.Prime then mertensCoeff K n else 0) / n := by
  rw [oneDegreePrimes, Finset.sum_filter, sum_idealBall_eq_sum_norm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_congr rfl (show ∀ I ∈ idealLayer K n,
    (if (Ideal.absNorm I).Prime then 1 / (Ideal.absNorm I : ℝ) else 0) =
    if n.Prime then 1 / (n : ℝ) else 0 from fun I h => by rw [(mem_idealLayer.mp h).2])]
  split
  · rename_i hp
    rw [mertensCoeff_at_prime K hp, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  · simp

theorem mertens_oneDegree :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      |(∑ I ∈ oneDegreePrimes K R, 1 / (Ideal.absNorm I : ℝ)) - Real.log R| ≤ C := by
  obtain ⟨C,hC,he⟩ := mertens_all_powers K
  let f : ℕ → ℝ := fun n => (if n.Prime then 0 else mertensCoeff K n) / n
  have hf (n : ℕ) : 0 ≤ f n := by
    exact div_nonneg (by split; exact le_rfl; exact mertensCoeff_nonneg K n) (Nat.cast_nonneg _)
  refine ⟨C + ∑' n, f n, add_pos_of_pos_of_nonneg hC (tsum_nonneg hf), ?_⟩
  filter_upwards [he] with R h
  have hh := (mertens_nonprime_summable K).sum_le_tsum (Finset.Icc 1 ⌊Real.exp R⌋₊)
    (fun n _ => hf n)
  have heq : (∑ I ∈ oneDegreePrimes K R, 1 / (Ideal.absNorm I : ℝ)) +
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, f n) =
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, mertensCoeff K n / (n : ℝ) := by
    rw [oneDegreePrimes_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by unfold f; split <;> simp
  have hn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, f n := Finset.sum_nonneg fun n _ => hf n
  change (∑ n ∈ Finset.Icc 1 ⌊Real.exp R⌋₊, f n) ≤ ∑' n, f n at hh
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

def oneDegreeBand (R₀ R₁ : ℝ) : Finset (Ideal (𝓞 K)) :=
  oneDegreePrimes K R₁ \ oneDegreePrimes K R₀

lemma mem_oneDegreeBand {I : Ideal (𝓞 K)} {R₀ R₁ : ℝ} :
    I ∈ oneDegreeBand K R₀ R₁ ↔ (Ideal.absNorm I).Prime ∧
      Real.exp R₀ < Ideal.absNorm I ∧ (Ideal.absNorm I : ℝ) ≤ Real.exp R₁ := by
  simp only [oneDegreeBand, Finset.mem_sdiff, mem_oneDegreePrimes, ← not_le]
  tauto

theorem mertens_oneDegreeBand :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R₀ : ℝ in atTop, ∀ R₁ : ℝ, R₀ ≤ R₁ →
      |(∑ I ∈ oneDegreeBand K R₀ R₁, 1 / (Ideal.absNorm I : ℝ)) -
        Real.log (R₁/R₀)| ≤ C := by
  obtain ⟨C, hC, he⟩ := mertens_oneDegree K
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with R₀ h0 hp
  intro R₁ h1
  have hsub : oneDegreePrimes K R₀ ⊆ oneDegreePrimes K R₁ := by
    intro I hI
    obtain ⟨h, h'⟩ := (mem_oneDegreePrimes K).mp hI
    exact (mem_oneDegreePrimes K).mpr ⟨h, h'.trans (Real.exp_le_exp.mpr h1)⟩
  rw [oneDegreeBand, Finset.sum_sdiff_eq_sub hsub,
    Real.log_div (hp.trans_le h1).ne' hp.ne']
  have h := abs_le.mp (hR R₀ h0)
  have h' := abs_le.mp (hR R₁ (h0.trans h1))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Split

lemma mertensCoeff_seven [IsCyclotomicExtension {7} ℚ K] {p : ℕ} (hp : p.Prime) :
    mertensCoeff K p = (if p = 7 then 1 else 0 : ℝ) +
      (if p ≡ 1 [MOD 7] then 6 else 0) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [mertensCoeff, ite_eq_right (not_le.mpr hp.one_lt), div_eq_iff hlog.ne']
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, sum_idealLayer_vm_eq K 7,
    ArithmeticFunction.vonMangoldt_apply_prime hp, Complex.ofReal_mul]
  congr 1
  by_cases h7 : p = 7
  · subst p
    have hn : ¬ 7 ≡ 1 [MOD 7] := by decide
    have hz : ((7:ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    simp only [hz, MulChar.map_zero, Finset.sum_const_zero, add_zero, ite_true,
      ite_eq_right hn, Complex.ofReal_one]
  have hu : IsUnit (p : ZMod 7) := (ZMod.isUnit_iff_coprime p 7).mpr
    (hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7))
  have hs := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ 7))
    (fun χ => χ (p : ZMod 7)) (Finset.mem_univ 1)
  rw [MulChar.one_apply hu, DirichletCharacter.sum_characters_eq] at hs
  have he : (p : ZMod 7) = 1 ↔ p ≡ 1 [MOD 7] := by
    simpa using ZMod.natCast_eq_natCast_iff p 1 7
  rw [hs, ite_eq_right h7, zero_add]
  simp only [he, show Nat.totient 7 = 6 from Nat.totient_prime (by decide : Nat.Prime 7)]
  split <;> norm_num

def splitRange (Z : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊Z⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD 7]

lemma mem_splitRange {p : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) :
    p ∈ splitRange Z ↔ p.Prime ∧ p ≡ 1 [MOD 7] ∧ (p:ℝ) ≤ Z := by
  simp only [splitRange, Finset.mem_filter, Finset.mem_Ioc, Nat.le_floor_iff hZ]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩, fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

lemma oneDegreePrimes_seven [IsCyclotomicExtension {7} ℚ K] {R : ℝ}
    (hR : 7 ≤ Real.exp R) :
    (∑ I ∈ oneDegreePrimes K R, 1 / (Ideal.absNorm I : ℝ)) =
      1 / 7 + 6 * ∑ p ∈ splitRange (Real.exp R), 1 / (p : ℝ) := by
  rw [oneDegreePrimes_sum, splitRange, Finset.sum_filter, Finset.mul_sum]
  have h7 : 7 ∈ Finset.Ioc 0 ⌊Real.exp R⌋₊ := by
    exact Finset.mem_Ioc.mpr ⟨by decide, (Nat.le_floor_iff (Real.exp_pos _).le).mpr
      (by norm_num; exact hR)⟩
  have he : (1:ℝ)/7 = ∑ p ∈ Finset.Ioc 0 ⌊Real.exp R⌋₊, if p = 7 then
      1 / (p : ℝ) else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left h7]; norm_num
  have hset : Finset.Icc 1 ⌊Real.exp R⌋₊ = Finset.Ioc 0 ⌊Real.exp R⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset, he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, mertensCoeff_seven K hp]
    simp only [hp, true_and]
    split_ifs <;> ring
  · have hn : p ≠ 7 := fun h => hp (h ▸ (by decide : Nat.Prime 7))
    simp [hp, hn]

theorem mertens_splitRange :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
      |6 * (∑ p ∈ splitRange Z, 1 / (p : ℝ)) - Real.log (Real.log Z)| ≤ C := by
  let _ : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  obtain ⟨C,hC,he⟩ := mertens_oneDegree (CyclotomicField 7 ℚ)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually he, eventually_ge_atTop (7 : ℝ)] with Z h hZ
  have hlog := Real.exp_log (show 0 < Z by linarith)
  rw [oneDegreePrimes_seven _ (by rw [hlog]; exact hZ), hlog] at h
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

def splitLevel (N : ℕ) (Z : ℝ) : Finset ℕ := (splitRange Z).filter (N < ·)

lemma splitLevel_data {N : ℕ} {Z : ℝ} (hN : 7 ≤ N) (p : ℕ) (hp : p ∈ splitLevel N Z) :
    p.Prime ∧ 7 < p ∧ p ≡ 1 [MOD 7] ∧ ¬p ∣ N := by
  have h := Finset.mem_filter.mp hp
  have h' := (Finset.mem_filter.mp h.1).2
  exact ⟨h'.1,hN.trans_lt h.2,h'.2,fun hd => (not_le.mpr h.2)
    (Nat.le_of_dvd (by omega) hd)⟩

lemma splitLevel_missing {N : ℕ} {Z : ℝ} {T : Finset ℕ}
    (hs : T ⊆ splitLevel N Z) (hc : (splitLevel N Z).card ≤ T.card + 1) :
    T ⊆ splitRange Z ∧ (splitRange Z \ T).card ≤ N + 1 := by
  have hsub : splitLevel N Z ⊆ splitRange Z := Finset.filter_subset _ _
  have hlt : splitRange Z \ splitLevel N Z ⊆ Finset.Ioc 0 N := by
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.pos, le_of_not_gt
      (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩))⟩
  have hcard := Finset.card_le_card hlt
  rw [Nat.card_Ioc, Nat.sub_zero, Finset.card_sdiff_of_subset hsub] at hcard
  refine ⟨hs.trans hsub,?_⟩
  rw [Finset.card_sdiff_of_subset (hs.trans hsub)]
  omega

def splitB (T : Finset ℕ) : ℕ := (∏ p ∈ T, p)^3

def splitEta (T : Finset ℕ) : ℝ := (∏ p ∈ T, (1 - 1 / (p : ℝ)))^3

lemma splitE_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith))

lemma splitEta_pos {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) : 0 < splitEta T :=
  pow_pos (Finset.prod_pos fun p h => splitE_pos (hp p h)) _

lemma splitB_pos {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) : 0 < splitB T :=
  pow_pos (Finset.prod_pos fun p h => (hp p h).pos) _

lemma splitB_mul_splitEta {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) :
    (splitB T : ℝ) * splitEta T = ((∏ p ∈ T, (p-1) : ℕ) : ℝ)^3 := by
  rw [splitB, splitEta, Nat.cast_pow, ← mul_pow, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p h => ?_
  rw [Nat.cast_sub (hp p h).one_lt.le, Nat.cast_one, mul_sub, mul_one,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (hp p h).ne_zero)]

lemma splitB_log {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) :
    Real.log (splitB T : ℝ) = 3 * ∑ p ∈ T, Real.log (p : ℝ) := by
  rw [splitB, Nat.cast_pow, Nat.cast_prod, Real.log_pow,
    Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
  norm_num

lemma splitE_log {p : ℕ} (hp : p.Prime) :
    0 ≤ -Real.log (1 - 1 / (p : ℝ)) - 1/p ∧
    -Real.log (1 - 1 / (p : ℝ)) - 1/p ≤ 2 * (1 / (p : ℝ)^2) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hl := splitE_pos hp
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hl)
  rw [Real.log_inv] at hu
  constructor
  · linarith [Real.log_le_sub_one_of_pos hl]
  calc
    _ ≤ (1 - 1 / (p : ℝ))⁻¹ - 1 - 1/p := by linarith
    _ = 1 / ((p:ℝ) * (p - 1)) := by
      rw [show 1-1/(p:ℝ) = (p - 1)/p by field_simp]
      field_simp
      ring
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

lemma splitEta_log {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) :
    0 ≤ -Real.log (splitEta T) - 3 * ∑ p ∈ T, 1 / (p:ℝ) ∧
    -Real.log (splitEta T) - 3 * (∑ p ∈ T, 1 / (p:ℝ)) ≤
      6 * ∑' n : ℕ, 1 / (n:ℝ)^2 := by
  rw [splitEta, Real.log_pow, Real.log_prod (fun p h => (splitE_pos (hp p h)).ne')]
  have h0 := Finset.sum_nonneg (s := T) (fun p h => (splitE_log (hp p h)).1)
  have h1 := Finset.sum_le_sum (s := T) (fun p h => (splitE_log (hp p h)).2)
  have h2 := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum T
    (fun n _ => by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h0 h1
  rw [← Finset.mul_sum] at h1
  push_cast
  constructor <;> linarith

theorem mertens_splitLevel (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ T : Finset ℕ, T ⊆ splitLevel N Z →
      (splitLevel N Z).card ≤ T.card + 1 →
      |6 * (∑ p ∈ T, 1 / (p : ℝ)) - Real.log (Real.log Z)| ≤ C := by
  obtain ⟨C,hC,he⟩ := mertens_splitRange
  refine ⟨C + 6*((N:ℝ)+1), by positivity, ?_⟩
  filter_upwards [he] with Z hZ
  intro T hT hc
  obtain ⟨hs, hm⟩ := splitLevel_missing hT hc
  have hlo : 0 ≤ ∑ p ∈ splitRange Z \ T, 1 / (p:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hhi : (∑ p ∈ splitRange Z \ T, 1 / (p:ℝ)) ≤ (N:ℝ)+1 := by
    calc
      _ ≤ ∑ _ ∈ splitRange Z \ T, (1:ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hh : 1 ≤ p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1.one_lt.le
        exact one_div_le_one_div_of_le (by norm_num) (Nat.one_le_cast.mpr hh) |>.trans_eq
          (one_div_one : (1:ℝ)/1 = 1)
      _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hm
  rw [Finset.sum_sdiff_eq_sub hs] at hlo hhi
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hZ).1], by linarith [(abs_le.mp hZ).2]⟩

/-- Uniform in the possible deletion of a single split prime. -/
theorem splitEta_eventually (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ T : Finset ℕ,
      T ⊆ splitLevel N Z → (splitLevel N Z).card ≤ T.card + 1 →
      c ≤ splitEta T * Real.sqrt (Real.log Z) ∧ splitEta T * Real.sqrt (Real.log Z) ≤ C := by
  obtain ⟨C,hC,he⟩ := mertens_splitLevel N
  let D := 6 * ∑' n : ℕ, 1 / (n:ℝ)^2
  refine ⟨Real.exp (-(C/2 + D)), Real.exp (C/2), Real.exp_pos _, Real.exp_pos _, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1:ℝ)] with Z h hZ
  intro T ht hc
  have hp (p : ℕ) (h : p ∈ T) := (Finset.mem_filter.mp (Finset.mem_filter.mp (ht h)).1).2.1
  have hh := splitEta_log hp
  have hs := abs_le.mp (h T ht hc)
  have hsqrt : 0 < Real.sqrt (Real.log Z) := Real.sqrt_pos_of_pos (Real.log_pos hZ)
  have hr : - (C/2+D) ≤ Real.log (splitEta T * Real.sqrt (Real.log Z)) ∧
      Real.log (splitEta T * Real.sqrt (Real.log Z)) ≤ C/2 := by
    rw [Real.log_mul (splitEta_pos hp).ne' hsqrt.ne', Real.log_sqrt (Real.log_pos hZ).le]
    unfold D
    constructor <;> linarith
  have hp' := mul_pos (splitEta_pos hp) hsqrt
  exact ⟨(Real.exp_le_exp.mpr hr.1).trans_eq (Real.exp_log hp'),
    (Real.exp_log hp').symm.trans_le (Real.exp_le_exp.mpr hr.2)⟩

theorem splitB_eventually (N : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ T : Finset ℕ, T ⊆ splitLevel N Z →
      (splitLevel N Z).card ≤ T.card + 1 →
      Z / 4 ≤ Real.log (splitB T : ℝ) ∧ Real.log (splitB T : ℝ) ≤ Z := by
  have hlim : Tendsto (fun Z => (∑ p ∈ splitRange Z, Real.log (p:ℝ)) / Z)
      atTop (𝓝 ((6:ℝ)⁻¹)) := by
    simpa only [splitRange, show Nat.totient 7 = 6 from Nat.totient_prime (by decide : Nat.Prime 7),
      Nat.cast_ofNat] using Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
        (by decide : Nat.Coprime 1 7)
  have hlim' : Tendsto (fun Z => ((N:ℝ)+1) * (Real.log Z / Z)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul ((N:ℝ) + 1)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hlim.eventually (lt_mem_nhds (show (1:ℝ)/8 < 6⁻¹ by norm_num)),
    hlim.eventually (gt_mem_nhds (show (6:ℝ)⁻¹ < 1/3 by norm_num)),
    hlim'.eventually (gt_mem_nhds (show (0:ℝ) < 1/24 by norm_num))]
    with Z hZ hlow high herr
  have hz : 0 < Z := by linarith
  rw [← mul_div_assoc] at herr
  have hlow' := (lt_div_iff₀ hz).mp hlow
  have high' := (div_lt_iff₀ hz).mp high
  have herr' := (div_lt_iff₀ hz).mp herr
  intro T ht hc
  obtain ⟨hs, hm⟩ := splitLevel_missing ht hc
  have hp (p : ℕ) (h : p ∈ splitRange Z) := (mem_splitRange hz.le).mp h
  have hlo : 0 ≤ ∑ p ∈ splitRange Z \ T, Real.log (p:ℝ) :=
    Finset.sum_nonneg fun p h => Real.log_nonneg (Nat.one_le_cast.mpr
      (hp p (Finset.mem_sdiff.mp h).1).1.one_lt.le)
  have hhi : (∑ p ∈ splitRange Z \ T, Real.log (p:ℝ)) ≤ ((N:ℝ)+1)*Real.log Z := by
    calc
      _ ≤ ∑ _ ∈ splitRange Z \ T, Real.log Z := Finset.sum_le_sum fun p h =>
        Real.log_le_log (Nat.cast_pos.mpr (hp p (Finset.mem_sdiff.mp h).1).1.pos)
          (hp p (Finset.mem_sdiff.mp h).1).2.2
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.log_pos hZ).le
  rw [Finset.sum_sdiff_eq_sub hs] at hlo hhi
  rw [splitB_log (fun p h => (hp p (hs h)).1)]
  constructor <;> linarith

def splitScale (Y : ℕ) : ℝ := (Real.log (Y:ℝ)) ^ (1/240:ℝ)

theorem splitScale_atTop : Tendsto splitScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1/240:ℝ))).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma splitScale_sq {Y : ℕ} (hY : 1 < Y) :
    splitScale Y ^ 2 = (Real.log (Y : ℝ)) ^ (1/120 : ℝ) := by
  rw [splitScale, sq, ← Real.rpow_add (Real.log_pos (by exact_mod_cast hY))]
  norm_num

theorem splitScale_bounds (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ T : Finset ℕ,
      T ⊆ splitLevel N (splitScale Y) → (splitLevel N (splitScale Y)).card ≤ T.card + 1 →
      (splitScale Y / 4 ≤ Real.log (splitB T : ℝ) ∧ Real.log (splitB T : ℝ) ≤ splitScale Y) ∧
      c ≤ splitEta T * Real.sqrt (Real.log (Real.log (Y:ℝ))) ∧
      splitEta T * Real.sqrt (Real.log (Real.log (Y:ℝ))) ≤ C := by
  obtain ⟨c,C,hc,hC,he⟩ := splitEta_eventually N
  let d := Real.sqrt (1/240:ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨c/d,C/d, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1, splitScale_atTop.eventually he,
    splitScale_atTop.eventually (splitB_eventually N)] with Y hY h hB
  intro T ht hm
  have hlog : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast hY)
  have hη := h T ht hm
  rw [splitScale, Real.log_rpow hlog, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/240)] at hη
  refine ⟨hB T ht hm, (div_le_iff₀ hd).mpr (hη.1.trans_eq ?_),
    (le_div_iff₀ hd).mpr (le_trans (le_of_eq ?_) hη.2)⟩ <;> unfold d <;> ring

theorem splitScale_level_norm (N W : ℕ) (hW : 0 < W) :
    ∀ᶠ Y : ℕ in atTop,
      (↑(W * (∏ p ∈ splitLevel N (splitScale Y), p)^6) : ℝ) ≤
        Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) := by
  filter_upwards [eventually_gt_atTop 1, splitScale_atTop.eventually (splitB_eventually N),
    splitScale_atTop.eventually (eventually_ge_atTop 3),
    splitScale_atTop.eventually (eventually_ge_atTop (Real.log W))] with Y hY hB h3 hw
  let S := splitLevel N (splitScale Y)
  have h : Real.log (splitB S : ℝ) ≤ splitScale Y :=
    (hB S (Finset.Subset.refl _) (Nat.le_succ S.card)).2
  have hp : 0 < splitB S :=
    splitB_pos (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1)
  have he : (∏ p ∈ S,p)^6 = splitB S ^ 2 := by rw [splitB, ← pow_mul]
  change (↑(W * (∏ p ∈ S,p)^6) : ℝ) ≤ _
  rw [he, Nat.cast_mul, Nat.cast_pow, ← splitScale_sq hY]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  nlinarith

end Split
end Seven
end

namespace Seven
noncomputable section

def shellSplitBase (m : ℕ) (z : O) : ℕ := 7 + (frozenLevel m).absNorm + nrm z

def shellSplit (m : ℕ) (z : O) (T : ℕ) : Finset ℕ :=
  splitLevel (shellSplitBase m z) (splitScale (shellY T))

theorem shellSplit_allowed (m : ℕ) {z : O} (hz : z ≠ 0) (T : ℕ) :
    splitAllowed m z (shellSplit m z T) := by
  intro p hp
  have hn : 7 ≤ shellSplitBase m z := by unfold shellSplitBase; omega
  obtain ⟨hh,h7,hr,_⟩ := splitLevel_data hn p hp
  have hl : shellSplitBase m z < p := (Finset.mem_filter.mp hp).2
  unfold shellSplitBase at hl
  have hw : 0 < (frozenLevel m).absNorm := absNorm_pos (frozenLevel_ne m)
  have hzn : 0 < nrm z := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hz)
  exact ⟨hh,h7,hr,fun h => (not_le.mpr (by omega)) (Nat.le_of_dvd hw h),
    fun h => (not_le.mpr (by omega)) (Nat.le_of_dvd hzn h)⟩

theorem shellSplit_bounds (m : ℕ) {z : O} (hz : z ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      splitAllowed m z (shellSplit m z T) ∧
      (splitCost m (shellSplit m z T) : ℝ) ≤ shellBudget T ∧
      ∀ D : Finset ℕ, D ⊆ shellSplit m z T → (shellSplit m z T).card ≤ D.card + 1 →
      (splitScale (shellY T) / 4 ≤ Real.log (splitB D : ℝ) ∧
        Real.log (splitB D : ℝ) ≤ splitScale (shellY T)) ∧
      c ≤ splitEta D * Real.sqrt (Real.log (Real.log (shellY T:ℝ))) ∧
      splitEta D * Real.sqrt (Real.log (Real.log (shellY T:ℝ))) ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := splitScale_bounds (shellSplitBase m z)
  have hW : 0 < (frozenLevel m).absNorm := absNorm_pos (frozenLevel_ne m)
  have hcost := splitScale_level_norm (shellSplitBase m z) _ hW
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [shellY_tendsto.eventually hcost, shellY_tendsto.eventually h] with T h₁ h₂
  exact ⟨shellSplit_allowed m hz T,h₁,h₂⟩

lemma coneCost_split (W : Ideal O) {D : Finset ℕ} (hp : ∀ p ∈ D, Nat.Prime p) (X : ℕ) :
    coneCost W D X =
      (Nat.card (O ⧸ W)ˣ : ℝ) * (splitB D * splitEta D) * Real.log (X : ℝ) := by
  rw [coneCost, splitB_mul_splitEta hp]

end
end Seven
end

-- UnitGrid
section
open NumberField CMGold Filter
open scoped Classical BigOperators
namespace Seven
noncomputable section

def unitIndices (H : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) H ×ˢ Finset.Icc (0 : ℤ) H

theorem mem_unitIndices {i : ℤ × ℤ} {H : ℕ} :
    i ∈ unitIndices H ↔ (0 ≤ i.1 ∧ i.1 ≤ H) ∧ (0 ≤ i.2 ∧ i.2 ≤ H) := by
  simp only [unitIndices, Finset.mem_product, Finset.mem_Icc]

theorem unitIndices_card (H : ℕ) : (unitIndices H).card = (H + 1)^2 := by
  simp [unitIndices, Finset.card_product, Int.card_Icc, sq]

theorem unitIndices_mono {A B : ℕ} (h : A ≤ B) : unitIndices A ⊆ unitIndices B := by
  intro i hi
  rw [mem_unitIndices] at hi ⊢
  omega

theorem unitIndices_add {A B : ℕ} {i j : ℤ × ℤ} (hi : i ∈ unitIndices A)
    (hj : j ∈ unitIndices B) : i + j ∈ unitIndices (A + B) := by
  rw [mem_unitIndices] at hi hj ⊢
  rw [Prod.fst_add, Prod.snd_add]
  omega

def unitGridConst : ℝ :=
  max 1 (max (max (house (realUnit₁ : K)) (house (realUnit₂ : K)))
    (max (cubicHeight realUnit₁) (cubicHeight realUnit₂)))

lemma unitGridConst_one : 1 ≤ unitGridConst := le_max_left _ _
lemma unitGridConst_pos : 0 < unitGridConst := zero_lt_one.trans_le unitGridConst_one

def unitIndexCost (m : ℕ) : ℝ := 100000000 * m * unitGridConst

theorem unitIndexCost_pos {m : ℕ} (hm : 0 < m) : 0 < unitIndexCost m :=
  mul_pos (by positivity) unitGridConst_pos

def unitRadius (m T : ℕ) : ℕ := ⌊Real.log T / unitIndexCost m⌋₊
def unitSquare (m T : ℕ) := unitIndices (unitRadius m T)
def unitSquare₂ (m T : ℕ) := unitIndices (unitRadius m T + unitRadius m T)
def unitPool (m T : ℕ) := (unitSquare m T).image fun i => (unitScale m i : O)

lemma unitSquare_sub (m T : ℕ) : unitSquare m T ⊆ unitSquare₂ m T :=
  unitIndices_mono (Nat.le_add_right _ _)

lemma unitSquare_add {m T : ℕ} {a i : ℤ × ℤ} (ha : a ∈ unitSquare m T)
    (hi : i ∈ unitSquare m T) : i + a ∈ unitSquare₂ m T := unitIndices_add hi ha

lemma unitSquare_card (m T : ℕ) : (unitSquare m T).card = (unitRadius m T + 1)^2 :=
  unitIndices_card _

lemma unitSquare₂_card (m T : ℕ) : (unitSquare₂ m T).card ≤ 4 * (unitSquare m T).card := by
  rw [unitSquare_card, unitSquare₂, unitIndices_card]
  rw [show 4 = (2 : ℕ)^2 by decide, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

lemma unitPool_card {m : ℕ} (hm : 0 < m) (T : ℕ) :
    (unitPool m T).card = (unitSquare m T).card :=
  Finset.card_image_of_injective _ (fun _ _ h => unitScale_injective hm (Units.ext h))

lemma unitPool_units (m T : ℕ) : ∀ u ∈ unitPool m T, IsUnit u := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact (unitScale m i).isUnit

lemma unitSquare_size {m : ℕ} (hm : 0 < m) (T : ℕ) :
    (Real.log T / unitIndexCost m)^2 ≤ ((unitSquare m T).card : ℝ) ∧
      ((unitSquare m T).card : ℝ) ≤ (Real.log T / unitIndexCost m + 1)^2 := by
  have hc := unitIndexCost_pos hm
  have hl := Real.log_natCast_nonneg T
  rw [unitSquare_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one, unitRadius]
  exact ⟨pow_le_pow_left₀ (div_nonneg hl hc.le) (Nat.lt_floor_add_one _).le _,
    pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.floor_le (by positivity)) _) _⟩

private lemma unitSquare₂_norm {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : O →+* ℂ)
    (h₁ : ‖σ realUnit₁‖ ≤ unitGridConst) (h₂ : ‖σ realUnit₂‖ ≤ unitGridConst) :
    ‖σ (unitScale m i)‖ ≤ Real.exp (Real.log T / 25000000) := by
  obtain ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩⟩ := mem_unitIndices.mp hi
  let p := i.1.toNat
  let q := i.2.toNat
  have he : unitScale m i = (realUnit₁ ^ p * realUnit₂ ^ q) ^ m := by
    rw [unitScale, unitPair, ← zpow_natCast realUnit₁, ← zpow_natCast realUnit₂]
    simp only [p, q, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]
  have hsum : p + q ≤ 4 * unitRadius m T := by unfold p q; omega
  have hf : (unitRadius m T : ℝ) * unitIndexCost m ≤ Real.log T := by
    rw [← le_div_iff₀ (unitIndexCost_pos hm)]
    exact Nat.floor_le (div_nonneg (Real.log_natCast_nonneg T) (unitIndexCost_pos hm).le)
  have hb : unitGridConst ≤ Real.exp unitGridConst :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [he, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, map_pow, map_mul, map_pow, map_pow, norm_pow, norm_mul,
    norm_pow, norm_pow]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans hb) p)
      (pow_le_pow_left₀ (norm_nonneg _) (h₂.trans hb) q) (by positivity) (by positivity)) m).trans ?_
  rw [← pow_add, ← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul]
  have hc := unitGridConst_pos
  have hsum' : ((p + q : ℕ) : ℝ) ≤ 4 * unitRadius m T := by exact_mod_cast hsum
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum'
    (Nat.cast_nonneg m)) hc.le).trans ?_
  unfold unitIndexCost at hf
  linarith only [hf]

theorem unitSquare₂_conjugates_small {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : K →+* ℂ) :
    ‖σ (unitScale m i : O)‖ ≤ Real.exp (Real.log T / 25000000) :=
  unitSquare₂_norm hm hi (σ.comp (algebraMap O K))
    ((norm_embedding_le_house _ σ).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
    ((norm_embedding_le_house _ σ).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))

theorem unitSquare₂_height_small {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) :
    cubicHeight (unitScale m i) ≤ Real.exp (Real.log T / 25000000) := by
  have h₁ : cubicHeight realUnit₁ ≤ unitGridConst :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₂ : cubicHeight realUnit₂ ≤ unitGridConst :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  simp only [cubicHeight, max_le_iff] at h₁ h₂ ⊢
  exact ⟨unitSquare₂_norm hm hi _ h₁.1 h₂.1, unitSquare₂_norm hm hi _ h₁.2.1 h₂.2.1,
    unitSquare₂_norm hm hi _ h₁.2.2 h₂.2.2⟩

lemma unitGrid_exp_le (T : ℕ) : Real.exp (Real.log T / 25000000) ≤ Real.exp (Real.log T / 8) :=
  Real.exp_le_exp.mpr (by linarith only [Real.log_natCast_nonneg T])

theorem unitSquare₂_conjugates {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : K →+* ℂ) :
    ‖σ (unitScale m i : O)‖ ≤ Real.exp (Real.log T / 8) :=
  (unitSquare₂_conjugates_small hm hi σ).trans (unitGrid_exp_le T)

theorem unitSquare₂_height {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) :
    cubicHeight (unitScale m i) ≤ Real.exp (Real.log T / 8) :=
  (unitSquare₂_height_small hm hi).trans (unitGrid_exp_le T)

theorem unitSquare₂_constant {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (z : O) (σ : K →+* ℂ) :
    ‖σ (unitFrequency m z i)‖ ≤ house (z : K) * Real.exp (Real.log T / 25000000) := by
  rw [unitFrequency, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul]
  exact mul_le_mul (norm_embedding_le_house _ σ)
    (unitSquare₂_conjugates_small hm hi σ) (norm_nonneg _) (house_nonneg _)

/-- A common eighth-root scale to track the different windows. -/
def unitRoom (T : ℕ) := Real.exp (Real.log T / 8)

lemma unitRoom_one (T : ℕ) : 1 ≤ unitRoom T :=
  Real.one_le_exp_iff.mpr (div_nonneg (Real.log_natCast_nonneg T) (by norm_num))

lemma unitRoom_pos (T : ℕ) : 0 < unitRoom T := Real.exp_pos _

lemma unitRoom_pow {T : ℕ} (ht : 0 < T) : unitRoom T ^ 8 = T := by
  rw [unitRoom, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0),
    Real.exp_log (by positivity)]

lemma unitRoom_tendsto : Tendsto unitRoom atTop atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0:ℝ) < 8))

theorem unitSquare₂_card_room {m T : ℕ} (hm : 0 < m) (hT : 2 ≤ unitRoom T) :
    ((unitSquare₂ m T).card : ℝ) ≤ unitRoom T ^ 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 32 ≤ unitIndexCost m := by
    have h₀ := mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 32)
    rw [mul_one] at h₀
    exact h₀.trans ((mul_le_mul_of_nonneg_right (by norm_num : (32 : ℝ) ≤ 100000000)
      (Nat.cast_nonneg m)).trans (le_mul_of_one_le_right (by positivity) unitGridConst_one))
  have hr : (unitRadius m T : ℝ) * 32 ≤ Real.log T := by
    refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
    rw [← le_div_iff₀ (unitIndexCost_pos hm)]
    exact Nat.floor_le (div_nonneg (Real.log_natCast_nonneg T) (unitIndexCost_pos hm).le)
  rw [unitSquare₂, unitIndices_card, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have he : Real.log T / 8 + 1 ≤ unitRoom T := Real.add_one_le_exp _
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem unitSquare₂_frequency {m T : ℕ} (hm : 0 < m) {z : O} (hz : house (z : K) ≤ unitRoom T)
    (σ : K →+* ℂ) (i : ℤ × ℤ) (hi : i ∈ unitSquare₂ m T) :
    ‖σ (unitFrequency m z i)‖ ≤ unitRoom T ^ 2 := by
  rw [unitFrequency, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul, sq]
  exact mul_le_mul ((norm_embedding_le_house _ σ).trans hz)
    (unitSquare₂_conjugates hm hi σ) (norm_nonneg _) (unitRoom_pos _).le

theorem unitSquare₂_inj {m T : ℕ} (hm : 0 < m) {z : O}
    (hz : house (z : K) ≤ unitRoom T) (hT : 2 ≤ unitRoom T)
    {n D : ℕ} (hn : 4 * unitRoom T ^ 4 < n) (hD : (D : ℝ) ≤ unitRoom T ^ 2)
    {s : Finset (ℤ × ℤ)} (hs : s ⊆ unitSquare₂ m T) :
    Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) D) ∧
      Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)) := by
  have hcard : (s.card : ℝ) ≤ unitRoom T ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (unitSquare₂_card_room hm hT)
  have h₁ : 2 * D * unitRoom T ^ 2 < n := by
    refine lt_of_le_of_lt ?_ hn
    nlinarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg (unitRoom T)), sq_nonneg (unitRoom T ^ 2)]
  have h₂ : 4 * s.card * unitRoom T ^ 2 < n := by
    refine lt_of_le_of_lt ?_ hn
    nlinarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg (unitRoom T))]
  have h := principal_grid_moments (x := unitFrequency m z) (sq_nonneg _)
    (fun σ i hi => unitSquare₂_frequency hm hz σ i (hs hi)) h₁ h₂
  exact ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩

theorem unitSquare_inj_eventually (m : ℕ) (hm : 0 < m) (z : O)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℕ in atTop, ∀ n : ℕ, a * T ≤ n →
      ∀ D : ℕ, (D : ℝ) ≤ unitRoom T ^ 2 →
      ∀ s ⊆ unitSquare₂ m T,
        Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) D) ∧
        Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)) := by
  have hp := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp unitRoom_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hp.eventually (eventually_gt_atTop (4 / a)),
    unitRoom_tendsto.eventually (eventually_ge_atTop (house (z : K))),
    unitRoom_tendsto.eventually (eventually_ge_atTop 2)] with T hT h₁ hz h₂ n hn D hD s hs
  refine unitSquare₂_inj hm hz h₂ (lt_of_lt_of_le ?_ hn) hD hs
  have hb : 4 < a * unitRoom T ^ 4 := (div_lt_iff₀' ha).mp h₁
  refine (mul_lt_mul_of_pos_right hb (pow_pos (unitRoom_pos T) 4)).trans_eq ?_
  rw [mul_assoc, ← pow_add, show 4 + 4 = 8 by decide, unitRoom_pow hT]

theorem unitSquare₂_displacement (m : ℕ) (hm : 0 < m) (z : O) (a : Fin 6 → O) :
    ∀ᶠ T : ℕ in atTop, ∀ i j, ∀ g ∈ unitSquare₂ m T,
      ht (displacement z a i j (unitScale m g : O)) ≤ unitRoom T ^ 2 := by
  let c := fun p : Fin 6 × Fin 6 => 2 * geoConst K * ‖emb (z * (a p.2 - a p.1))‖
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  filter_upwards [unitRoom_tendsto.eventually (eventually_ge_atTop B)] with T hT i j g hg
  have hle : 2 * geoConst K * ‖emb (z * (a j - a i))‖ ≤ unitRoom T :=
    (hB (Set.mem_range_self (i,j))).trans hT
  have hU : ‖emb (unitScale m g : O)‖ ≤ unitRoom T :=
    (pi_norm_le_iff_of_nonneg (unitRoom_pos T).le).mpr
      fun w => unitSquare₂_conjugates hm hg w.embedding
  have h' : ‖emb ((unitScale m g : O) - 1)‖ ≤ 2 * unitRoom T := by
    rw [emb_sub, emb_one]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [unitRoom_one T])
  refine (ht_le_norm_emb _).trans ?_
  rw [displacement, emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h' (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  rw [sq]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hle (unitRoom_pos T).le)

theorem unitPool_displacement (m : ℕ) (hm : 0 < m) (z : O) (a : Fin 6 → O) :
    ∀ᶠ T : ℕ in atTop, ∀ i j, ∀ u ∈ unitPool m T,
      ht (displacement z a i j u) ≤ unitRoom T ^ 2 := by
  filter_upwards [unitSquare₂_displacement m hm z a] with T ht i j u hu
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
  exact ht i j g (unitSquare_sub _ _ hg)

theorem unitPool_lattice {R : Type*} [CommRing R] (φ : O →+* R)
    (m T : ℕ) (z : O) (a : Fin 6 → O) (ha : ∀ j, starO (a j) = a j) :
    ∀ i j, ∀ u ∈ unitPool m T, displacement z a i j u ∈ coneLattice (frozenLevel m) z φ := by
  intro i j u hu
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
  exact coneLattice_displacement φ _ ha (starO_unitScale _ _)
    ((coneE_mem _ _).mp (unitScale_frozen m g)).2 i j

theorem gridMap_eq_of_ht {n : ℕ} {x y : O} (hlt : ht (x - y) < n)
    (he : gridMap n x = gridMap n y) : x = y := by
  obtain ⟨v, hv⟩ : (n : O) ∣ x - y :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  by_contra hne
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hv
    exact hne (sub_eq_zero.mp hv)
  rw [hv, show (n : O) * v = (n : ℤ) • v by rw [zsmul_eq_mul, Int.cast_natCast],
    ht_zsmul, Int.cast_natCast, Nat.abs_cast] at hlt
  exact hlt.not_ge (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_ht hv0))

lemma enlarged_close {z : O} {a : Fin 6 → O} {s U : Finset O} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j, ∀ u ∈ U, ht (displacement z a i j u) ≤ B)
    {x : O} (hx : x ∈ enlarged z a s U) : ∃ y ∈ s, ht (x - y) ≤ B := by
  rcases Finset.mem_union.mp hx with h|h
  · exact ⟨x, h, by rw [sub_self, ht_zero]; exact hB⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨u, hu, hu'⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu'
  exact ⟨y, hy, by rw [add_sub_cancel_left]; exact hd i j u hu⟩

/-- Uniform in the location of the cell, even if the cell itself is far
outside a chosen system of representatives for the quotient. -/
theorem enlarged_grid_inj {z : O} {a : Fin 6 → O} {U : Finset O} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j, ∀ u ∈ U, ht (displacement z a i j u) ≤ B) {n h : ℕ}
    (hn : (h : ℝ) + 2 * B < n) (b : ConeIndex) :
    Set.InjOn (gridMap n) (↑(enlarged z a (coneCell h b) U) : Set O) := by
  intro x hx y hy he
  obtain ⟨x', hx', hx₁⟩ := enlarged_close hB hd hx
  obtain ⟨y', hy', hy₁⟩ := enlarged_close hB hd hy
  apply gridMap_eq_of_ht _ he
  rw [show x - y = (x - x') + (x' - y') - (y - y') by ring]
  refine (ht_sub_le _ _).trans_lt ?_
  linarith only [ht_add_le (x - x') (x' - y'), coneCell_ht hx' hy', hx₁, hy₁, hn]

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def lattice := coneLattice (frozenLevel m) z (splitTuple q.φ)
def cell := coneCell h q.n
def price := dedekindZeta_residue K * coneCost (frozenLevel m) q.D (shellX T)
def density := ((frozenLevel m).absNorm : ℝ) * splitB q.D / q.price

theorem D_prime (p : ℕ) (hp : p ∈ q.D) : Nat.Prime p := (q.hS p (q.hD hp)).1

theorem lattice_index : q.lattice.index = (frozenLevel m).absNorm * splitB q.D := by
  have hu := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
    (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).2
  rw [lattice, coneLattice_index _ q.A q.hA hu, halfRing_card _ q.D_prime, splitB]

theorem price_pos (ht : 0 < T) : 0 < q.price := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  have hc := dedekindZeta_residue_pos K
  have hw : 0 < Nat.card (O ⧸ frozenLevel m)ˣ := Nat.card_pos
  have hb := splitB_pos q.D_prime
  have he := splitEta_pos q.D_prime
  have hx : 1 < shellX T :=
    one_lt_pow₀ (show 1 < 8 * T by omega) (by decide : 6 ≠ 0)
  have hl : 0 < Real.log (shellX T : ℝ) := Real.log_pos (by exact_mod_cast hx)
  rw [price, coneCost_split _ q.D_prime]
  positivity

theorem density_pos (ht : 0 < T) : 0 < q.density :=
  div_pos (mul_pos (Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m)))
    (Nat.cast_pos.mpr (splitB_pos q.D_prime))) (q.price_pos ht)

def P (i : Fin 6) (x : O) : ℝ :=
  if x ∈ q.cell then latticeWeight q.lattice (shiftedPosition z q.b₀ i) x else 0

lemma P_prime (i : Fin 6) (x : O) (hx : q.P i x ≠ 0) :
    Prime (x + (q.b₀ + z * positions realPeriod i)) := by
  unfold P at hx
  split at hx
  · exact (latticeWeight_ne_zero.mp hx).2
  · exact (hx rfl).elim

lemma P_support (i : Fin 6) (x : O) (hx : x ∉ q.cell) : q.P i x = 0 :=
  ite_eq_right hx

lemma P_indicator (i : Fin 6) (x : O) : q.P i x = 0 ∨ q.P i x = 1 := by
  unfold P latticeWeight
  split
  · split <;> simp
  · simp

abbrev Γ (n : ℕ) := O ⧸ principalGrid n

def Δ (n : ℕ) : AddSubgroup (Γ n) := q.lattice.map (gridMap n)
def F (n : ℕ) (i : Fin 6) : Γ n → ℝ := liftWeights (gridMap n) q.cell (q.P i)

theorem Δ_card {n : ℕ} (hn : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D)) :
    Nat.card (q.Δ n) * ((frozenLevel m).absNorm * splitB q.D) = n ^ 6 := by
  have hk : (gridMap n).ker ≤ q.lattice := by
    intro x hx
    apply coneLattice_level _ q.A q.hA z
    exact hn (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hs : Function.Surjective (gridMap n) := qModMk_surjective _
  rw [← q.lattice_index, ← AddSubgroup.index_map_eq _ hs hk, Δ,
    AddSubgroup.card_mul_index, ← principal_grid_norm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]

theorem F_support (n : ℕ) (i : Fin 6) (y : Γ n) (hy : y ∉ q.Δ n) : q.F n i y = 0 := by
  unfold F liftWeights
  refine Finset.sum_eq_zero fun x hx => ?_
  split
  · rename_i he
    rw [P, ite_eq_left hx]
    by_contra! hn
    exact hy ⟨x, (latticeWeight_ne_zero.mp hn).1, he⟩
  · rfl

theorem F_indicator {n : ℕ} (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 6) (y : Γ n) : q.F n i y = 0 ∨ q.F n i y = 1 := by
  by_cases hy : y ∈ q.cell.image (gridMap n)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [F, lift_at _ _ _ (q.P_support i) x (fun t ht he => hi ht hx he)]
    exact q.P_indicator i x
  · refine Or.inl (Finset.sum_eq_zero fun x hx => ite_eq_right fun he => ?_)
    exact hy (Finset.mem_image.mpr ⟨x,hx,he⟩)

theorem F_mass (n : ℕ) [Fintype (Γ n)] :
    totalMass (q.F n) =
      ∑ i, ∑ x ∈ q.cell, latticeWeight q.lattice (shiftedPosition z q.b₀ i) x := by
  unfold totalMass F liftWeights
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), P, ite_eq_left hx]

theorem displacement_mem (n : ℕ) :
    ∀ i j, ∀ u ∈ unitPool m T,
      gridMap n (displacement z (positions realPeriod) i j u) ∈ q.Δ n := by
  intro i j u hu
  exact ⟨_, unitPool_lattice (splitTuple q.φ) m T z _ starO_position i j u hu, rfl⟩

private theorem mass_numeric {n h M p ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 1000)
    (hn : 0 ≤ n) (hh : n ≤ 1001 / 1000 * h)
    (hl : 6 * (1 - 2 * ε) * h ^ 6 ≤ (1 + ε) * p * M) :
    29 / 5 * n ^ 6 ≤ p * M := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  have hpow := pow_le_pow_left₀ hn hh 6
  rw [mul_pow] at hpow
  have hnum : (1 + ε) * (29 / 5 * ((1001/1000 : ℝ) ^ 6)) ≤ 6 * (1 - 2 * ε) := by
    linarith only [he']
  calc
    _ ≤ (1 + ε) * (29 / 5 * ((1001/1000 : ℝ) ^ 6 * h ^ 6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ ≤ 6 * (1 - 2 * ε) * h ^ 6 := by
      rw [← mul_assoc (29/5 : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ _ := hl.trans_eq (mul_assoc _ _ _)

theorem F_mass_lower {n : ℕ} [Fintype (Γ n)] (ht : 0 < T)
    (he : 0 < ε) (he' : ε ≤ 1 / 1000)
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D))
    (hn : (n : ℝ) ≤ 1001 / 1000 * h) :
    (29/5 : ℝ) * q.density * Fintype.card (q.Δ n) ≤ totalMass (q.F n) := by
  have hc : (Fintype.card (q.Δ n) : ℝ) *
      ((frozenLevel m).absNorm * (splitB q.D : ℝ)) = (n : ℝ)^6 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast q.Δ_card hj
  have hlow : 6 * (1 - 2 * ε) * (h : ℝ)^6 ≤
      (1 + ε) * q.price * totalMass (q.F n) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hn' := mass_numeric he he' (Nat.cast_nonneg n) hn hlow
  rw [density, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (q.price_pos ht),
    mul_assoc (29/5 : ℝ), mul_comm _ (Fintype.card (q.Δ n) : ℝ), hc,
    mul_comm (totalMass _)]
  exact hn'

theorem cell_injective {n : ℕ} (hi : Set.InjOn (gridMap n)
    (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O)) :
    Set.InjOn (gridMap n) (↑q.cell : Set O) :=
  hi.mono fun _ hx => Finset.mem_union_left _ hx

theorem spectral_identity {n : ℕ} [Fintype (Γ n)] (hi : Set.InjOn (gridMap n)
    (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O)) :
    (𝔼 ξ, spectralPower (q.F n) ξ) = totalMass (q.F n) :=
  spectralPower_of_indicator _ (q.F_indicator (q.cell_injective hi))

/-- The remaining analytic target, at the exact normalization of the finite quotient. -/
theorem represents_of_loss {n : ℕ} [Fintype (Γ n)] (ht : 0 < T)
    (he : 0 < ε) (he' : ε ≤ 1 / 1000)
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D))
    (hn : (n : ℝ) ≤ 1001 / 1000 * h)
    (hi : Set.InjOn (gridMap n)
      (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O))
    (hl : (𝔼 ξ, loss (gridMap n) z (positions realPeriod) (unitPool m T) (q.F n) ξ) ≤
      11 / 2 * q.density * totalMass (q.F n)) : Represents z := by
  have hu : (unitPool m T).Nonempty :=
    (Finset.card_pos.mp (by rw [unitSquare_card]; positivity : 0 < (unitSquare m T).card)).image _
  have h := edge_positive (gridMap n) z (positions realPeriod) hu (q.F n)
    (q.F_support n) (q.displacement_mem n) (q.density_pos ht) (q.F_mass_lower ht he he' hj hn) hl
  exact represents_of_edge_pos (gridMap n) z q.b₀ (positions realPeriod) q.cell (unitPool m T)
    q.P (positions_units realPeriod period_equation) (unitPool_units m T) q.P_prime q.P_support
    (grid_displacement _ _ _ _ hi) h

end ConeSelection

structure UnitGridChoice {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) where
  n : ℕ
  finite : Finite (ConeSelection.Γ n)
  level : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D)
  lo : (h : ℝ) + 2 * unitRoom T ^ 2 < n
  hi : (n : ℝ) ≤ h + 5 * unitRoom T ^ 4
  size : (n : ℝ) ≤ 1001 / 1000 * h
  inj : Set.InjOn (gridMap n)
    (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O)
  short : ∀ n' : ℕ, h ≤ n' → ∀ D : ℕ, (D : ℝ) ≤ unitRoom T ^ 2 →
    ∀ s ⊆ unitSquare₂ m T,
      Set.InjOn (gridMap n') (shortWindow s (unitFrequency m z) D) ∧
      Set.InjOn (gridMap n') (sparseDifferences s (unitFrequency m z))

theorem unit_grid_eventually {m : ℕ} (hm : 0 < m) (z : O) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℕ in atTop, ∀ h : ℕ, a * T ≤ h →
      ∀ {S : Finset ℕ} {ε δ c C : ℝ} (q : ConeSelection m z ε δ c C T h S),
        Nonempty (UnitGridChoice q) := by
  have hp := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp unitRoom_tendsto
  filter_upwards [eventually_gt_atTop 0, hp.eventually (eventually_ge_atTop (5000 / a)),
    shellBudget_sq, unitPool_displacement m hm z (positions realPeriod),
    unitSquare_inj_eventually m hm z ha] with T ht hlarge hb hd hi h hh S ε δ c C q
  have hr := unitRoom_pos T
  have hpow := unitRoom_pow ht
  have hs : shellBudget T ≤ 3 * unitRoom T ^ 4 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hb.trans ?_
    rw [← hpow]
    nlinarith only [pow_pos hr 8]
  have hsmall : 5000 * unitRoom T ^ 4 ≤ (h : ℝ) := by
    have he : 5000 ≤ a * unitRoom T ^ 4 := (div_le_iff₀' ha).mp hlarge
    apply le_trans _ hh
    refine (mul_le_mul_of_nonneg_right he (pow_pos hr 4).le).trans_eq ?_
    rw [mul_assoc, ← pow_add, show 4 + 4 = 8 by decide, hpow]
  let J := spanI (coneLevel (frozenLevel m) q.D)
  have hJ : 0 < J.absNorm := absNorm_pos (spanI_eq_zero.not.mpr q.hd)
  have hJ' : (J.absNorm : ℝ) ≤ 3 * unitRoom T ^ 4 := by
    unfold J
    rw [absNorm_spanI, coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans (q.hbudget.trans hs)
  obtain ⟨n, hn, hn', hj, hf⟩ := principal_grid_choose J hJ
    (by positivity : 0 ≤ (h : ℝ) + 2 * unitRoom T ^ 2)
  have hu : (n : ℝ) ≤ h + 5 * unitRoom T ^ 4 := by
    have hle : unitRoom T ^ 2 ≤ unitRoom T ^ 4 :=
      pow_le_pow_right₀ (unitRoom_one T) (by decide)
    linarith only [hJ', hn', hle]
  have hsize : (n : ℝ) ≤ 1001 / 1000 * h := by linarith only [hu, hsmall]
  exact ⟨⟨n, hf, hj, hn, hu, hsize, enlarged_grid_inj (sq_nonneg _) hd hn _,
    fun n' hn' => hi n' (hh.trans (Nat.cast_le.mpr hn'))⟩⟩

def gridSide (δ : ℝ) (T : ℕ) := ⌊δ * (8 * T)⌋₊

theorem gridSide_bounds {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, 0 < gridSide δ T ∧ 4 * δ * T ≤ gridSide δ T ∧
      (gridSide δ T : ℝ) ≤ δ * (8 * T) := by
  have ht : Tendsto (fun T : ℕ => (4 * δ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with T hT
  change 1 ≤ 4 * δ * T at hT
  have hl : 4 * δ * T ≤ gridSide δ T := by
    unfold gridSide
    linarith only [hT, Nat.lt_floor_add_one (δ * (8 * T))]
  exact ⟨by exact_mod_cast zero_lt_one.trans_le (hT.trans hl), hl, Nat.floor_le (by positivity)⟩

/-- Every sufficiently large scale admits the same fixed-side choice,
a split level with at most one deletion, and a compatible quotient. -/
theorem unit_grid_selection {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 1000) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∃ q : ConeSelection m z ε δ c C T (gridSide δ T) (shellSplit m z T),
        Nonempty (UnitGridChoice q) := by
  obtain ⟨δ, c, C, hδ, hc, hC, h⟩ := cone_selection m z he (by linarith)
  obtain ⟨_, _, _, _, hs⟩ := shellSplit_bounds m hz
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [h, hs, gridSide_bounds hδ, unit_grid_eventually hm z
    (by positivity : 0 < 4 * δ)] with T hT hS hside hg
  obtain ⟨q⟩ := hT _ hside.1 hside.2.2 (shellSplit m z T) hS.1 hS.2.1
  exact ⟨q, hg _ hside.2.1 q⟩

end
end Seven
end

-- FiberUnit
section
open Filter NumberField CMGold
open scoped Classical
namespace Seven
noncomputable section

def unitIndicesEquiv (H : ℕ) : (Fin (H+1) × Fin (H+1)) ≃ ↥(unitIndices H) where
  toFun i := ⟨((i.1.val : ℤ), (i.2.val : ℤ)), mem_unitIndices.mpr (by dsimp; omega)⟩
  invFun i :=
    let hi := mem_unitIndices.mp i.property
    (⟨i.val.1.toNat, by omega⟩, ⟨i.val.2.toNat, by omega⟩)
  left_inv i := by apply Prod.ext <;> apply Fin.ext <;> simp
  right_inv i := by
    have hi := mem_unitIndices.mp i.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

def unitPoolEquiv {m : ℕ} (hm : 0 < m) (T : ℕ) :
    (Fin (unitRadius m T + 1) × Fin (unitRadius m T + 1)) ≃ ↥(unitPool m T) :=
  (unitIndicesEquiv (unitRadius m T)).trans (Equiv.ofBijective
    (fun i : ↥(unitSquare m T) => (⟨(unitScale m i.val : O), Finset.mem_image.mpr
      ⟨i.val, i.property, rfl⟩⟩ : ↥(unitPool m T))) (by
      constructor
      · exact fun _ _ h => Subtype.ext (unitScale_injective hm (Units.ext (congrArg Subtype.val h)))
      · intro u
        obtain ⟨i,hi,he⟩ := Finset.mem_image.mp u.property
        exact ⟨⟨i,hi⟩, Subtype.ext he⟩))

theorem unitSide_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (fun T => unitRadius m T + 1) atTop atTop := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (unitIndexCost_pos hm)
  exact tendsto_atTop_mono (fun T => Nat.le_succ (unitRadius m T))
    (tendsto_nat_floor_atTop.comp h)

variable {I : Type*} {F : I → Type*} [∀ i, Field (F i)]
variable {A : Type*} [AddCommGroup A]

def unitResidues (φ : ∀ i, O →+* F i) (z : O) : O →+ (∀ i, F i) where
  toFun x i := φ i x / φ i z
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_div]

lemma unitResidues_mul (φ : ∀ i, O →+* F i) {z : O} (hz : ∀ i, φ i z ≠ 0) (x : O) :
    unitResidues φ z (z*x) = fun i => φ i x := by
  funext i
  change φ i (z*x) / φ i z = _
  rw [map_mul, mul_div_cancel_left₀ _ (hz i)]

lemma unitResidues_unit (φ : ∀ i, O →+* F i) {z : O} (hz : ∀ i, φ i z ≠ 0)
    (d : O) (m : ℕ) (i : ℤ × ℤ) :
    unitResidues φ z (unitFrequency m (z*d) i) =
      fiberUnitLabel (coordinateProjection (unitScaleHom m) φ) (fun j => φ j d)
        ((coordinateGroupMap (unitScaleHom m) φ).rangeRestrict (Multiplicative.ofAdd i)) := by
  rw [unitFrequency, mul_assoc, unitResidues_mul φ hz]
  funext j
  exact map_mul (φ j) d _

theorem unit_edge_labels {m : ℕ} (hm : 0 < m) (T : ℕ) (π : O →+ A) (z : O)
    (a : Fin 6 → O) (i j : Fin 6) :
    edgeLabels π z a (unitPoolEquiv hm T) i j =
      fun w => unitQ π m (z * (a j - a i)) (unitIndicesEquiv (unitRadius m T) w) := rfl


variable [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [Fintype A]

set_option maxHeartbeats 1000000 in
theorem FiberParameters.unit_event {a C ε K v ρ B : ℝ} {M : ℕ}
    (p : FiberParameters a C ε K v ρ B M)
    {m : ℕ} (hm : 0 < m) (T : ℕ) (π : O →+ A) (z : O)
    (r : Fin 6 → O) (i j : Fin 6) (hd : IsUnit (r j - r i))
    (φ : ∀ i, O →+* F i) (hz : ∀ i, φ i z ≠ 0)
    (q : A →+ (∀ i, F i)) (hq : ∀ x, q (π x) = unitResidues φ z x)
    (b : ∀ i, F i) (P : A → ℂ) (hP : ∀ x, q x + b ∉ fiberUnits F → P x = 0)
    {S : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hloc : ∀ y ∈ fiberUnits F, fiberMass q b P y ≤ C*S / Fintype.card (∀ i, (F i)ˣ))
    {N : ℕ} (hB : B ≤ (N:ℝ))
    (horder : ∀ i, N < orderOf (Units.map (φ i).toMonoidHom (unitScale m (1,0))))
    (hweight : B ≤ residueH F)
    (hsmall : (M : ℝ) * (ρ + fiberBoxError (∀ i, (F i)ˣ)
        (unitRadius m T + 1) (unitRadius m T + 1)) ≤ 1 / 2)
    {t : ℝ} (ht : 0 ≤ t)
    (htail : fiberWeight P (fiberTableEvent (unitSquare m T) (unitQ π m (z * (r j - r i)))
        (unitQ (unitResidues φ z) m (z * (r j - r i))) M (4*v*t*(unitSquare m T).card)) ≤
      C*S/(v * Real.sqrt v)) :
    fiberWeight P (fiberEvent (edgeLabels π z r (unitPoolEquiv hm T) i j) (a*t)) ≤ ε * S := by
  let σ := coordinateGroupMap (unitScaleHom m) φ
  let : Fintype σ.range := Fintype.ofFinite _
  have hcard : (Fintype.card σ.range : ℝ) ≤ Fintype.card (∀ i, (F i)ˣ) := by
    exact_mod_cast Fintype.card_le_of_injective (fun x : σ.range => x.val) Subtype.val_injective
  refine p.event (s := unitSquare m T) (unitIndicesEquiv (unitRadius m T))
    q b P hP hS hC hloc (coordinateProjection (unitScaleHom m) φ)
    (fun k => φ k (r j - r i)) (fun k => (hd.map (φ k)).ne_zero)
    (fun k => hB.trans (coordinateProjection_card (unitScaleHom m) φ
      (Multiplicative.ofAdd (1,0)) horder k)) hweight
    (unitQ π m (z * (r j - r i))) (unitQ (unitResidues φ z) m (z * (r j - r i)))
    (fun _ _ => hq _) σ.rangeRestrict σ.rangeRestrict_surjective 1 ?_ ?_ _ ht ?_ htail
  · intro w
    rw [one_mul, unitQ, hq]
    exact unitResidues_unit φ hz (r j - r i) m _
  · apply le_trans _ hsmall
    unfold fiberBoxError
    gcongr
  · intro ξ hξ
    exact (Finset.mem_filter.mp hξ).2

end
end Seven
end

-- RayFiber
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

section Rays

variable {R : Type*} [CommRing R] {W : Ideal O} {d : O}
    (A : QMod d ≃+* (O ⧸ W) × R × R) (b : (O ⧸ W)ˣ) (u v : Rˣ)

/-- The common quotient of the two conjugate components. -/
def rayParameter (a : QMod d) : R := (↑u⁻¹ : R) * (A a).2.1

lemma rayParameter_value (x : Rˣ) :
    rayParameter A u ((coneCRTUnits A).symm (b,u*x,v*x)) = (x : R) := by
  have h := (coneCRTUnits A).apply_symm_apply (b,u*x,v*x)
  have he : (A ((coneCRTUnits A).symm (b,u*x,v*x))).2.1 = (u : R) * x :=
    congrArg (fun p => p.2.1.val) h
  rw [rayParameter, he, ← mul_assoc, u.inv_mul, one_mul]

def raySlice (f : R → ℝ) (t : ℝ) : Set (QMod d) :=
  {a | a ∈ coneRays A b u v ∧ f (rayParameter A u a) = t}

theorem raySlice_stable (φ : O →+* R)
    (hA : ∀ x : O, A (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    (f : R → ℝ) (t : ℝ) {E : Subgroup Oˣ} (hE : E ≤ coneE W)
    (hf : ∀ e ∈ E, ∀ r : R, f (r * φ e) = f r) :
    ∀ e ∈ E, ∀ a, a * qModMk d e ∈ raySlice A b u v f t ↔ a ∈ raySlice A b u v f t := by
  intro e he a
  have hh : rayParameter A u (a * qModMk d e) = rayParameter A u a * φ e := by
    simp only [rayParameter, map_mul, hA, Prod.snd_mul, Prod.fst_mul, mul_assoc]
  simp only [raySlice, Set.mem_ofPred_eq, coneRays_stable A φ hA b u v e (hE he), hh, hf e he]

theorem raySlice_volume [Fintype Rˣ] [Fintype (QMod d)ˣ] (f : R → ℝ) (t : ℝ) :
    rayVolume (raySlice A b u v f t) = (Finset.univ.filter fun r : Rˣ => f r = t).card := by
  unfold rayVolume
  symm
  refine Finset.card_bij (fun x _ => (coneCRTUnits A).symm (b,u*x,v*x)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,rfl⟩,
      (congrArg f (rayParameter_value A b u v x)).trans (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact mul_left_cancel (Prod.mk.inj (Prod.mk.inj ((coneCRTUnits A).symm.injective h)).2).1
  · intro a ha
    obtain ⟨_,⟨x,hx⟩,hh⟩ := Finset.mem_filter.mp ha
    rw [← hx, rayParameter_value] at hh
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩, Units.val_injective hx⟩

/-- An upper bound on invariant subsets also controls nonnegative functions
of the common parameter, with the uniform average over all unit values. -/
theorem ray_weighted [Fintype Rˣ] [Fintype (QMod d)ˣ] (φ : O →+* R)
    (hA : ∀ x : O, A (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    {E : Subgroup Oˣ} (hE : E ≤ coneE W)
    (f : R → ℝ) (hf : ∀ e ∈ E, ∀ r : R, f (r * φ e) = f r) (hf0 : ∀ r, 0 ≤ f r)
    {ι : Type*} (s : Finset ι) (x : ι → QMod d) (hs : ∀ i ∈ s, x i ∈ coneRays A b u v)
    {V : ℝ}
    (hbound : ∀ C : Set (QMod d), (∀ r ∈ C, IsUnit r) →
       (∀ e ∈ E, ∀ a, a * qModMk d e ∈ C ↔ a ∈ C) →
        ((s.filter fun i => x i ∈ C).card : ℝ) ≤ V * rayVolume C) :
    (∑ i ∈ s, f (rayParameter A u (x i))) ≤ V * ∑ r : Rˣ, f r := by
  let B := Finset.univ.image (fun r : Rˣ => f r)
  have hmem (i) (hi : i ∈ s) : f (rayParameter A u (x i)) ∈ B := by
    obtain ⟨r,hr⟩ := hs i hi
    rw [← hr, rayParameter_value]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
  have h₁ (t : ℝ) :
      (∑ i ∈ s, if f (rayParameter A u (x i)) = t then f (rayParameter A u (x i)) else 0) ≤
      V * ∑ r : Rˣ, if f r = t then f r else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hu := hbound (raySlice A b u v f t) (fun r hr => coneRays_unit A b u v r hr.1)
      (raySlice_stable A b u v φ hA f t hE hf)
    rw [raySlice_volume, show (s.filter fun i => x i ∈ raySlice A b u v f t) =
      s.filter (fun i => f (rayParameter A u (x i)) = t) from
        Finset.filter_congr (fun i hi => and_iff_right (hs i hi))] at hu
    rw [Finset.sum_congr rfl (g := fun _ => t) (fun _ hr => (Finset.mem_filter.mp hr).2),
      Finset.sum_congr (s₁ := Finset.univ.filter fun r : Rˣ => f r = t)
        rfl (g := fun _ => t) (fun _ hr => (Finset.mem_filter.mp hr).2),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    by_cases ht : t ∈ B
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ht
      exact mul_le_mul_of_nonneg_right hu (hf0 _)
    · have h₁' : (s.filter fun i => f (rayParameter A u (x i)) = t) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i hi h => ht (h ▸ hmem i hi)
      have h₂' : (Finset.univ.filter fun r : Rˣ => f r = t) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r hr h => ht (Finset.mem_image.mpr ⟨r,hr,h⟩)
      simp [h₁', h₂']
  have h := Finset.sum_le_sum (s := B) (fun t _ => h₁ t)
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := B) (t := Finset.univ)] at h
  simp only [Finset.sum_ite_eq] at h
  have hl : (∑ i ∈ s, if f (rayParameter A u (x i)) ∈ B then f (rayParameter A u (x i)) else 0) =
      ∑ i ∈ s, f (rayParameter A u (x i)) := Finset.sum_congr rfl fun i hi => ite_eq_left (hmem i hi)
  have hr (r : Rˣ) : f r ∈ B := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  simpa only [hl, hr, ite_true] using h

end Rays


section Return

theorem residue_expect_map {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℝ) :
    (𝔼 g : G, f (π g)) = 𝔼 h : H, f h := by
  have he (h : H) : (𝔼 g : G, f (π g)) = 𝔼 g : G, f (h * π g) := by
    obtain ⟨g,rfl⟩ := hπ h
    symm
    exact Fintype.expect_equiv (Equiv.mulLeft g) _ _ fun x => congrArg f (map_mul π g x).symm
  have hh (g : G) : (𝔼 h : H, f (h * π g)) = 𝔼 h : H, f h :=
    Fintype.expect_equiv (Equiv.mulRight (π g)) _ _ fun _ => rfl
  calc
    _ = 𝔼 h : H, 𝔼 g : G, f (h * π g) := by simp_rw [← he]; rw [Fintype.expect_const]
    _ = _ := by rw [Finset.expect_comm]; simp_rw [hh]; rw [Fintype.expect_const]

variable {I G : Type*} [Fintype I] [DecidableEq I] [CommGroup G] [Fintype G]
    {F : I → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i)

lemma fiber_return_nonneg (y : ∀ i, F i) :
    0 ≤ fiberReturn (fiberUnitLabel π d) (fiberUnits F) y := by
  refine Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => ?_
  split <;> norm_num

/-- The physical Schur weight is constant on the multiplicative orbits. -/
theorem fiber_return_mul (y : ∀ i, F i) (g : G) :
    fiberReturn (fiberUnitLabel π d) (fiberUnits F) (fun i => y i * (π i g : F i)) =
      fiberReturn (fiberUnitLabel π d) (fiberUnits F) y := by
  symm
  refine Fintype.expect_equiv (Equiv.mulRight g) _ _ fun x =>
    Fintype.expect_equiv (Equiv.mulRight g) _ _ fun z => ?_
  have h (a : G) : Equiv.mulRight g a = a * g := rfl
  simp only [fiber_units_mem, Pi.add_apply, Pi.sub_apply, fiberUnitLabel, h,
    map_mul, Units.val_mul]
  have he (i : I) :
      y i * (π i g : F i) +
        (d i * ((π i x : F i) * ↑(π i g)) - d i * ((π i z : F i) * ↑(π i g))) ≠ 0 ↔
      y i + (d i * ↑(π i x) - d i * ↑(π i z)) ≠ 0 := by
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← add_mul]
    simp only [ne_eq, mul_eq_zero, (π i g).ne_zero, or_false]
  simp only [he]

variable {R : Type*} [CommRing R] [Fintype Rˣ]
    {W : Ideal O} {a : O} [Fintype (QMod a)ˣ]

set_option maxHeartbeats 700000 in
theorem ray_return_bound (A : QMod a ≃+* (O ⧸ W) × R × R) (b : (O ⧸ W)ˣ) (u v : Rˣ)
    (φ : O →+* R)
    (hA : ∀ x : O, A (qModMk a x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    {E : Subgroup Oˣ} (hE : E ≤ coneE W)
    (ψ : ∀ i, R →+* F i)
    (hψ : Function.Surjective (coordinateGroupMap (MonoidHom.id Rˣ) ψ))
    (hstable : ∀ e ∈ E, ∃ g : G, ∀ i, ψ i (φ e) = (π i g : F i))
    (hd : ∀ i, d i ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ))
    {ι : Type*} (s : Finset ι) (x : ι → QMod a) (hs : ∀ i ∈ s, x i ∈ coneRays A b u v)
    {V : ℝ} (hV : 0 ≤ V)
    (hbound : ∀ C : Set (QMod a), (∀ r ∈ C, IsUnit r) →
       (∀ e ∈ E, ∀ a', a' * qModMk a e ∈ C ↔ a' ∈ C) →
        ((s.filter fun i => x i ∈ C).card : ℝ) ≤ V * rayVolume C) :
    (∑ i ∈ s, fiberReturn (fiberUnitLabel π d) (fiberUnits F)
        (fun j => ψ j (rayParameter A u (x i)))) ≤
      V * Fintype.card Rˣ * (Real.exp (-residueH F / 2) + 2 / B) := by
  let f (r : R) := fiberReturn (fiberUnitLabel π d) (fiberUnits F) (fun i => ψ i r)
  have hf (e : Oˣ) (he : e ∈ E) (r : R) : f (r * φ e) = f r := by
    obtain ⟨g,hg⟩ := hstable e he
    simp only [f, map_mul, hg]
    exact fiber_return_mul π d _ g
  have hu : (𝔼 r : Rˣ, f r) ≤ Real.exp (-residueH F / 2) + 2 / B :=
    (residue_expect_map _ hψ (fun y => fiberReturn (fiberUnitLabel π d) (fiberUnits F)
      (fiberUnitVal y))).trans_le (fiber_unit_average π d hd hB hcard)
  refine (ray_weighted A b u v φ hA hE f hf (fun _ => fiber_return_nonneg _ _ _)
    s x hs hbound).trans ?_
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀' (by positivity)] at hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hV

end Return

end
end Seven
end

-- UnitIndex
section
open NumberField NumberField.InfinitePlace IsCyclotomicExtension.Rat

namespace Seven
noncomputable section

theorem unitScaleHom_finiteIndex {m : ℕ} (hm : 0 < m) :
    (unitScaleHom m).range.FiniteIndex := by
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  have hr : NumberField.Units.rank K = 2 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      nrRealPlaces_eq_zero (n := 7) K (by decide), nrComplexPlaces_eq_totient_div_two 7]
    decide
  let f : ℤ × ℤ →+ Additive Oˣ :=
    { toFun := fun i => Additive.ofMul (unitScale m i)
      map_zero' := congrArg Additive.ofMul (unitScale_zero m)
      map_add' := fun i j => congrArg Additive.ofMul (unitScale_mul m i j) }
  have hf : Function.Injective f.toIntLinearMap := by
    intro i j he
    exact unitScale_injective hm (congrArg Additive.toMul he)
  rw [Subgroup.finiteIndex_iff, ← Subgroup.index_toAddSubgroup,
    AddSubgroup.index_ne_zero_iff_finite]
  change Finite (Additive Oˣ ⧸ LinearMap.range f.toIntLinearMap)
  apply Module.finite_of_fg_torsion
  apply Module.finrank_eq_zero_iff_isTorsion.mp
  have hs := Module.finrank_quotient_add_finrank_le (LinearMap.range f.toIntLinearMap)
  rw [LinearMap.finrank_range_of_inj hf, NumberField.Units.finrank_eq, hr,
    Module.finrank_prod, Module.finrank_self] at hs
  omega

end
end Seven
end

