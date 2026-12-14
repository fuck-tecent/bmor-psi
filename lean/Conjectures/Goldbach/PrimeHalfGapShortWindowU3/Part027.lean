import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part006
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part016
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part019
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part020
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part026
import Main

/- LiteratureRate.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.SmallInput

set_option maxRecDepth 8192 in
private theorem log_atTop : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

set_option maxRecDepth 8192 in
private theorem log_width_lower : ∀ᶠ X : ℕ in atTop,
    Real.log (X:ℝ) / 4 ≤ Real.log (width X : ℝ) := by
  filter_upwards [log_atTop.eventually_ge_atTop (4 * Real.log 2),
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ)] with X hl hH hX
  have hH' : 1 ≤ (width X:ℝ) := by exact_mod_cast hH
  have hr := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))
  change (X:ℝ)^(11/20:ℝ) < (width X : ℝ)+1 at hr
  have hxpos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hc := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) (show (X:ℝ)^(11/20:ℝ) ≤ 2*(width X:ℝ) by linarith)
  rw [Real.log_mul (by norm_num) (by linarith),Real.log_rpow hxpos] at hc
  linarith [Real.log_natCast_nonneg X]

set_option maxRecDepth 8192 in
private theorem loglog_bound (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C*Real.log (Real.log (X:ℝ)) ≤ (Real.log (width X:ℝ))^c := by
  let A := (4:ℝ)^c
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) c
  have hs := (isLittleO_log_rpow_atTop hc).bound (show 0 < 1/(C*A) by positivity)
  filter_upwards [log_width_lower, log_atTop.eventually hs, log_atTop.eventually_ge_atTop 1] with X hw h hL
  let L := Real.log (X:ℝ)
  change ‖Real.log L‖ ≤ 1/(C*A) * ‖L^c‖ at h
  have hL' : 1 ≤ L := hL
  rw [Real.norm_of_nonneg (Real.log_nonneg hL'), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  calc
    C * Real.log L ≤ C*(1/(C*A)*L^c) := mul_le_mul_of_nonneg_left h hC.le
    _ = (L/4)^c := by rw [Real.div_rpow (by linarith) (by norm_num)]; dsimp only [A]; field_simp
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hw hc.le

set_option maxRecDepth 8192 in
theorem sieve_level_range : ∀ᶠ X : ℕ in atTop, 2 ≤ MovingScale.cutoff 192 X ∧
    (MovingScale.cutoff 192 X : ℝ) ≤ Real.exp ((Real.log (width X:ℝ))^(1/10:ℝ)) := by
  filter_upwards [(cutoff_growth (by decide : 1 ≤ 192)).1.eventually_ge_atTop 2,
    loglog_bound (1/10) 192 (by norm_num) (by norm_num), log_atTop.eventually_gt_atTop 0] with X hz hl hL
  refine ⟨hz, (Nat.floor_le (by positivity : 0 ≤ Real.log (X:ℝ)^192)).trans ?_⟩
  calc
    _ = Real.exp (192 * Real.log (Real.log (X:ℝ))) := by
      simpa only [Real.exp_log hL, Nat.cast_ofNat] using (Real.exp_nat_mul (Real.log (Real.log (X:ℝ))) 192).symm
    _ ≤ _ := Real.exp_le_exp.mpr hl

set_option maxRecDepth 8192 in
private theorem dual_saving : ∀ᶠ X : ℕ in atTop,
    (MovingScale.cutoff 192 X : ℝ)^(-(1/32):ℝ) ≤ 64 / (Real.log (X:ℝ))^6 := by
  filter_upwards [log_atTop.eventually_ge_atTop 2] with X hL
  let L := Real.log (X:ℝ)
  have hL' : 2 ≤ L := hL
  have hf := Nat.lt_floor_add_one (L^192)
  change L^192 < (MovingScale.cutoff 192 X:ℝ) + 1 at hf
  have h2 : 2 ≤ L^192 := (show (2:ℝ) ≤ 2^192 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hL' _)
  have hdiv : (L/2)^192 ≤ (MovingScale.cutoff 192 X:ℝ) := by
    rw [div_pow]
    apply le_trans (show L^192 / 2^192 ≤ L^192 / 2 by
      exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (by norm_num) (by norm_num))
    linarith
  have hp := Real.rpow_le_rpow_of_nonpos (show 0 < (L/2)^192 by positivity) hdiv (by norm_num : (-(1/32):ℝ) ≤ 0)
  refine hp.trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  norm_num
  change ((L/2)^6)⁻¹ = 64 / L^6
  field_simp; ring

set_option maxRecDepth 8192 in
private theorem exponential_saving {c : ℝ} (hc : 0 < c) : ∀ᶠ X : ℕ in atTop,
    Real.exp (-(Real.log (width X:ℝ))^c) ≤ 1/(Real.log (X:ℝ))^6 := by
  filter_upwards [loglog_bound c 6 hc (by norm_num), log_atTop.eventually_gt_atTop 0] with X hs hL
  calc
    _ ≤ Real.exp (-(6*Real.log (Real.log (X:ℝ)))) := Real.exp_le_exp.mpr (neg_le_neg hs)
    _ = _ := by
      rw [Real.exp_neg]; rw [show Real.exp (6*Real.log (Real.log (X:ℝ))) = Real.log (X:ℝ)^6 by
        simpa only [Real.exp_log hL, Nat.cast_ofNat] using Real.exp_nat_mul (Real.log (Real.log (X:ℝ))) 6]
      rw [one_div]

set_option maxRecDepth 8192 in
theorem dyadic_range : ∀ᶠ X : ℕ in atTop, 2 ≤ (width X:ℝ)^(5/8+1/8 : ℝ) ∧
    (width X:ℝ)^(5/8+1/8 : ℝ) ≤ width X := by
  have hH : Tendsto (fun X : ℕ => (width X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Wheel.width_tendsto_atTop
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/8+1/8)).comp hH |>.eventually_ge_atTop 2,
    hH.eventually_ge_atTop 1] with X h h'
  exact ⟨h, (Real.rpow_le_rpow_of_exponent_le h' (by norm_num : (5/8+1/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)⟩

set_option maxRecDepth 8192 in
def DyadicLambdaEstimate192 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    HalfGapFour.Window.intervalU3Eighth (width X)
      (lambdaWeight - Wheel.weight (MovingScale.cutoff 192 X)) ≤
    (C*((MovingScale.cutoff 192 X:ℝ)^(-(1/32):ℝ) + Real.exp (-(Real.log (width X:ℝ))^c)))^8

set_option maxRecDepth 8192 in
theorem uniformity_of_dyadic (h : DyadicLambdaEstimate192) : LambdaIntervalUniformity 192 := by
  obtain ⟨c,C,hc,hC,halg⟩ := h
  have hDen := (tendsto_pow_atTop (α:=ℝ) (by decide : (8:ℕ) ≠ 0)).comp log_atTop
  have hfinal := hDen.const_div_atTop ((65*C)^8)
  apply squeeze_zero' _ _ hfinal
  · filter_upwards [Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X hH
    let f := lambdaWeight - Wheel.weight (MovingScale.cutoff 192 X)
    have hu : 0 ≤ HalfGapFour.u3Eighth (HalfGapFour.Window.small (width X) f) := by
      simpa [Fintype.expect_const] using HalfGapFour.fourLinear (HalfGapFour.Window.small (width X) f)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (by simp) (by simp) (by simp)
    exact mul_nonneg (by positivity) (hu.trans (HalfGapFour.Window.cube_le_interval _ (by omega) f))
  · filter_upwards [halg,dual_saving,exponential_saving hc,log_atTop.eventually_gt_atTop 0] with X hU hcut hExp hL
    let L := Real.log (X:ℝ)
    have hL' : 0 < L := hL
    have hs := add_le_add hcut hExp
    have h8 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs hC.le) 8
    refine (mul_le_mul_of_nonneg_left (hU.trans h8) (show 0 ≤ L^40 by positivity)).trans_eq ?_
    change L^40*(C*(64/L^6+1/L^6))^8 = (65*C)^8 / L^8
    field_simp; ring

set_option maxRecDepth 8192 in
theorem frozen_iff_shifted_pairs_of_dyadic (h : DyadicLambdaEstimate192) :
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      variance X M (width X) ≤ ε*(width X:ℝ)^3) ↔ globalSmall (shiftedPrimePairs 192) := by
  have hB : 1 ≤ 192 := by decide
  exact frozen_iff_shifted_pairs hB
    (small_gap_global_of_lambda hB (Wheel.normalizer_cutoff_le_log 192 hB) (uniformity_of_dyadic h))

end PrimeHalfGap.SmallInput
end

/- LinearScale.  -/
section
open Filter

namespace PrimeHalfGap.Wheel

theorem linear_error_eventually (q : ℕ) (hq : 0 < q) (A B δ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, A * Real.sqrt (4 * (X : ℝ)) *
      (1 + Real.log (2 * (q : ℝ) * (4 * X)))^2 + B ≤ δ * (width X : ℝ) := by
  let K : ℝ := 8*A + B + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1/20 : ℝ))).bound
    (show 0 < δ/(2*K) by positivity)
  have hlarge := (tendsto_rpow_atTop (by norm_num : 0 < (11/20 : ℝ))).eventually_ge_atTop 2
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log (8*(q : ℝ)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    tendsto_natCast_atTop_atTop.eventually hlarge,
    tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop (1 : ℕ)] with X hs hl hL hX
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have lq : 0 ≤ Real.log (8 * (q : ℝ)) := Real.log_nonneg (by linarith)
  change 1 + Real.log (8 * (q : ℝ)) ≤ Real.log X at hL
  have hL1 : 1 ≤ Real.log X := by linarith
  have hsq : 1 ≤ Real.sqrt (X : ℝ) := Real.le_sqrt_of_sq_le (by simpa using hx1)
  have absorb : B ≤ B * (Real.sqrt (X : ℝ) * Real.log X ^ 2) :=
    le_mul_of_one_le_right hB (one_le_mul_of_one_le_of_one_le hsq (one_le_pow₀ hL1))
  rw [show 2 * (q : ℝ) * (4 * X) = (8 * q) * X by ring,
    Real.log_mul (by positivity) hx.ne', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by norm_num]
  have hlogSq : (1 + (Real.log (8 * (q : ℝ)) + Real.log X)) ^ 2 ≤ (2*Real.log X)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hpow : 0 ≤ (X : ℝ)^(1/20 : ℝ) := by positivity
  change ‖Real.log X ^ (2 : ℝ)‖ ≤ δ / (2 * K) * ‖(X : ℝ) ^ (1/20 : ℝ)‖ at hs
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hpow] at hs
  change 2 ≤ (X : ℝ)^(11/20 : ℝ) at hl
  have hw : (X : ℝ)^(11/20 : ℝ) ≤ 2 * (width X : ℝ) := by
    dsimp [width]
    linarith only [hl, Nat.lt_floor_add_one ((X : ℝ)^(11/20 : ℝ))]
  have product : Real.sqrt (X : ℝ) * (X : ℝ)^(1/20 : ℝ) = (X : ℝ)^(11/20 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  calc
    _ ≤ A * (2 * Real.sqrt X) * (2 * Real.log X)^2 + B * (Real.sqrt X * Real.log X^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlogSq (by positivity)) absorb
    _ = (8*A+B) * (Real.sqrt X * Real.log X^2) := by ring
    _ ≤ K * (Real.sqrt X * (δ/(2*K) * (X : ℝ)^(1/20 : ℝ))) := by
      apply mul_le_mul (show 8*A+B ≤ K by dsimp [K]; linarith)
        (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (by positivity) hK.le
    _ = (δ/2) * (X : ℝ)^(11/20 : ℝ) := by rw [← product]; field_simp
    _ ≤ δ * (width X : ℝ) := by linarith only [mul_le_mul_of_nonneg_left hw hδ.le]

end PrimeHalfGap.Wheel
end

/- CenteredResidue.  -/
section
open Filter Finset
open scoped Classical Topology

namespace PrimeHalfGap.Wheel

private theorem prime_of_mem_wheel {w p : ℕ} (h : p ∈ primes w) : p.Prime :=
  (mem_filter.mp h).2

theorem wheelModulus_pos (w : ℕ) : 0 < wheelModulus w :=
  prod_pos (fun _ h => (prime_of_mem_wheel h).pos)

theorem normalizer_eq_modulus_div_totient (w : ℕ) :
    normalizer w = (wheelModulus w : ℝ) / ((wheelModulus w).totient : ℝ) := by
  have support : (wheelModulus w).primeFactors = primes w :=
    Nat.primeFactors_prod (fun _ => prime_of_mem_wheel)
  have euler := Nat.totient_mul_prod_primeFactors (wheelModulus w)
  rw [support] at euler
  have multiplied : (wheelModulus w).totient * wheelModulus w =
      (∏ p ∈ primes w, (p-1)) * wheelModulus w := by
    exact euler.trans (Nat.mul_comm (wheelModulus w) (∏ p ∈ primes w, (p-1)))
  have totient_eq := Nat.eq_of_mul_eq_mul_right (wheelModulus_pos w) multiplied
  have positive (p : ℕ) (hp : p ∈ primes w) : (1 : ℝ) < p := by
    exact_mod_cast (prime_of_mem_wheel hp).one_lt
  calc
    _ = ∏ p ∈ primes w, (p : ℝ) / ((p : ℝ)-1) := by
      unfold normalizer
      apply prod_congr rfl
      intro p hp
      have h₀ : (p : ℝ) ≠ 0 := by linarith [positive p hp]
      have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith [positive p hp]
      have hq : 1 - 1/(p:ℝ) = ((p:ℝ)-1)/p := by field_simp
      rw [hq, inv_div]
    _ = _ := by
      rw [prod_div_distrib, totient_eq, wheelModulus]
      simp only [Nat.cast_prod]
      congr 1
      apply prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (prime_of_mem_wheel hp).one_le, Nat.cast_one]

private theorem weight_eq_coprime (w n : ℕ) :
    weight w n = (if n.Coprime (wheelModulus w) then normalizer w else 0) := by
  unfold weight
  have good : (∀ p ∈ primes w, ¬ p ∣ n) ↔ n.Coprime (wheelModulus w) := by
    rw [wheelModulus, Nat.coprime_prod_right_iff]
    exact forall₂_congr (fun p hp => (prime_of_mem_wheel hp).coprime_iff_not_dvd.symm.trans
      ⟨Nat.Coprime.symm, Nat.Coprime.symm⟩)
  simp only [good]

private theorem prime_coprime_wheel {w n : ℕ} (hp : n.Prime) (hw : w < n) :
    n.Coprime (wheelModulus w) := by
  rw [wheelModulus, Nat.coprime_prod_right_iff]
  intro p h
  have hi := (mem_Icc.mp (mem_filter.mp h).1).2
  exact (Nat.coprime_primes hp (prime_of_mem_wheel h)).mpr (by omega)

private theorem coprime_of_residue {W n : ℕ} (hW : 0 < W) {r : ZMod W}
    (h : (n : ZMod W) = r) : n.Coprime W ↔ r.val.Coprime W := by
  let : NeZero W := ⟨hW.ne'⟩
  have h' : (n : ZMod W) = (r.val : ZMod W) := h.trans (ZMod.natCast_zmod_val r).symm
  have mod_eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
  unfold Nat.Coprime
  rw [Nat.gcd_comm n W, Nat.gcd_comm r.val W, Nat.gcd_rec W n, Nat.gcd_rec W r.val, mod_eq]

theorem centered_residue_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (w L U : ℕ) (r : ZMod (wheelModulus w)),
      w ≤ L → 2 ≤ L → L ≤ U →
      |∑ n ∈ (Ioc L U).filter (fun n : ℕ => (n : ZMod (wheelModulus w)) = r),
        (PrimeHalfGap.weight n - weight w n)| ≤
        C * Real.sqrt (U : ℝ) * (1 + Real.log (2*(wheelModulus w : ℝ)*U))^2 +
          |normalizer w| * (wheelModulus w : ℝ) := by
  obtain ⟨C, Cpos, estimate⟩ := Progression.prime_log_progression_interval
  refine ⟨C, Cpos, ?_⟩
  intro w L U r hwL hL hLU
  let W := wheelModulus w
  have hW : 0 < W := wheelModulus_pos w
  let : NeZero W := ⟨hW.ne'⟩
  let S := (Ioc L U).filter (fun n : ℕ => (n : ZMod W) = r)
  change |∑ n ∈ S, (PrimeHalfGap.weight n - weight w n)| ≤
    C * Real.sqrt (U : ℝ) * (1 + Real.log (2*(W : ℝ)*U))^2 + |normalizer w| * (W : ℝ)
  have hres (n : ℕ) (hn : n ∈ S) : n.Coprime W ↔ r.val.Coprime W :=
    coprime_of_residue hW (mem_filter.mp hn).2
  by_cases cop : r.val.Coprime W
  · have primeSum : (∑ n ∈ S, PrimeHalfGap.weight n) =
        ∑ n ∈ (Ioc L U).filter (fun n : ℕ => n % W = r.val % W ∧ n.Prime), Real.log n := by
      simp only [PrimeHalfGap.weight, ← Finset.sum_filter, S, Finset.filter_filter]
      congr 1
      ext n
      have same : (n : ZMod W) = r ↔ n % W = r.val % W := by
        simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff' n r.val W
      simp only [mem_filter, same]
    have wheelSum : (∑ n ∈ S, weight w n) = normalizer w * (S.card : ℝ) := by
      calc
        _ = ∑ _n ∈ S, normalizer w := by
          apply sum_congr rfl
          intro n hn
          rw [weight_eq_coprime, ite_eq_left ((hres n hn).mpr cop)]
        _ = _ := by simp [mul_comm]
    have per : |(S.card : ℝ) - ((U : ℝ) - L)/W| ≤ W := by
      have bound := residues_window hW {r} L (U-L)
      simpa [S, Nat.add_sub_of_le hLU, Nat.cast_sub hLU] using bound
    have cancel : normalizer w * (((U : ℝ) - L)/W) = ((U : ℝ) - L)/W.totient := by
      rw [normalizer_eq_modulus_div_totient]
      have h₀ : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
      have h₁ : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW).ne'
      change (W : ℝ) / W.totient * (((U : ℝ) - L) / W) = _
      field_simp
    have wheelErr : |(∑ n ∈ S, weight w n) - ((U : ℝ) - L)/W.totient| ≤
        |normalizer w| * (W : ℝ) := by
      rw [wheelSum, ← cancel, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left per (abs_nonneg _)
    rw [Finset.sum_sub_distrib]
    apply (abs_sub_le _ (((U:ℝ)-L)/W.totient) _).trans
    rw [abs_sub_comm (((U:ℝ)-L)/W.totient)]
    refine add_le_add ?_ wheelErr
    rw [primeSum]
    exact estimate W r.val L U hW cop hL hLU
  · have zero : (∑ n ∈ S, (PrimeHalfGap.weight n - weight w n)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have notcop : ¬n.Coprime W := mt (hres n hn).mp cop
      have above := hwL.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
      have notprime : ¬n.Prime := fun hp => notcop (prime_coprime_wheel hp above)
      rw [PrimeHalfGap.weight, ite_eq_right notprime, weight_eq_coprime, ite_eq_right notcop, sub_zero]
    rw [zero, abs_zero]
    positivity

private theorem endpoint_scale_le {W U X : ℕ} {C : ℝ}
    (hW : 0 < W) (hU : 2 ≤ U) (hUX : U ≤ 4 * X) (hC : 0 ≤ C) :
    C * Real.sqrt (U : ℝ) * (1 + Real.log (2*(W : ℝ)*U))^2 ≤
      C * Real.sqrt (4*(X : ℝ)) * (1 + Real.log (8*(W : ℝ)*X))^2 := by
  have hU' : (2 : ℝ) ≤ U := by exact_mod_cast hU
  have hUX' : (U : ℝ) ≤ 4*(X : ℝ) := by exact_mod_cast hUX
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast Nat.succ_le_of_lt hW
  have arg_ge : (1 : ℝ) ≤ 2*(W : ℝ)*U := by
    nlinarith only [hU', mul_le_mul_of_nonneg_right hW' (Nat.cast_nonneg U : (0:ℝ) ≤ U)]
  have arg_le : 2*(W : ℝ)*U ≤ 8*(W : ℝ)*X := by
    calc
      _ ≤ 2*(W : ℝ)*(4*(X : ℝ)) := mul_le_mul_of_nonneg_left hUX' (by positivity)
      _ = _ := by ring
  have hlog := Real.log_le_log (by linarith : 0 < 2*(W : ℝ)*U) arg_le
  have square : (1 + Real.log (2*(W : ℝ)*U))^2 ≤
      (1 + Real.log (8*(W : ℝ)*X))^2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg arg_ge]) (by linarith) 2
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUX') hC)
    square (sq_nonneg _) (by positivity)

theorem centered_residue_eventually (w : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (L U : ℕ) (r : ZMod (wheelModulus w)),
      w ≤ L → 2 ≤ L → L ≤ U → U ≤ 4 * X →
      |∑ n ∈ (Ioc L U).filter (fun n : ℕ => (n : ZMod (wheelModulus w)) = r),
        (PrimeHalfGap.weight n - weight w n)| ≤ δ * (width X : ℝ) := by
  obtain ⟨C, hC, bound⟩ := centered_residue_bound
  let W := wheelModulus w
  let B := |normalizer w| * (W : ℝ)
  have hW : 0 < W := wheelModulus_pos w
  have hB : 0 ≤ B := by dsimp [B]; positivity
  filter_upwards [linear_error_eventually W hW C B δ hC.le hB hδ] with X scale
  intro L U r hwL hL hLU hUX
  have sameLog : 2*(W:ℝ)*(4*(X:ℝ)) = 8*(W:ℝ)*X := by ring
  rw [sameLog] at scale
  have endpoint := endpoint_scale_le hW (hL.trans hLU) hUX hC.le
  exact (bound w L U r hwL hL hLU).trans ((add_le_add endpoint (le_refl B)).trans scale)

end PrimeHalfGap.Wheel
end

/- LiteratureSiegel.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.SmallInput

def exceptionalAt (w : ℕ) (c₀ : ℝ) : Prop :=
  ∃ q : ℕ, ∃ _hq : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ,
    0 < β ∧ β < 1 ∧ 1-c₀/Real.log w ≤ β ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0

theorem no_exceptional_cutoff (B : ℕ) (hB : 1 ≤ B) {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ X : ℕ in atTop, ¬exceptionalAt (MovingScale.cutoff B X) c₀ := by
  have hg : Tendsto (fun X : ℕ => Real.log (MovingScale.cutoff B X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (cutoff_growth hB).1)
  filter_upwards [hg.eventually_gt_atTop (2*c₀)] with X hlarge
  rintro ⟨q,hq,χ,β,hβ,hβ1,hregion,hz⟩
  let _ : NeZero q := hq
  have hz' := LFunction_eq_zero_re q χ (β : ℂ) (by simpa only [Complex.ofReal_re] using hβ)
    (by simpa only [Complex.ofReal_re] using hβ1) hz
  have hlog : 0 < Real.log (MovingScale.cutoff B X : ℝ) := by linarith
  have hfrac : c₀/Real.log (MovingScale.cutoff B X : ℝ) < 1/2 := (div_lt_iff₀ hlog).mpr (by linarith)
  rw [Complex.ofReal_re] at hz'
  linarith

theorem wheel_eq_cramer (w n : ℕ) : Wheel.weight w n =
    (Wheel.wheelModulus w : ℝ) / ((Wheel.wheelModulus w).totient : ℝ) *
      (if n.Coprime (Wheel.wheelModulus w) then (1:ℝ) else 0) := by
  have good : (∀ p ∈ Wheel.primes w, ¬p ∣ n) ↔ n.Coprime (Wheel.wheelModulus w) := by
    rw [Wheel.wheelModulus, Nat.coprime_prod_right_iff]
    exact forall₂_congr (fun p hp => ((Finset.mem_filter.mp hp).2 : p.Prime).coprime_iff_not_dvd.symm.trans
      ⟨Nat.Coprime.symm, Nat.Coprime.symm⟩)
  simp only [Wheel.weight, good, Wheel.normalizer_eq_modulus_div_totient]
  split_ifs <;> simp

end PrimeHalfGap.SmallInput
end

/- FrozenSingleInput.  -/
section
namespace PrimeHalfGap

def FrozenHalfGapStatement : Prop := (by
  classical
  exact
    let H : ℕ → ℕ := fun X => ⌊Real.rpow (X : ℝ) (11 / 20 : ℝ)⌋₊
    let w : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
    let R : ℕ → ℕ → ℝ := fun X m =>
      ∑ d ∈ Finset.Ioc (H X) (2 * H X), w d * w (m - d) * w (m + d)
    let S : ℕ → ℕ → ℝ := fun X m =>
      9 * ∏ q ∈ (Finset.Icc 5 X).filter Nat.Prime,
        (1 - (if q ∣ m then 1 else 3 : ℝ) / (q : ℝ)) /
          (1 - 1 / (q : ℝ)) ^ 3
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
        (∑ m ∈ (Finset.Ioc M (M + H X)).filter (fun m => 6 ∣ m),
          (R X m - (H X : ℝ) * S X m) ^ 2) ≤ ε * (H X : ℝ) ^ 3)

theorem frozen_of_small_interval_uniformity
    (h : SmallInput.LambdaIntervalUniformity 192) : FrozenHalfGapStatement := by
  have hz : 1 ≤ 192 := by decide
  exact (frozen_iff_shifted_pairs hz (SmallInput.small_gap_global_of_lambda hz
    (Wheel.normalizer_cutoff_le_log 192 hz) h)).2 shifted_prime_pairs_proved

theorem frozen_of_dyadic_lambda_estimate
    (h : SmallInput.DyadicLambdaEstimate192) : FrozenHalfGapStatement :=
  frozen_of_small_interval_uniformity (SmallInput.uniformity_of_dyadic h)

end PrimeHalfGap
end

/- FourPrimeCenterSixUpper.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry
open MovingScale HalfGapEuler

theorem center_model_energy : ∃ K:ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ M : ℕ, X≤M → M≤2*X → ∑ m ∈ centers M (width X), (localModel X m)^2 ≤ K*(width X:ℝ) := by
  obtain ⟨C,hC,_,hZ⟩ := window_moment_bounds
  refine ⟨162*C,by positivity,?_⟩
  filter_upwards [quarter_negligible 1 zero_lt_one,eventually_ge_atTop (1:ℕ)] with X hx hX
  intro M _ hMX
  let H:=width X
  have hd := hZ X M H hX hMX (width_le hX)
  have hb := B_bounds X
  have hz (m:ℕ) : (localModel X m)^2 ≤ 81*(Z X m)^2 := by
    rw [localModel_eq_Z]
    change (9*B X*Z X m)^2 ≤ _
    have hs := pow_le_pow_left₀ hb.1 hb.2 2
    rw [one_pow] at hs
    rw [mul_pow,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (Z X m))]
  calc
    _ ≤ ∑ m ∈ centers M H, 81*(Z X m)^2 := sum_le_sum fun m _ => hz m
    _ ≤ ∑ m ∈ Ioc M (M+H), 81*(Z X m)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 81*(C*((H:ℝ)+(3*(X:ℝ))^(1/4:ℝ))) := by rw [←mul_sum];gcongr
    _ ≤ _ := by dsimp only [H] at *; linarith only [mul_le_mul_of_nonneg_left hx hC.le]

def CenterFirstSmall (f : ℕ→ℕ→ℕ→ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X≤M → M≤2*X →
    |∑ m ∈ centers M (width X),localModel X m*f X M m| ≤ ε*(width X:ℝ)^2

theorem center_first_of_global {f:ℕ→ℕ→ℕ→ℝ} (hf:globalSmall f) : CenterFirstSmall f := by
  obtain ⟨K,hK,energy⟩:=center_model_energy
  intro ε hε
  filter_upwards [energy,hf (ε^2/K) (by positivity)] with X hS he
  intro M hM hMX
  let H:=width X
  let A:=∑ m ∈ centers M H,localModel X m*f X M m
  have hc:=sum_mul_sq_le_sq_mul_sq (centers M H) (localModel X) (f X M)
  have hsq:A^2 ≤ (ε*(H:ℝ)^2)^2 := calc
    _ ≤ _ := hc
    _ ≤ (K*(H:ℝ))*((ε^2/K)*(H:ℝ)^3) := mul_le_mul (hS M hM hMX) (he M hM hMX)
      (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
    _ = _ := by field_simp
  change |A|≤ ε*(H:ℝ)^2
  have hn : 0≤ε*(H:ℝ)^2 := by positivity
  rw [←sq_abs] at hsq
  nlinarith only [hsq,hn,abs_nonneg A]

theorem full_center_first_small (hsmall:CenterFirstSmall (smallGapDiscrepancy 192)) :
    CenterFirstSmall (fun X _ m => count (width X) m - (width X:ℝ)*localModel X m) := by
  have hlarge:=center_first_of_global shifted_prime_pairs_proved
  have hmodel:=center_first_of_global (f:=fun X _ m => screened (cutoff 192 X) (width X) m -
    (width X:ℝ)*localModel X m) (dynamic_model_mean_square (by decide:1≤192))
  intro ε hε
  have hδ : 0<ε/3:=by positivity
  filter_upwards [hsmall (ε/3) hδ,hlarge (ε/3) hδ,hmodel (ε/3) hδ] with X hs hl hr
  intro M hM hX
  let H:=width X
  let S:=localModel X
  let x m:=smallGapDiscrepancy 192 X M m
  let y m:=shiftedPrimePairs 192 X M m
  let z m:=screened (cutoff 192 X) H m-(H:ℝ)*S m
  have eq (m:ℕ) : count H m - (H:ℝ)*S m = x m+y m+z m := by
    have t := moving_split 192 X M m; dsimp only [H,S,x,y,z];linarith only [t]
  change |∑ m ∈ centers M H,S m*(count H m-(H:ℝ)*S m)|≤ε*(H:ℝ)^2
  simp_rw [eq,mul_add,sum_add_distrib]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  linarith only [hs M hM hX,hl M hM hX,hr M hM hX]

def SixPrimeUpper : Prop :=
  ∀ ε:ℝ, 0<ε → ∀ᶠ X : ℕ in atTop, let H:=width X
    ∀ M:ℕ, X≤M → M≤2*X → ∑ m ∈ centers M H, distinctPairs H m ≤
      (H:ℝ)^2*(∑ m ∈ centers M H,(localModel X m)^2) + ε*(H:ℝ)^3

theorem remainder_identity (X M H:ℕ) :
    remainder X M H =
      (∑ m ∈ centers M H,distinctPairs H m) - (H:ℝ)^2*(∑ m ∈ centers M H,(localModel X m)^2) -
        2*H*(∑ m ∈ centers M H,localModel X m*(count H m-(H:ℝ)*localModel X m)) := by
  unfold remainder;rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl;intro m _;ring

theorem frozen_iff_six_prime_upper (hsmall:CenterFirstSmall (smallGapDiscrepancy 192)) :
    FrozenHalfGapStatement ↔ SixPrimeUpper := by
  have hfirst:=full_center_first_small hsmall
  change (∀ ε:ℝ,0<ε → ∃ X₀:ℕ,10≤X₀ ∧ ∀ X≥X₀,∀ M:ℕ,X≤M → M≤2*X →
    variance X M (width X)≤ε*(width X:ℝ)^3) ↔ _
  rw [sufficient_and_necessary]
  constructor
  · intro hr ε hε
    obtain ⟨N,_,hh⟩:=hr (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N,hfirst (ε/4) (by positivity)] with X hX hf
    dsimp only
    intro M hM hMX
    have hs := (abs_le.mp (hf M hM hMX)).2
    have h:=hh X hX M hM hMX
    rw [remainder_identity] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (width X))]
  · intro h ε hε
    have ev : ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X → remainder X M (width X) ≤ ε*(width X:ℝ)^3 := by
      filter_upwards [h (ε/2) (by positivity),hfirst (ε/4) (by positivity)] with X hu hf
      intro M hM hMX
      have hs := (abs_le.mp (hf M hM hMX)).1
      have hh := hu M hM hMX
      rw [remainder_identity]
      nlinarith only [hh,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (width X))]
    obtain ⟨N,hN⟩ := eventually_atTop.mp ev
    exact ⟨max 10 N,le_max_left ..,fun X hX => hN X ((le_max_right ..).trans hX)⟩

theorem frozen_iff_off_diagonal_six : FrozenHalfGapStatement ↔ SixPrimeUpper :=
  frozen_iff_six_prime_upper center_singular_prime_first_moment

end PrimeHalfGap.Dispersion.Geometry
end

/- SixPrimeSharpLower.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry

theorem six_prime_sharp_lower (ε:ℝ) (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop, let H:=width X; ∀ M:ℕ,X≤M → M≤2*X →
     (H:ℝ)^2*(∑m∈centers M H,(localModel X m)^2)-ε*(H:ℝ)^3 ≤
       ∑m∈centers M H,distinctPairs H m := by
  have first:=full_center_first_small center_singular_prime_first_moment
  filter_upwards [first (ε/4) (by positivity),diagonal_negligible (ε/2) (by positivity)] with X hf hd
  intro H M hlo hhi
  have vpos : 0≤variance X M H := sum_nonneg (fun m _=>sq_nonneg _)
  rw [variance_eq,remainder_identity] at vpos
  have hlo' := (abs_le.mp (hf M hlo hhi)).1
  have bound := hd M hhi
  nlinarith only [vpos,bound,mul_le_mul_of_nonneg_left hlo' (Nat.cast_nonneg (α:=ℝ) H)]

theorem many_centers (M H:ℕ) : H/6≤(centers M H).card := by
  let g (j:ℕ):=6*(M/6+j+1)
  have inj : Function.Injective g := by intro i j he;dsimp [g] at he;omega
  have sub : (range (H/6)).image g ⊆ centers M H := by
    intro m hm
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hm
    have hj':j<H/6:=mem_range.mp hj
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨by dsimp [g];omega,by dsimp [g];omega⟩,⟨_,rfl⟩⟩
  simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

theorem center_model_lower (X M H:ℕ) (hX:4≤X) :
    (H/6:ℕ)*(27/8:ℝ)^2 ≤ ∑m∈centers M H,(localModel X m)^2 := by
  have hk (m:ℕ) : (27/8:ℝ)≤localModel X m := HalfGapEuler.singular_series_lower X m hX
  calc
    _ ≤ ((centers M H).card:ℝ)*(27/8:ℝ)^2 := by gcongr;exact_mod_cast many_centers M H
    _ = ∑m∈centers M H,(27/8:ℝ)^2 := by simp
    _ ≤ _ := sum_le_sum (fun m _=>pow_le_pow_left₀ (by norm_num) (hk m) _)

theorem six_prime_positive_mass :
    ∀ᶠ X:ℕ in atTop, let H:=width X
      ∀ M:ℕ,X≤M → M≤2*X → (9/5:ℝ)*(H:ℝ)^3 ≤ ∑m∈centers M H,distinctPairs H m := by
  filter_upwards [six_prime_sharp_lower (1/100) (by norm_num),eventually_ge_atTop (4:ℕ),
    Wheel.width_tendsto_atTop.eventually_ge_atTop 220] with X h hX hH
  intro H M hlo hhi
  have hr : (H:ℝ)≤6*((H/6:ℕ):ℝ)+5 := by exact_mod_cast (show H≤6*(H/6)+5 by omega)
  have h220 : (220:ℝ)≤H := by exact_mod_cast hH
  have hlin : (9/5+1/100:ℝ)*(H:ℝ) ≤ ((H/6:ℕ):ℝ)*(27/8:ℝ)^2 := by nlinarith only [hr,h220]
  have hfirst := hlin.trans (center_model_lower X M H hX)
  have hfinal:=h M hlo hhi
  nlinarith only [mul_le_mul_of_nonneg_left hfirst (sq_nonneg (H:ℝ)),hfinal]

end PrimeHalfGap.Dispersion.Geometry
end

/- PrimeGapWitnesses.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry

theorem exists_large_center (ε:ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let H:=width X
      ∀ M:ℕ,X≤M → M≤2*X → ∃m∈centers M H,(H:ℝ)*(localModel X m-ε) ≤ count H m := by
  have first:=full_center_first_small center_singular_prime_first_moment
  filter_upwards [first (ε/4) (by positivity),eventually_ge_atTop (4:ℕ),
    Wheel.width_tendsto_atTop.eventually_ge_atTop 42] with X hfirst hX hw
  intro H M hM hM'
  have h42 : 42≤H := hw
  have hH : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hn : (H:ℝ) ≤ 7*((centers M H).card:ℝ) := by
    have hc:=many_centers M H
    exact_mod_cast (show H≤7*(centers M H).card by omega)
  by_contra! bad
  let S:=localModel X
  have step (m:ℕ) (hm:m∈centers M H) : S m*(count H m-H*S m) ≤ -(3*ε*(H:ℝ)) := by
    have hs : (27/8:ℝ)≤S m := HalfGapEuler.singular_series_lower X m hX
    have hb := bad m hm
    change count H m < H*(S m-ε) at hb
    have hsl : 3≤S m := by linarith
    have hsub : count H m-H*S m ≤ -(ε*(H:ℝ)) := by linarith
    have hεH : 0≤ε*(H:ℝ) := mul_nonneg hε.le hH.le
    nlinarith only [mul_le_mul_of_nonneg_left hsub (show 0≤S m by linarith),
      mul_le_mul_of_nonneg_right hsl hεH]
  have row : ∑m∈centers M H,S m*(count H m-H*S m) ≤ -((centers M H).card:ℝ)*(3*ε*H) := by
    apply (sum_le_sum step).trans_eq
    simp [nsmul_eq_mul]
  have lo := (abs_le.mp (hfirst M hM hM')).1
  change -(ε/4*(H:ℝ)^2)≤∑m∈centers M H,S m*(count H m-H*S m) at lo
  have hp : 0<ε*(H:ℝ)^2 := by positivity
  nlinarith only [row,lo,hp,mul_le_mul_of_nonneg_right hn (show 0≤ε*(H:ℝ) by positivity)]

noncomputable def primeGaps (H m:ℕ) :=
  (Ioc H (2*H)).filter (fun d=>d.Prime ∧ (m-d).Prime ∧ (m+d).Prime)

theorem center_count_le_card (X M H m:ℕ) (hX:5≤X) (hl:H≤X) (hM:M≤2*X) (hm:m∈centers M H) :
    count H m ≤ ((primeGaps H m).card:ℝ)*(2*Real.log X)^3 := by
  classical
  have mhi := (mem_Ioc.mp (mem_filter.mp hm).1).2
  have exact_sum : count H m = ∑d∈primeGaps H m,term m d := by
    unfold count primeGaps
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hd:d.Prime <;> by_cases h₁:(m-d).Prime <;> by_cases h₂:(m+d).Prime <;> simp [term,weight,hd,h₁,h₂]
  rw [exact_sum]
  apply (sum_le_sum (g:=fun _=> (2*Real.log (X:ℝ))^3) _).trans_eq (by simp)
  intro d hd
  have dhi := (mem_Ioc.mp (mem_filter.mp hd).1).2
  obtain ⟨h1,h1'⟩ := weight_bounds hX (show d≤5*X by omega)
  obtain ⟨h2,h2'⟩ := weight_bounds hX (show m-d≤5*X by omega)
  obtain ⟨h3,h3'⟩ := weight_bounds hX (show m+d≤5*X by omega)
  dsimp [term]
  rw [pow_succ,pow_two]
  gcongr

theorem exists_many_prime_gaps :
    ∀ᶠ X : ℕ in atTop, let H:=width X
      ∀ M:ℕ,X≤M → M≤2*X → ∃m∈centers M H,
        (3/8:ℝ)*H/(Real.log X)^3 ≤ ((primeGaps H m).card:ℝ) := by
  filter_upwards [exists_large_center (3/8) (by norm_num),eventually_ge_atTop (5:ℕ)] with X hx hX
  intro H M hlo hhi
  obtain ⟨m,hm,hb⟩ := hx M hlo hhi
  refine ⟨m,hm,?_⟩
  have hs : (27/8:ℝ)≤localModel X m := HalfGapEuler.singular_series_lower X m (by omega)
  have hw:=center_count_le_card X M H m hX (width_le (by omega)) hhi hm
  have hL : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  apply (div_le_iff₀ (pow_pos hL _)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) H),hb,hw]

end PrimeHalfGap.Dispersion.Geometry
end

/- PrimeGapCenterMass.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry
open MovingScale PhaseTransfer

def UnweightedFirst (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
    |∑ m ∈ centers M (width X), f X M m| ≤ ε * (width X : ℝ)^2

theorem unweighted_of_global {f} (hf : globalSmall f) : UnweightedFirst f := by
  intro ε hε
  filter_upwards [hf (ε^2) (by positivity)] with X hx
  intro M hlo hhi
  let H := width X
  have hc : ((centers M H).card : ℝ) ≤ H := by exact_mod_cast
    (show (centers M H).card ≤ H from (card_filter_le ..).trans (by simp))
  have hcs := sum_mul_sq_le_sq_mul_sq (centers M H) (fun _ => (1:ℝ)) (f X M)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul,mul_one] at hcs
  have he := hx M hlo hhi
  have hsq : (∑ m∈centers M H, f X M m)^2 ≤ (ε*(H:ℝ)^2)^2 := calc
    _ ≤ _ := hcs
    _ ≤ (H:ℝ) * (ε^2 * (H:ℝ)^3) :=
      mul_le_mul hc he (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring
  rw [←sq_abs] at hsq
  have hp : 0≤ε*(H:ℝ)^2 := by positivity
  exact le_of_sq_le_sq hsq hp

theorem residue_six_small_first : UnweightedFirst (smallGapDiscrepancy 192) := by
  intro ε hε
  filter_upwards [center_linear_prime_first_moment 0 (by decide) hε] with X hx
  intro M hlo hhi
  let H:=width X
  let F:=smallGapDiscrepancy 192 X M
  have hr : RealRep 1 (fun m : ℕ => if 6∣m then 1 else 0) := by
    simpa [RealRep,ZMod.natCast_eq_zero_iff,apply_ite] using rep_residue (0:ZMod 6)
  have h := weighted_linear_family (Ioc M (M+H)) F _ hr
    (show 0≤ε*(H:ℝ)^2 by positivity) (fun θ=>by simpa [F,H,smallGapDiscrepancy] using hx M hlo hhi θ)
  simpa [centers,sum_filter,ite_mul] using h

theorem full_unweighted_prime_first :
    UnweightedFirst (fun X _ m => count (width X) m - (width X:ℝ)*localModel X m) := by
  have hlarge:=unweighted_of_global shifted_prime_pairs_proved
  have hmodel:=unweighted_of_global (f:=fun X _ m => screened (cutoff 192 X) (width X) m -
    (width X:ℝ)*localModel X m) (dynamic_model_mean_square (by decide:1≤192))
  intro ε hε
  have hd : 0<ε/3 := by positivity
  filter_upwards [residue_six_small_first (ε/3) hd,hlarge (ε/3) hd,hmodel (ε/3) hd] with X hs hl hr
  intro M hlo hhi
  let H:=width X
  have eq (m:ℕ) : count H m - (H:ℝ)*localModel X m =
      smallGapDiscrepancy 192 X M m+shiftedPrimePairs 192 X M m+
        (screened (cutoff 192 X) H m-(H:ℝ)*localModel X m) := by
    have t := moving_split 192 X M m;dsimp only [H];linarith
  change |∑ m∈centers M H,(count H m - (H:ℝ)*localModel X m)| ≤ ε*(H:ℝ)^2
  simp_rw [eq,sum_add_distrib]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  linarith only [hs M hlo hhi,hl M hlo hhi,hr M hlo hhi]

end PrimeHalfGap.Dispersion.Geometry
end
