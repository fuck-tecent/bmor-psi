import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part006
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part010
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part012
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part013
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part014
import Mathlib

/- TruncatedPairs.  -/
section
open Filter Finset
open scoped Classical

namespace PrimeHalfGap

noncomputable def truncatedWeight (z k d : ℕ) : ℝ :=
  Wheel.normalizer z * Wheel.Bonferroni.partialSum ((Wheel.Rough.primesDividing (Wheel.primes z) d).card) k

noncomputable def shiftedPairKernel (z m d : ℕ) : ℝ :=
  weight (m-d) * weight (m+d) - Wheel.weight z (m-d) * Wheel.weight z (m+d)

noncomputable def truncatedShiftedPrimePairs (B X _M m : ℕ) : ℝ :=
  let z := MovingScale.cutoff B X
  ∑ d ∈ Ioc (width X) (2*width X), truncatedWeight z (MovingScale.depth X) d * shiftedPairKernel z m d

noncomputable def pairTruncationError (B X M m : ℕ) : ℝ :=
  shiftedPrimePairs B X M m - truncatedShiftedPrimePairs B X M m

private theorem rough_weight_eq_indicator (z n : ℕ) :
    Wheel.weight z n = Wheel.normalizer z * (if (Wheel.Rough.primesDividing (Wheel.primes z) n).card = 0 then 1 else 0) := by
  have he : (Wheel.Rough.primesDividing (Wheel.primes z) n).card = 0 ↔ ∀ p ∈ Wheel.primes z, ¬p∣n := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp [Wheel.Rough.primesDividing]
  by_cases h : ∀ p ∈ Wheel.primes z, ¬p∣n
  · simp [Wheel.weight, he]
  · simp [Wheel.weight, he, h]

theorem trunc_weight_l1 {z : ℕ} (hz : 1 ≤ z) (H k : ℕ) :
    ∑ d ∈ Ioc H (2*H), |Wheel.weight z d - truncatedWeight z k d| ≤
      (z:ℝ) * ((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k*Real.exp 3) := by
  have hn := Wheel.normalizer_bounds hz
  have hp : Wheel.Rough.activePrimes z 1 = Wheel.primes z := by
    apply filter_true_of_mem
    intro p h
    exact fun hd => (mem_filter.mp h).2.ne_one (Nat.dvd_one.mp hd)
  have h := Wheel.Rough.truncation_l1 (z := z) (q := 1) (r := 0) hz (by decide) (by decide) H H k
  simp only [hp, Nat.modEq_one, Finset.filter_true, Nat.cast_one, div_one] at h
  simp only [rough_weight_eq_indicator, truncatedWeight, ← mul_sub, abs_mul, abs_of_nonneg hn.1, ← Finset.mul_sum]
  rw [two_mul H]
  apply (mul_le_mul_of_nonneg_left h hn.1).trans
  exact mul_le_mul_of_nonneg_right hn.2 (by positivity)

theorem kernel_bound {X M H z m d : ℕ} (hX : 16 ≤ X) (hM : M ≤ 2*X) (hH : H ≤ X)
    (hz : 1 ≤ z) (hl : Real.log (X:ℝ) ≤ 2*z) (hm : m ∈ centers M H) (hd : d ∈ Ioc H (2*H)) :
    |shiftedPairKernel z m d| ≤ 16*(z:ℝ)^2 := by
  have hmU := (mem_Ioc.mp (mem_filter.mp hm).1).2
  have hdU := (mem_Ioc.mp hd).2
  have hwl := weight_bounds (by omega : 5 ≤ X) (by omega : m-d ≤ 5*X)
  have hwr := weight_bounds (by omega : 5 ≤ X) (by omega : m+d ≤ 5*X)
  have hL : 0 ≤ Real.log (X:ℝ) := Real.log_natCast_nonneg _
  have hprim : weight (m-d)*weight (m+d) ≤ 16*(z:ℝ)^2 := by
    have he := mul_le_mul (hwl.2.trans (by linarith : 2*Real.log (X:ℝ) ≤ 4*z))
      (hwr.2.trans (by linarith : 2*Real.log (X:ℝ) ≤ 4*z)) hwr.1 (by positivity)
    nlinarith only [he]
  have hn := Wheel.normalizer_bounds hz
  have hrough (n : ℕ) : 0 ≤ Wheel.weight z n ∧ Wheel.weight z n ≤ z := by
    unfold Wheel.weight
    split_ifs
    · exact hn
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have hc := mul_le_mul (hrough (m-d)).2 (hrough (m+d)).2 (hrough _).1 (Nat.cast_nonneg _)
  unfold shiftedPairKernel
  apply abs_le.mpr
  constructor
  · nlinarith only [hc, mul_nonneg hwl.1 hwr.1, sq_nonneg (z:ℝ)]
  · linarith only [hprim, mul_nonneg (hrough (m-d)).1 (hrough (m+d)).1]

theorem truncation_pair_pointwise {B X M m : ℕ} (hX : 16 ≤ X) (hM : M ≤ 2*X)
    (hz : 1 ≤ MovingScale.cutoff B X) (hl : Real.log (X:ℝ) ≤ 2*MovingScale.cutoff B X)
    (hm : m ∈ centers M (width X)) :
    let z := MovingScale.cutoff B X
    let k := MovingScale.depth X
    |pairTruncationError B X M m| ≤ 16*(z:ℝ)^3*
      ((width X:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k*Real.exp 3) := by
  intro z k
  let H := width X
  let D := Ioc H (2*H)
  let E := (H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k*Real.exp 3
  have he : pairTruncationError B X M m = ∑ d ∈ D,
      (Wheel.weight z d - truncatedWeight z k d)*shiftedPairKernel z m d := by
    unfold pairTruncationError shiftedPrimePairs truncatedShiftedPrimePairs
    dsimp only
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => (sub_mul ..).symm)
  rw [he]
  calc
    _ ≤ ∑ d ∈ D, |(Wheel.weight z d - truncatedWeight z k d)*shiftedPairKernel z m d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, |Wheel.weight z d - truncatedWeight z k d| * (16*(z:ℝ)^2) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (kernel_bound hX hM (width_le (by omega)) hz hl hm hd) (abs_nonneg _)
    _ = (∑ d ∈ D, |Wheel.weight z d - truncatedWeight z k d|) * (16*(z:ℝ)^2) := (Finset.sum_mul ..).symm
    _ ≤ ((z:ℝ)*E) * (16*(z:ℝ)^2) := mul_le_mul_of_nonneg_right (trunc_weight_l1 hz H k) (by positivity)
    _ = _ := by dsimp [E,H]; ring

private theorem cutoff_log_bound {B : ℕ} (hB : 1 ≤ B) :
    ∀ᶠ X : ℕ in atTop, Real.log (X:ℝ) ≤ 2*MovingScale.cutoff B X := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop 1, (cutoff_growth hB).1.eventually_ge_atTop 1] with X hX hz
  change 1 ≤ Real.log (X:ℝ) at hX
  have hpow := le_self_pow₀ hX (by omega : B ≠ 0)
  have hf := Nat.lt_floor_add_one ((Real.log (X:ℝ))^B)
  have hz' : (1:ℝ) ≤ MovingScale.cutoff B X := by exact_mod_cast hz
  change (Real.log (X:ℝ))^B < (MovingScale.cutoff B X : ℝ)+1 at hf
  linarith

theorem pair_truncation_globalSmall {B : ℕ} (hB : 1 ≤ B) : globalSmall (pairTruncationError B) := by
  intro ε hε
  let τ := Real.sqrt ε / (16*(1+Real.exp 3))
  have ht : 0 < τ := by dsimp [τ]; positivity
  filter_upwards [MovingScale.errors_eventually hB ht, (cutoff_growth hB).1.eventually_ge_atTop 1,
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop (16:ℕ), cutoff_log_bound hB]
    with X hErr hz hH hX hl
  intro M _ hMX
  let z := MovingScale.cutoff B X
  let k := MovingScale.depth X
  let H := width X
  have hpos : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from hH)
  have h₁ : (z:ℝ)^3*((z:ℝ)+1)^6/(2:ℝ)^k ≤ τ := hErr.1
  have h₂ : (z:ℝ)^(k+3) ≤ τ*(H:ℝ) := (div_le_iff₀ hpos).mp hErr.2
  have hp (m : ℕ) (hm : m ∈ centers M H) : |pairTruncationError B X M m| ≤ Real.sqrt ε * H := by
    calc
      _ ≤ _ := truncation_pair_pointwise hX hMX hz hl hm
      _ = 16*((H:ℝ)*((z:ℝ)^3*((z:ℝ)+1)^6/(2:ℝ)^k)+(z:ℝ)^(k+3)*Real.exp 3) := by
        change 16*(z:ℝ)^3*((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k)+(z:ℝ)^k*Real.exp 3) = _
        rw [pow_add]
        ring
      _ ≤ 16*((H:ℝ)*τ+(τ*(H:ℝ))*Real.exp 3) := by
        gcongr
      _ = _ := by dsimp [τ]; field_simp
  have hc : ((centers M H).card:ℝ) ≤ H := by exact_mod_cast
    (show (centers M H).card ≤ H from (card_filter_le ..).trans (by simp))
  calc
    _ ≤ ∑ _m ∈ centers M H, (Real.sqrt ε * (H:ℝ))^2 := by
      apply sum_le_sum
      intro m hm
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp m hm) 2
    _ = ((centers M H).card:ℝ)*(Real.sqrt ε*(H:ℝ))^2 := by simp
    _ ≤ (H:ℝ)*(Real.sqrt ε*(H:ℝ))^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by rw [mul_pow, Real.sq_sqrt hε.le]; dsimp [H]; ring

theorem shifted_pairs_iff_truncated {B : ℕ} (hB : 1 ≤ B) :
    globalSmall (shiftedPrimePairs B) ↔ globalSmall (truncatedShiftedPrimePairs B) :=
  global_change (e := pairTruncationError B) (fun X M m => Or.inl (by unfold pairTruncationError; ring))
    (pair_truncation_globalSmall hB)

private theorem choose_hit_primes (z d j : ℕ) :
    (((Wheel.Rough.primesDividing (Wheel.primes z) d).card.choose j : ℕ) : ℝ) =
      ∑ T ∈ (Wheel.primes z).powersetCard j, if (∏ p ∈ T,p) ∣ d then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  congr 2
  ext T
  rw [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨ht, hc⟩
    have hs : T ⊆ Wheel.primes z := fun p hp => (mem_filter.mp (ht hp)).1
    have hprime : ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.mp (hs hp)).2
    exact ⟨⟨hs,hc⟩,(Wheel.Rough.product_dvd_of_primes T hprime d).2
      (fun p hp => (mem_filter.mp (ht hp)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hdiv⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hs hp,(dvd_prod_of_mem (fun n : ℕ => n) hp).trans hdiv⟩, hc⟩

theorem truncatedWeight_expansion (z k d : ℕ) :
    truncatedWeight z k d =
      Wheel.normalizer z * ∑ j ∈ range k, (-1 : ℝ)^j *
        ∑ T ∈ (Wheel.primes z).powersetCard j, if (∏ p ∈ T,p) ∣ d then (1 : ℝ) else 0 := by
  simp only [truncatedWeight, Wheel.Bonferroni.partialSum, choose_hit_primes]

theorem truncated_pairs_expansion (B X M m : ℕ) :
    let z := MovingScale.cutoff B X
    let k := MovingScale.depth X
    let D := Ioc (width X) (2*width X)
    truncatedShiftedPrimePairs B X M m =
      Wheel.normalizer z * ∑ j ∈ range k, (-1 : ℝ)^j *
        ∑ T ∈ (Wheel.primes z).powersetCard j,
          ∑ d ∈ D.filter (fun d => (∏ p ∈ T,p) ∣ d), shiftedPairKernel z m d := by
  classical
  intro z k D
  let P := Wheel.primes z
  let K := shiftedPairKernel z m
  calc
    _ = Wheel.normalizer z * ∑ d ∈ D, ∑ j ∈ range k, (-1 : ℝ)^j *
          ∑ T ∈ P.powersetCard j, if (∏ p ∈ T,p) ∣ d then K d else 0 := by
      change (∑ d ∈ D, truncatedWeight z k d * K d) = _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro d _
      rw [truncatedWeight_expansion, mul_assoc, Finset.sum_mul]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply sum_congr rfl
      intro T _
      split_ifs <;> simp
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply sum_congr rfl
      intro T _
      rw [Finset.sum_filter]

end PrimeHalfGap
end

/- WeakEulerProduct.  -/
section
open Finset
namespace PrimeHalfGap.WeakEuler

theorem realZetaBound (t : ℝ) (ht : 0 < t) :
    (∑' n : ℕ, (n : ℝ)^(-(1+t))) ≤ 1 + 1/t := by
  have hexp : -(1+t) < -1 := by linarith
  have hs := Real.summable_nat_rpow.mpr hexp
  have hanti : AntitoneOn (fun x : ℝ => x^(-(1+t))) (Set.Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have hi := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x^(-(1+t))) 1
    (by simpa using hanti)
    (by simpa using (integrableOn_Ioi_rpow_of_lt hexp (c := 1) zero_lt_one))
    (by intro x hx; change (1 : ℝ) < x at hx; exact Real.rpow_nonneg (zero_lt_one.trans hx).le _)
  simp only [Nat.cast_one] at hi
  rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow] at hi
  have he : -(1+t)+1 = -t := by ring
  rw [he, neg_div_neg_eq] at hi
  have hfirst : (∑ n ∈ Finset.range 2, (n : ℝ)^(-(1+t))) = 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Real.zero_rpow (by linarith : -(1+t) ≠ 0), Real.one_rpow, zero_add]
  rw [← hs.sum_add_tsum_nat_add 2, hfirst]
  exact add_le_add_right hi 1

theorem finiteProductLeRealZeta (t : ℝ) (ht : 0 < t) (z : ℕ) :
    (∏ p ∈ (Icc 2 z).filter Nat.Prime, (1 - (p : ℝ)^(-(1+t)))⁻¹) ≤
    ∑' n : ℕ, (n : ℝ)^(-(1+t)) := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ)^(-(1+t))
    map_one' := by simp
    map_mul' := fun a b => by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)] }
  have hs : Summable f := Real.summable_nat_rpow.mpr (by linarith : -(1+t) < -1)
  change (∏ p ∈ (Icc 2 z).filter Nat.Prime, (1 - f p)⁻¹) ≤ ∑' n : ℕ, f n
  rw [EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hs]
  exact hs.tsum_subtype_le f _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem finiteProductBound (t : ℝ) (ht : 0 < t) (z : ℕ) :
    (∏ p ∈ (Icc 2 z).filter Nat.Prime, (1 - (p : ℝ)^(-(1+t)))⁻¹) ≤ 1 + 1/t :=
  (finiteProductLeRealZeta t ht z).trans (realZetaBound t ht)

end PrimeHalfGap.WeakEuler

open Finset
namespace PrimeHalfGap.Wheel

private theorem reciprocal_factor {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (hv : 0 ≤ v) (hv' : v < 1) (huv : u ≤ 3*v) :
    (1-u)⁻¹ ≤ ((1-v)⁻¹)^6 := by
  have huu : (1-u)⁻¹ ≤ 1+2*u := by
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1-u)]
    nlinarith only [mul_nonneg hu (show 0 ≤ 1-2*u by linarith)]
  have hvv : 1+v ≤ (1-v)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : 0 < 1-v)]
    nlinarith only [sq_nonneg v]
  calc
    _ ≤ 1+2*u := huu
    _ ≤ 1 + 6*v := by linarith
    _ ≤ (1+v)^6 := by
      nlinarith only [sq_nonneg v, pow_nonneg hv 3, pow_nonneg hv 4,
        pow_nonneg hv 5, pow_nonneg hv 6]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hvv 6

theorem prime_factor_compare {p z : ℝ} (hp : 2 ≤ p) (hpz : p ≤ z) :
    (1 - 1/p)⁻¹ ≤ ((1 - p^(-(1 + 1/Real.log z)))⁻¹)^6 := by
  let t := 1/Real.log z
  have h₀ : 0 < p := by linarith
  have hz : 0 < Real.log z := Real.log_pos (by linarith)
  have ht : 0 < t := one_div_pos.mpr hz
  have hp₁ : 1 < p := by linarith
  have hpr : p^t < (3:ℝ) := by
    rw [Real.rpow_def_of_pos h₀]
    apply lt_of_le_of_lt _ Real.exp_one_lt_three
    apply Real.exp_le_exp.mpr
    dsimp only [t]
    rw [mul_one_div, div_le_one hz]
    exact Real.log_le_log h₀ hpz
  have he : p ^ (-(1+t)) = (1/p)/p^t := by
    rw [show -(1+t) = -(1:ℝ)-t by ring, Real.rpow_sub h₀, Real.rpow_neg_one, one_div]
  apply reciprocal_factor (by positivity) ((div_le_div_iff₀ h₀ (by norm_num)).2 (by linarith))
    (Real.rpow_nonneg h₀.le _)
  · exact Real.rpow_lt_one_of_one_lt_of_neg hp₁ (by dsimp only [t] at ht; linarith)
  · change 1/p ≤ 3*p^(-(1+t))
    rw [he, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos h₀ _)]
    calc
      (1/p)*p^t ≤ (1/p)*3 := mul_le_mul_of_nonneg_left hpr.le (by positivity)
      _ = _ := mul_comm _ _

theorem normalizer_le_shifted (z : ℕ) :
    normalizer z ≤ (∏ p ∈ primes z, (1 - (p:ℝ)^(-(1+1/Real.log z)))⁻¹)^6 := by
  unfold normalizer
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hmem : p ∈ (Icc 2 z).filter Nat.Prime := hp
    have h := (mem_Icc.mp (mem_filter.mp hmem).1).1
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast h
    have hh : (1:ℝ)/p < 1 := (div_lt_one (by linarith : (0:ℝ)<p)).2 (by linarith)
    exact inv_nonneg.mpr (sub_nonneg.mpr hh.le)
  · intro p hp
    have hmem : p ∈ (Icc 2 z).filter Nat.Prime := hp
    have h := mem_Icc.mp (mem_filter.mp hmem).1
    exact prime_factor_compare (by exact_mod_cast h.1) (by exact_mod_cast h.2)

theorem normalizer_polylog_bound (z : ℕ) (hz : 2 ≤ z) :
    normalizer z ≤ (1+Real.log (z:ℝ))^6 := by
  have hlog : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have ht := one_div_pos.mpr hlog
  have hb := WeakEuler.finiteProductBound (1/Real.log z) ht z
  have hnon : 0 ≤ ∏ p ∈ primes z, (1 - (p:ℝ)^(-(1+1/Real.log z)))⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    have hmem : p ∈ (Icc 2 z).filter Nat.Prime := hp
    have htwo := (mem_Icc.mp (mem_filter.mp hmem).1).1
    have hp1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hv := Real.rpow_lt_one_of_one_lt_of_neg hp1
      (by linarith : -(1+1/Real.log (z:ℝ)) < 0)
    exact inv_nonneg.mpr (sub_nonneg.mpr hv.le)
  apply (normalizer_le_shifted z).trans
  apply pow_le_pow_left₀ hnon _ 6
  simpa only [primes, one_div, inv_inv] using hb

end PrimeHalfGap.Wheel
end

/- DivisorCoefficient.  -/
section
open Finset
namespace PrimeHalfGap.Wheel

private theorem totient_of_prime_set {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p-1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hpP := hT p (mem_insert_self ..)
    have hP q hq := hT q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hpP (hP q hq)).mpr (fun h => hp (h ▸ hq))
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hc, Nat.totient_prime hpP, ih hP]

private theorem divisor_factor_le {p : ℝ} (hp : 2 ≤ p) :
    1 + p / (p-1)^2 ≤ ((1 - 1/p)⁻¹)^2 := by
  have hpos : 0 < p-1 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have he : (1-1/p)⁻¹ = p/(p-1) := by
    rw [show 1-1/p = (p-1)/p by field_simp, inv_div]
  rw [he, div_pow]
  calc
    1 + p / (p-1)^2 = ((p-1)^2 + p)/(p-1)^2 := by field_simp [hpos.ne']
    _ ≤ p^2/(p-1)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith

theorem divisor_coefficient_normalizer (z : ℕ) :
    (∑ T ∈ (primes z).powerset,
      ((∏ p ∈ T, p : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ).totient : ℝ)^2) ≤
      (normalizer z)^2 := by
  classical
  calc
    _ = ∑ T ∈ (primes z).powerset, ∏ p ∈ T, (p : ℝ)/((p:ℝ)-1)^2 := by
      apply sum_congr rfl
      intro T hT
      have hP (p : ℕ) (hp : p ∈ T) : p.Prime :=
        (mem_filter.mp (mem_powerset.mp hT hp)).2
      rw [totient_of_prime_set hP, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow,
        ← Finset.prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (hP p hp).one_le, Nat.cast_one]
    _ = ∏ p ∈ primes z, (1 + (p : ℝ)/((p:ℝ)-1)^2) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ primes z, ((1 - 1/(p:ℝ))⁻¹)^2 := by
      refine Finset.prod_le_prod₀ (fun p hp => by positivity) (fun p hp => ?_)
      exact divisor_factor_le (by exact_mod_cast (mem_filter.mp hp).2.two_le)
    _ = (normalizer z)^2 := Finset.prod_pow ..

theorem divisor_coefficient_polylog (z : ℕ) (hz : 2 ≤ z) :
    (∑ T ∈ (primes z).powerset,
      ((∏ p ∈ T, p : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ).totient : ℝ)^2) ≤
      (1 + Real.log (z:ℝ))^12 := by
  have hn : 0 ≤ normalizer z := by
    refine Finset.prod_nonneg fun p hp => inv_nonneg.mpr ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hp' : (0 : ℝ) < p := by linarith
    exact sub_nonneg.mpr ((div_le_one hp').mpr (by linarith))
  calc
    _ ≤ (normalizer z)^2 := divisor_coefficient_normalizer z
    _ ≤ ((1 + Real.log (z:ℝ))^6)^2 := pow_le_pow_left₀ hn (normalizer_polylog_bound z hz) 2
    _ = _ := by ring

theorem inverse_totient_sum_polylog (z : ℕ) (hz : 2 ≤ z) :
    (∑ T ∈ (primes z).powerset, 1 / ((∏ p ∈ T, p : ℕ).totient : ℝ)) ≤
      (1 + Real.log (z:ℝ))^12 := by
  refine le_trans (Finset.sum_le_sum (g := fun T : Finset ℕ =>
    ((∏ p ∈ T, p : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ).totient : ℝ)^2) ?_)
    (divisor_coefficient_polylog z hz)
  intro T _
  let t := ∏ p ∈ T, p
  change 1 / (t.totient : ℝ) ≤ (t : ℝ) / (t.totient : ℝ)^2
  have hle : (t.totient : ℝ) ≤ t := by exact_mod_cast Nat.totient_le t
  by_cases h : (t.totient : ℝ) = 0
  · simp [h]
  · calc
      1 / (t.totient : ℝ) = (t.totient : ℝ) / (t.totient : ℝ)^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hle (sq_nonneg _)

end PrimeHalfGap.Wheel
end

/- PairDivisorAssembly.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap

theorem finite_energy_triangle {ι α : Type*} (S : Finset ι) (C : Finset α)
    (f : ι → α → ℝ) (e : ι → ℝ) (he : ∀ i ∈ S, 0 ≤ e i)
    (hf : ∀ i ∈ S, (∑ m ∈ C, f i m ^ 2) ≤ e i ^ 2) :
    (∑ m ∈ C, (∑ i ∈ S, f i m)^2) ≤ (∑ i ∈ S,e i)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hnew := hf i (mem_insert_self ..)
    have hold := ih (fun j hj => he j (mem_insert_of_mem hj)) (fun j hj => hf j (mem_insert_of_mem hj))
    let g := fun m => ∑ j ∈ S, f j m
    let E := ∑ j ∈ S, e j
    have E0 : 0 ≤ E := sum_nonneg (fun j hj => he j (mem_insert_of_mem hj))
    have h0 := he i (mem_insert_self ..)
    have hcross : (∑ m ∈ C, f i m * g m) ≤ e i * E :=
      (Real.sum_mul_le_sqrt_mul_sqrt C (f i) g).trans (mul_le_mul
        ((Real.sqrt_le_sqrt hnew).trans_eq (Real.sqrt_sq h0))
        ((Real.sqrt_le_sqrt hold).trans_eq (Real.sqrt_sq E0)) (Real.sqrt_nonneg _) h0)
    simp only [sum_insert hi]
    change (∑ m ∈ C, (f i m+g m)^2) ≤ (e i+E)^2
    have hsum : (∑ m ∈ C, (f i m+g m)^2) =
      (∑ m ∈ C, f i m^2) + 2 * (∑ m ∈ C, f i m * g m) + (∑ m ∈ C,g m^2) := by
      simp only [add_sq, sum_add_distrib, mul_assoc, mul_sum]
    rw [hsum]
    change (∑ m ∈ C, g m ^2) ≤ E^2 at hold
    nlinarith only [hnew, hold, hcross]

noncomputable def divisorPairContribution (z H t m : ℕ) : ℝ :=
  ∑ d ∈ (Ioc H (2*H)).filter (fun d => t ∣ d), shiftedPairKernel z m d

noncomputable def pairSubsets (z k : ℕ) := (Wheel.primes z).powerset.filter (fun T => T.card < k)

theorem truncated_pairs_flat (B X M m : ℕ) :
    let z := MovingScale.cutoff B X
    let k := MovingScale.depth X
    truncatedShiftedPrimePairs B X M m = Wheel.normalizer z * ∑ T ∈ pairSubsets z k,
      (-1:ℝ)^T.card * divisorPairContribution z (width X) (∏ p ∈ T,p) m := by
  classical
  intro z k
  rw [truncated_pairs_expansion]
  congr 1
  unfold divisorPairContribution pairSubsets
  simp only [powersetCard_eq_filter,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp [z,k]

theorem truncated_pairs_mean_square {B X M : ℕ} (e : ℕ → ℝ) :
    let z := MovingScale.cutoff B X
    let S := pairSubsets z (MovingScale.depth X)
    (∀ T ∈ S, 0 ≤ e (∏ p ∈ T,p)) →
    (∀ T ∈ S, meanSquare M (width X) (divisorPairContribution z (width X) (∏ p ∈ T,p)) ≤ (e (∏ p ∈ T,p))^2) →
    meanSquare M (width X) (truncatedShiftedPrimePairs B X M) ≤
      (Wheel.normalizer z * ∑ T ∈ S, e (∏ p ∈ T,p))^2 := by
  intro z S he hf
  classical
  let f := fun (T : Finset ℕ) m => (-1:ℝ)^T.card * divisorPairContribution z (width X) (∏ p ∈ T,p) m
  have hsign (T : Finset ℕ) : ((-1:ℝ)^T.card)^2=1 := by rw [pow_right_comm]; norm_num
  have h := finite_energy_triangle S (centers M (width X)) f (fun T => e (∏ p ∈ T,p)) he (fun T hT => by
    simp only [f,mul_pow,hsign,one_mul]; exact hf T hT)
  unfold meanSquare
  simp_rw [truncated_pairs_flat,mul_pow]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end PrimeHalfGap
end

/- PrimePairBounds.  -/
section
open Finset

namespace PrimeHalfGap.PairProgressions

theorem wheel_zero_of_smooth_nonunit {z t r n : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ z)
    (hr : ¬ r.Coprime t) (hn : n ≡ r [MOD t]) : Wheel.weight z n = 0 := by
  obtain ⟨p,hp,hpr,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hr
  have hpz : p ∈ Wheel.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hs p hp hpt⟩,hp⟩
  have hbad : ¬∀ d ∈ Wheel.primes z, ¬d ∣ n :=
    fun h => h p hpz ((hn.dvd_iff hpt).mpr hpr)
  simp [Wheel.weight,hbad]

theorem pair_weights_zero_of_smooth_nonunit {z t r n : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ z) (htn : t < n)
    (hr : ¬ r.Coprime t) (hn : n ≡ r [MOD t]) :
    PrimeHalfGap.weight n = 0 ∧ Wheel.weight z n = 0 := by
  refine ⟨?_,wheel_zero_of_smooth_nonunit hs hr hn⟩
  have ht : 0 < t := by
    by_contra! ht
    have h0 : t = 0 := by omega
    obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (z+1)
    exact (by omega : ¬p ≤ z) (hs p hp (by simp [h0]))
  have hnp : ¬n.Prime := by
    intro hp
    obtain ⟨p,hp',hpr,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hr
    have hpn := (hn.dvd_iff hpt).mpr hpr
    have he : p = n := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hpn
    exact (not_le_of_gt htn) (he ▸ Nat.le_of_dvd ht hpt)
  simp [PrimeHalfGap.weight,hnp]

theorem pair_weight_ranges {z n U : ℕ} {L : ℝ} (hn : n ≤ U)
    (hw : Wheel.normalizer z ≤ L) (hl : Real.log U ≤ L) :
    PrimeHalfGap.weight n ∈ Set.Icc 0 L ∧ Wheel.weight z n ∈ Set.Icc 0 L := by
  have h0 := Wheel.Rough.normalizer_nonneg z
  have hL := h0.trans hw
  constructor
  · unfold PrimeHalfGap.weight
    split_ifs with hp
    · exact ⟨Real.log_natCast_nonneg _, (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hn)).trans hl⟩
    · exact ⟨le_rfl,hL⟩
  · unfold Wheel.weight
    split_ifs
    · exact ⟨h0,hw⟩
    · exact ⟨le_rfl,hL⟩

theorem pair_weight_norms {z n U : ℕ} {L : ℝ} (hn : n ≤ U)
    (hw : Wheel.normalizer z ≤ L) (hl : Real.log U ≤ L) :
    ‖(PrimeHalfGap.weight n : ℂ)‖ ≤ L ∧ ‖(Wheel.weight z n : ℂ)‖ ≤ L ∧
      ‖((PrimeHalfGap.weight n - Wheel.weight z n : ℝ) : ℂ)‖ ≤ L := by
  obtain ⟨⟨hP,hP'⟩,⟨hW,hW'⟩⟩ := pair_weight_ranges hn hw hl
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact ⟨(abs_of_nonneg hP).le.trans hP', (abs_of_nonneg hW).le.trans hW',
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

end PrimeHalfGap.PairProgressions
end

/- PairPrimeEnergy.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

theorem divisor_prime_mean_square {M H t V z U : ℕ} (ht : 0 < t) (hV : 0 < V)
    (hsize : t*V ≤ H) (hM : 2*H ≤ M) {δ L : ℝ} (hδ : 0 ≤ δ)
    (hnorm : Wheel.normalizer z ≤ L) (hlog : Real.log U ≤ L) :
    let N := cyclicLength H t V
    let lo := M/t
    let B := (2*H)/t
    let J := (M+H)/t-lo
    let seen := lo+2*J+B+N+2
    (∀ r < t, ∀ i ≤ seen, r+i*t ≤ U) →
    (∀ r < t, ∀ a b : ℕ, lo-B ≤ a → b ≤ seen → b-a ≤ N → ∀ α : ℝ,
      ‖∑ i ∈ Ico a b, ((weight (r+i*t)-Wheel.weight z (r+i*t):ℝ):ℂ)*
        Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤ δ) →
    meanSquare M H (divisorPairContribution z H t) ≤
      (H:ℝ)^3*(16*V*δ*L/H + 32*L^2/((t:ℝ)*V))^2 := by
  intro N lo B J seen hrange hf
  have hL := (Wheel.Rough.normalizer_nonneg z).trans hnorm
  have h := normalized_difference_energy (centers M H) ht hV hsize hM (filter_subset ..)
    (fun n => (weight n : ℂ)) (fun n => (Wheel.weight z n : ℂ)) hδ hL
    (fun r hr i hi => by
      have h := pair_weight_norms (hrange r hr i hi) hnorm hlog
      exact ⟨h.1,h.2.1⟩)
    (fun r hr a b ha hb hlen α => by
      simpa only [Complex.ofReal_sub] using hf r hr a b ha hb hlen α)
  apply le_trans (le_of_eq ?_) h
  unfold meanSquare
  apply sum_congr rfl
  intro m _
  rw [show (∑ d ∈ (Ioc H (2*H)).filter (t ∣ ·), ((weight (m-d):ℂ)*(weight (m+d):ℂ)-
      (Wheel.weight z (m-d):ℂ)*(Wheel.weight z (m+d):ℂ))) =
      (divisorPairContribution z H t m:ℂ) by
        unfold divisorPairContribution shiftedPairKernel
        simp only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_mul]]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

end PrimeHalfGap.PairProgressions
end

/- ActualPrimeDivisor.  -/
section
open Finset PrimeHalfGap.PhaseTransfer PrimeHalfGap.TruePrimeWindow
namespace PrimeHalfGap.PairProgressions

theorem actual_prime_divisor_mean_square : ∃ C : ℝ, 0 < C ∧
    ∀ (X M H z k t V : ℕ) (L : ℝ), 2 ≤ X → 32*H ≤ X → X ≤ M → M ≤ 2*X →
      0 < t → 0 < V → t*V ≤ H → (H:ℝ) ≤ (X:ℝ)^(11/20:ℝ) →
      2*(t*dirichletDenominator X) ≤ X → 0 < z → t.primeFactors ⊆ Wheel.primes z →
      Wheel.normalizer z ≤ L → Real.log (4*(X:ℝ)) ≤ L →
      meanSquare M H (divisorPairContribution z H t) ≤ (H:ℝ)^3*
        (16*V*comparisonError C (2*Real.pi) X z k t (cyclicLength H t V)*L/H +
          32*L^2/((t:ℝ)*V))^2 := by
  obtain ⟨C,hC,frequency⟩ := actual_dft_window
  refine ⟨C,hC,?_⟩
  intro X M H z k t V L hX hs hxM hMX ht hV hSize hWidth hMod hz hCover hNorm hlog
  let N := cyclicLength H t V
  let : NeZero t := ⟨ht.ne'⟩
  have hH := (Nat.mul_pos ht hV).trans_le hSize
  have htH : t ≤ H := (Nat.le_mul_of_pos_right t hV).trans hSize
  obtain ⟨_,_,_,hLen,_⟩ := divisor_block_parameters ht hV hSize M
  have hLen' : t*N ≤ 10*H := by change t * cyclicLength H t V ≤ 10 * H; omega
  have hδ : 0 ≤ comparisonError C (2*Real.pi) X z k t N := by
    unfold comparisonError
    positivity [Wheel.Rough.normalizer_nonneg z]
  apply divisor_prime_mean_square (U := 4*X) ht hV hSize (by omega) hδ hNorm (by simpa using hlog)
  · intro r hr i hi
    have h := dft_seen_upper ht htH hs hMX hLen' hr hi
    omega
  · intro r hr a b ha hb hlen α
    simpa only [Complex.ofReal_sub] using
      frequency X M H N z k t hX hH hs hxM hMX htH hLen' hWidth hMod hz hCover
        r hr a b ha hb hlen α

end PrimeHalfGap.PairProgressions
end

/- PairWidthDenominator.  -/
section
namespace PrimeHalfGap.PhaseTransfer

theorem width_div_denominator_le_sharp {X : ℕ} (hX : 1 ≤ X) :
    (width X : ℝ) / dirichletDenominator X ≤ 2*(X:ℝ)^(29/60:ℝ) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hp : 0 < (X:ℝ) := zero_lt_one.trans_le hx
  obtain ⟨hQ,_,hfloor⟩ := denominator_bounds hx
  have hQpos : 0 < (dirichletDenominator X : ℝ) := Nat.cast_pos.mpr hQ
  apply (div_le_iff₀ hQpos).mpr
  calc
    (width X : ℝ) ≤ (X:ℝ)^(11/20:ℝ) := Nat.floor_le (Real.rpow_nonneg hp.le _)
    _ = (X:ℝ)^(29/60:ℝ) * (X:ℝ)^(1/15:ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    _ ≤ (X:ℝ)^(29/60:ℝ) * (2 * dirichletDenominator X) :=
      mul_le_mul_of_nonneg_left hfloor (Real.rpow_nonneg hp.le _)
    _ = _ := by ring

theorem width_div_denominator_le {X : ℕ} (hX : 1 ≤ X) :
    (width X : ℝ) / dirichletDenominator X ≤ 2*(X:ℝ)^(8/15:ℝ) := by
  apply (width_div_denominator_le_sharp hX).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)) (by norm_num)

theorem denominator_le_saving {X : ℕ} (hX : 1 ≤ X) :
    (dirichletDenominator X : ℝ) ≤ (X:ℝ)^(8/15:ℝ) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  exact (denominator_bounds hx).2.1.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))

theorem q_le_saving {X q : ℕ} (hX : 1 ≤ X) (hq : q ≤ dirichletDenominator X) :
    (q:ℝ) ≤ (X:ℝ)^(8/15:ℝ) :=
  (Nat.cast_le.mpr hq).trans (denominator_le_saving hX)

end PrimeHalfGap.PhaseTransfer
end

/- PairFrequencyScale.  -/
section
open PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap.TruePrimeWindow

private theorem local_terms {A T Z H h t φ : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hH : 0 ≤ H) (hφ : 0 < φ) (hφt : φ ≤ t)
    (hwin : t*h ≤ 7*H) :
    A*(2*h*T)+h*(t/(φ*Z)) ≤ H*(14*(A*T+1/Z))/φ := by
  have hl : h*φ ≤ 7*H :=
    (mul_le_mul_of_nonneg_left hφt hh).trans (by simpa [mul_comm] using hwin)
  apply (le_div_iff₀ hφ).mpr
  have e : (A*(2*h*T)+h*(t/(φ*Z)))*φ =
      (2*(A*T))*(h*φ) + (t*h)*(1/Z) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hφ.ne']
  rw [e]
  calc
    _ ≤ (2*(A*T))*(7*H) + (7*H)*(1/Z) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) (mul_le_mul_of_nonneg_right hwin (by positivity))
    _ ≤ _ := by nlinarith only [mul_nonneg hH (by positivity : 0 ≤ 1/Z)]

private theorem global_terms {A D S V L c E F : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hc : 0 ≤ c) (hE : 0 ≤ E) (hF : 0 ≤ F) (hV : 0 ≤ V) (hL : 1 ≤ L)
    (hS : S ≤ F*V) :
    c*V*L + A*(D*E*S) ≤ (c+E*F)*(1+A)*(1+D)*V*L := by
  let W := (1+A)*(1+D)
  have hW : 1 ≤ W := by dsimp [W]; nlinarith only [hA,hD,mul_nonneg hA hD]
  have hAD : A*D ≤ W := by dsimp [W]; nlinarith only [hA,hD]
  have hWL : 0 ≤ W := by linarith
  have hVL : V ≤ V*L := by simpa using mul_le_mul_of_nonneg_left hL hV
  have hL0 : 0 ≤ L := by linarith
  have h₁ : c*V*L ≤ c*(W*(V*L)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hW (mul_nonneg hV hL0)) hc
  have h₂ : A*(D*E*S) ≤ (E*F)*(W*(V*L)) := calc
    _ = ((A*D)*E)*S := by ring
    _ ≤ ((A*D)*E)*(F*V) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (E*F)*((A*D)*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hAD hVL hV hWL) (by positivity)
  calc
    _ ≤ c*(W*(V*L)) + (E*F)*(W*(V*L)) := add_le_add h₁ h₂
    _ = _ := by dsimp [W]; ring

theorem pair_comparison_error_bound {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X z k t h : ℕ),
      1 ≤ X → 0 < t → t*h ≤ 7*width X →
      comparisonError C γ X z k t h ≤
        (width X:ℝ)*(K*(Wheel.normalizer z*(((z:ℝ)+1)^6/(2:ℝ)^k)+1/(z:ℝ)))/(t.totient:ℝ) +
        K*(1+Wheel.normalizer z)*(1+(z:ℝ)^k)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2 := by
  let c := (C+4*γ)*(1+2*γ)+2*γ
  let F := 2+14*γ
  let K := 14+c+Real.exp 3*F
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hK : (14:ℝ) ≤ K := by dsimp [K]; linarith [mul_nonneg (Real.exp_pos 3).le hF]
  have hgK : c+Real.exp 3*F ≤ K := by dsimp [K]; linarith
  refine ⟨K,by linarith,?_⟩
  intro X z k t h hX ht hwin
  let V := (X:ℝ)^(8/15:ℝ)
  let Q := (dirichletDenominator X:ℝ)
  let L := (1+Real.log (2*(X:ℝ)))^2
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hv : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hqv : Q ≤ V := (denominator_bounds hx).2.1.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hQ : 0 < Q := Nat.cast_pos.mpr (denominator_bounds hx).1
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hh : (h:ℝ) ≤ 7*(width X:ℝ) := calc
    _ ≤ (t:ℝ)*h := by simpa using mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg h : (0:ℝ)≤h)
    _ ≤ _ := by exact_mod_cast hwin
  have hhQ : (h:ℝ)/Q ≤ 14*V := calc
    _ ≤ 7*(width X:ℝ)/Q := div_le_div_of_nonneg_right hh hQ.le
    _ = 7*((width X:ℝ)/Q) := by ring
    _ ≤ 7*(2*V) := mul_le_mul_of_nonneg_left (width_div_denominator_le hX) (by norm_num)
    _ = _ := by ring
  have hS : 1+Q+γ*h/Q ≤ F*V := by
    rw [mul_div_assoc]
    dsimp [F]
    nlinarith only [hv,hqv,mul_le_mul_of_nonneg_left hhQ hγ]
  have hlog : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [sq_nonneg (Real.log (2*(X:ℝ)))]
  have hA := Wheel.Rough.normalizer_nonneg z
  have hφ : 0 < (t.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht
  have hφt : (t.totient : ℝ) ≤ t := by exact_mod_cast Nat.totient_le t
  let T := ((z:ℝ)+1)^6/(2:ℝ)^k
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have h₁ := local_terms hA hT (Nat.cast_nonneg z) (Nat.cast_nonneg h) (Nat.cast_nonneg (width X))
    hφ hφt (show (t:ℝ)*h ≤ 7*(width X:ℝ) by exact_mod_cast hwin)
  have h₂ := global_terms hA (show (0:ℝ) ≤ (z:ℝ)^k by positivity) hc (Real.exp_pos 3).le hF
    (zero_le_one.trans hv) hL hS
  calc
    _ = (Wheel.normalizer z*(2*(h:ℝ)*T)+(h:ℝ)*((t:ℝ)/((t.totient:ℝ)*z))) +
        (c*V*L+Wheel.normalizer z*((z:ℝ)^k*Real.exp 3*(1+Q+γ*h/Q))) := by
      unfold comparisonError
      dsimp only [T,c,Q,V,L]
      ring
    _ ≤ _ := (add_le_add h₁ h₂).trans (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK
        (by positivity)) (by positivity)) hφ.le)
      (by gcongr))

end PrimeHalfGap.TruePrimeWindow
end

/- SieveTailScale.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.MovingScale

theorem polylog_tail_tendsto_zero (B b : ℕ) :
    Tendsto (fun X : ℕ => (((cutoff B X : ℝ)+1)^6/(2:ℝ)^depth X) *
      (Real.log (X:ℝ))^b) atTop (𝓝 0) := by
  let C := B+b+1
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ (truncated_error_tendsto_zero hC)
  · filter_upwards [hl.eventually_ge_atTop 2] with X hX
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  filter_upwards [hl.eventually_ge_atTop 2] with X hX
  let y := Real.log (X:ℝ)
  have hy : 2 ≤ y := hX
  have hy1 : 1 ≤ y := by linarith
  have hB : cutoff B X ≤ cutoff C X :=
    Nat.floor_mono (pow_le_pow_right₀ hy1 (show B ≤ C by dsimp [C]; omega))
  have hb : y^b ≤ (cutoff C X : ℝ) := by
    have h₁ : y^b*2 ≤ y^C := calc
      _ ≤ y^b*y := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = y^(b+1) := (pow_succ y b).symm
      _ ≤ _ := pow_le_pow_right₀ hy1 (by dsimp [C]; omega)
    have h₂ := Nat.lt_floor_add_one (y^C)
    change y^C < (cutoff C X : ℝ)+1 at h₂
    linarith [one_le_pow₀ hy1 (n := b)]
  have h₃ : (1:ℝ) ≤ cutoff C X := (one_le_pow₀ hy1).trans hb
  have h₄ : (cutoff C X : ℝ) ≤ (cutoff C X : ℝ)^3 := by
    simpa using (pow_le_pow_right₀ h₃ (by decide : 1 ≤ 3))
  have hsmall : (cutoff B X:ℝ)+1 ≤ (cutoff C X:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hB 1
  have hsix := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (cutoff B X:ℝ)+1) hsmall 6
  calc
    _ = y^b * ((cutoff B X:ℝ)+1)^6 / (2:ℝ)^depth X := by dsimp [y]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (hb.trans h₄) hsix
        (by positivity) (by positivity)) (by positivity)

theorem log_pow_over_cutoff {b B : ℕ} (h : b < B) :
    Tendsto (fun X : ℕ => (Real.log (X:ℝ))^b / (cutoff B X:ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (hl.const_div_atTop 2)
  · filter_upwards [hl.eventually_ge_atTop 2] with X hX
    exact div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  filter_upwards [hl.eventually_ge_atTop 2] with X hX
  let y := Real.log (X:ℝ)
  have hy : 2 ≤ y := hX
  have hy1 : 1 ≤ y := by linarith
  have hyB : 2 ≤ y^B := hy.trans (le_self_pow₀ hy1 (by omega : B ≠ 0))
  have hround := Nat.lt_floor_add_one (y^B)
  change y^B < (cutoff B X:ℝ) + 1 at hround
  have hc : 0 < (cutoff B X:ℝ) := by linarith
  change y^b / (cutoff B X:ℝ) ≤ 2 / y
  apply (div_le_div_iff₀ hc (by linarith : 0 < y)).mpr
  have hpow := pow_le_pow_right₀ hy1 (show b+1 ≤ B by omega)
  rw [pow_succ] at hpow
  linarith

end PrimeHalfGap.MovingScale
end
