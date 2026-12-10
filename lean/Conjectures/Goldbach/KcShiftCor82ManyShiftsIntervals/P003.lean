import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

/- Original component Conjectures.Goldbach.KcDeviationMultiplierCounting.
Source SHA256 d7d45eabbdc365ab5a2fb7eace292945994a43ecad187d03c4ad5cb02964adfe; Git blob 52d5bfd0354a0b82400ccf37cd4d9f981ff5518e.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
Unconditional counting bound for integers with a representation n = p + a q or n = a q - p,
p a prime up to h and q a prime.

Every counted n is determined by a sign and a pair (p, q), where p is a prime up to h and q is a
prime in an interval of length at most 4 H / a, which is at least 4 sqrt X.  Both prime counts are
bounded by a weak Brun-Titchmarsh inequality: the number of primes in any interval of length at
most T is at most 100032 T / log T for T at least 2.  That inequality is obtained from the
optimized Selberg sieve of the verified module CentralSieveUpper applied to an interval with the
linear density 1 / d: the remainders are at most one, the truncated normalizer keeps half of the
Euler product over the primes up to y when the truncation level is the fourth power of y, and the
Euler product is at least log (y + 1).
-/

open Finset OAI.Problem337

namespace KcMult

noncomputable def invNu : ArithmeticFunction ℝ := ⟨fun n => ((n : ℕ) : ℝ)⁻¹, by simp⟩

theorem invNu_apply (n : ℕ) : invNu n = ((n : ℕ) : ℝ)⁻¹ := rfl

theorem invNu_mult : invNu.IsMultiplicative := by
  refine ⟨by simp [invNu_apply], ?_⟩
  intro m n _
  simp only [invNu_apply]
  push_cast
  rw [mul_inv]

noncomputable def sv (y0 L y : ℕ) : BoundingSieve :=
  PrimePairSieve.imageSieve (Finset.Ioc y0 (y0 + L)) (fun x => x) (primorial y)
    (squarefree_primorial y) invNu invNu_mult
    (fun p hp _ => by
      rw [invNu_apply]
      exact inv_pos.mpr (by exact_mod_cast hp.pos))
    (fun p hp _ => by
      rw [invNu_apply]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

theorem card_mult (y0 L d : ℕ) :
    ((Finset.Ioc y0 (y0 + L)).filter (fun x => d ∣ x)).card = (y0 + L) / d - y0 / d := by
  have h1 := Nat.Ioc_filter_dvd_card_eq_div (y0 + L) d
  have h2 := Nat.Ioc_filter_dvd_card_eq_div y0 d
  have hu : (Finset.Ioc 0 (y0 + L)).filter (fun x => d ∣ x) =
      (Finset.Ioc 0 y0).filter (fun x => d ∣ x) ∪
        (Finset.Ioc y0 (y0 + L)).filter (fun x => d ∣ x) := by
    rw [← Finset.filter_union,
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _)]
  have hd : Disjoint ((Finset.Ioc 0 y0).filter (fun x => d ∣ x))
      ((Finset.Ioc y0 (y0 + L)).filter (fun x => d ∣ x)) := by
    apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have a1 := (Finset.mem_Ioc.mp hx1).2
    have a2 := (Finset.mem_Ioc.mp hx2).1
    omega
  rw [hu, Finset.card_union_of_disjoint hd, h2] at h1
  omega

theorem real_bound (y0 L d : ℕ) (hd : 0 < d) :
    |(((y0 + L) / d - y0 / d : ℕ) : ℝ) - ((d : ℕ) : ℝ)⁻¹ * (L : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : y0 / d ≤ (y0 + L) / d := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [Nat.cast_sub hle]
  have e1 : ((y0 + L : ℕ) : ℝ) =
      (d : ℝ) * (((y0 + L) / d : ℕ) : ℝ) + (((y0 + L) % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (y0 + L) d).symm
  have e0 : ((y0 : ℕ) : ℝ) = (d : ℝ) * ((y0 / d : ℕ) : ℝ) + ((y0 % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod y0 d).symm
  have r1 : (((y0 + L) % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt _ hd
  have r0 : ((y0 % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt _ hd
  have r1' : (0 : ℝ) ≤ (((y0 + L) % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have r0' : (0 : ℝ) ≤ ((y0 % d : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Nat.cast_add] at e1
  generalize (((y0 + L) / d : ℕ) : ℝ) = q1 at *
  generalize ((y0 / d : ℕ) : ℝ) = q0 at *
  generalize (((y0 + L) % d : ℕ) : ℝ) = s1 at *
  generalize ((y0 % d : ℕ) : ℝ) = s0 at *
  have hdt : (d : ℝ) * (((d : ℕ) : ℝ)⁻¹ * (L : ℝ)) = L := by
    field_simp
  generalize (((d : ℕ) : ℝ)⁻¹ * (L : ℝ)) = t at *
  rw [abs_le]
  constructor
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hdR (show 0 < -1 - (q1 - q0 - t) by linarith)]
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hdR (show 0 < (q1 - q0 - t) - 1 by linarith)]

theorem rem_bound (y0 L y d : ℕ) (hd : 0 < d) : |(sv y0 L y).rem d| ≤ 1 := by
  unfold sv
  rw [PrimePairSieve.imageSieve_rem]
  have hc : ((Finset.Ioc y0 (y0 + L)).filter (fun x => d ∣ (fun x => x) x)).card =
      (y0 + L) / d - y0 / d := card_mult y0 L d
  have hL : (Finset.Ioc y0 (y0 + L)).card = L := by simp
  rw [hc, hL, invNu_apply]
  exact real_bound y0 L d hd

theorem rem_lcm_bound (y0 L y : ℕ) (a : ℕ) (ha : a ∈ (sv y0 L y).prodPrimes.divisors)
    (b : ℕ) (hb : b ∈ (sv y0 L y).prodPrimes.divisors) :
    |(sv y0 L y).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  have hl : 0 < Nat.lcm a b :=
    Nat.lcm_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
  have h1 := rem_bound y0 L y (Nat.lcm a b) hl
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ a.primeFactors.card := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ b.primeFactors.card := one_le_pow₀ (by norm_num)
  nlinarith

noncomputable def gg (p : ℕ) : ℝ := ((p : ℕ) : ℝ)⁻¹ * (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹

theorem aux_one (x : ℝ) (h1 : x < 1) : 1 + x * (1 - x)⁻¹ = (1 - x)⁻¹ := by
  have h : 1 - x ≠ 0 := by linarith
  field_simp
  ring

theorem aux_two (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    x * (1 - x)⁻¹ / (1 + x * (1 - x)⁻¹) = x := by
  rw [aux_one x h1]
  have h : 1 - x ≠ 0 := by linarith
  field_simp

theorem inv_bounds {p : ℕ} (hp : p.Prime) :
    0 < ((p : ℕ) : ℝ)⁻¹ ∧ ((p : ℕ) : ℝ)⁻¹ < 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h1⟩

theorem gg_pos {p : ℕ} (hp : p.Prime) : 0 < gg p := by
  obtain ⟨h0, h1⟩ := inv_bounds hp
  exact mul_pos h0 (inv_pos.mpr (by linarith))

theorem one_add_gg {p : ℕ} (hp : p.Prime) : 1 + gg p = (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ :=
  aux_one _ (inv_bounds hp).2

theorem gg_ratio {p : ℕ} (hp : p.Prime) : gg p / (1 + gg p) = ((p : ℕ) : ℝ)⁻¹ :=
  aux_two _ (inv_bounds hp).1 (inv_bounds hp).2

theorem normalizer_as_sum (y0 L y z : ℕ) :
    SelbergOptimal.normalizer (sv y0 L y) z =
      ∑ t ∈ y.primesLE.powerset,
        if CentralSelberg.index t ≤ z then ∏ p ∈ t, gg p else 0 := by
  classical
  have prime (t : Finset ℕ) (ht : t ∈ y.primesLE.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)
  have hfac (t : Finset ℕ) (ht : t ∈ y.primesLE.powerset) :
      (CentralSelberg.index t).primeFactors = t := Nat.primeFactors_prod (prime t ht)
  have hmap : (primorial y).divisors = y.primesLE.powerset.image CentralSelberg.index := by
    ext d
    constructor
    · intro hd
      have hsq := (squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (primorial_ne_zero y)
      rw [primeFactors_primorial] at hmono
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono,
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · rintro hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), primorial_ne_zero y⟩
  unfold SelbergOptimal.normalizer
  change (∑ d ∈ (primorial y).divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [BoundingSieve.selbergTerms_apply, hfac t ht]
    change ((CentralSelberg.index t : ℕ) : ℝ)⁻¹ * ∏ p ∈ t, (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ = _
    unfold CentralSelberg.index gg
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  · rfl

theorem retained (y0 L y : ℕ) (hy : 2 ≤ y) :
    ∏ p ∈ y.primesLE, (1 + gg p) ≤ 2 * SelbergOptimal.normalizer (sv y0 L y) (y ^ 4) := by
  let T := y.primesLE.powerset
  let W : Finset ℕ → ℝ := fun t => ∏ p ∈ t, gg p
  let D := SelbergOptimal.normalizer (sv y0 L y) (y ^ 4)
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp =>
      (gg_pos (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp))).le
  have total : (∑ t ∈ T, W t) = ∏ p ∈ y.primesLE, (1 + gg p) := (Finset.prod_one_add _).symm
  have heavy_point (t : Finset ℕ) (ht : t ∈ T) :
      (if y ^ 4 < CentralSelberg.index t then W t else 0) * (4 * Real.log y) ≤
        W t * Real.log (CentralSelberg.index t) := by
    have hip : 0 < CentralSelberg.index t := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)).pos
    split
    · rename_i hl
      apply mul_le_mul_of_nonneg_left _ (wp t ht)
      have hlog := Real.log_le_log (show (0 : ℝ) < ((y ^ 4 : ℕ) : ℝ) by positivity)
        (show ((y ^ 4 : ℕ) : ℝ) ≤ CentralSelberg.index t by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := CentralSelberg.powerset_moment y.primesLE gg (fun p => Real.log (p : ℝ))
    (fun p hp => (gg_pos (Nat.prime_of_mem_primesLE hp)).le)
  have hsumlog (t : Finset ℕ) (ht : t ∈ T) :
      Real.log (CentralSelberg.index t) = ∑ p ∈ t, Real.log (p : ℝ) := by
    unfold CentralSelberg.index
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)).ne_zero
  have bound : (∑ p ∈ y.primesLE, gg p / (1 + gg p) * Real.log p) ≤ 2 * Real.log y := by
    calc
      _ = ∑ p ∈ y.primesLE, (Real.log p / p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [gg_ratio (Nat.prime_of_mem_primesLE hp)]
        ring
      _ ≤ _ := CentralSelberg.weighted_harmonic y (by omega)
  have hmass : 0 ≤ ∏ p ∈ y.primesLE, (1 + gg p) := Finset.prod_nonneg (fun p hp => by
    linarith [gg_pos (Nat.prime_of_mem_primesLE hp)])
  have moment : (∑ t ∈ T, W t * Real.log (CentralSelberg.index t)) ≤
      (∏ p ∈ y.primesLE, (1 + gg p)) * (2 * Real.log y) := by
    calc
      _ = ∑ t ∈ y.primesLE.powerset, (∏ p ∈ t, gg p) * (∑ p ∈ t, Real.log p) :=
        Finset.sum_congr rfl (fun t ht => by rw [hsumlog t ht])
      _ = _ := mean
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hmass
  have hdiff : (∑ t ∈ T, if y ^ 4 < CentralSelberg.index t then W t else 0) =
      (∏ p ∈ y.primesLE, (1 + gg p)) - D := by
    rw [← total, show D = _ from normalizer_as_sum y0 L y (y ^ 4), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : CentralSelberg.index t ≤ y ^ 4 <;> simp [h, not_lt.mpr, lt_of_not_ge, W]
  have hh := (Finset.sum_le_sum heavy_point).trans moment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  change ∏ p ∈ y.primesLE, (1 + gg p) ≤ 2 * D
  apply (le_of_mul_le_mul_right (a := Real.log y) ?_ hl)
  linarith only [hh]

theorem normalizer_lower (y0 L y : ℕ) (hy : 2 ≤ y) :
    Real.log ((y : ℝ) + 1) ≤ 2 * SelbergOptimal.normalizer (sv y0 L y) (y ^ 4) := by
  have h1 := CentralSelberg.harmonic_product y
  have h2 := retained y0 L y hy
  have h3 : ∏ p ∈ y.primesLE, (1 + gg p) = ∏ p ∈ y.primesLE, (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ :=
    Finset.prod_congr rfl fun p hp => one_add_gg (Nat.prime_of_mem_primesLE hp)
  rw [h3] at h2
  exact h1.trans h2

theorem sift_bound (y0 L y : ℕ) (hy : 2 ≤ y) :
    (((Finset.Ioc y0 (y0 + L)).filter (fun x => (primorial y).Coprime x)).card : ℝ) ≤
      2 * (L : ℝ) / Real.log ((y : ℝ) + 1) +
        ((y ^ 4 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 4 : ℕ) : ℝ)) ^ 4 := by
  have zpos : 1 ≤ y ^ 4 := Nat.one_le_pow _ _ (by omega)
  have he := SelbergOptimal.siftedSum_le_log_error (sv y0 L y) zpos
    (fun a ha b hb => rem_lcm_bound y0 L y a ha b hb)
  have hsum : (sv y0 L y).siftedSum =
      (((Finset.Ioc y0 (y0 + L)).filter (fun x => (primorial y).Coprime x)).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : (sv y0 L y).totalMass = (L : ℝ) := by
    simp [sv, PrimePairSieve.imageSieve]
  have hD := normalizer_lower y0 L y hy
  have hDpos : 0 < SelbergOptimal.normalizer (sv y0 L y) (y ^ 4) :=
    SelbergOptimal.normalizer_pos _ zpos
  have hlogpos : 0 < Real.log ((y : ℝ) + 1) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  rw [hsum, hmass] at he
  have hdiv : (L : ℝ) / SelbergOptimal.normalizer (sv y0 L y) (y ^ 4) ≤
      2 * (L : ℝ) / Real.log ((y : ℝ) + 1) := by
    rw [div_le_div_iff₀ hDpos hlogpos]
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hD hL0]
  linarith

theorem primes_subset (y0 L y : ℕ) :
    (Finset.Ioc y0 (y0 + L)).filter Nat.Prime ⊆
      (Finset.Ioc y0 (y0 + L)).filter (fun x => (primorial y).Coprime x) ∪ y.primesLE := by
  intro q hq
  obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
  by_cases hqy : q ≤ y
  · exact Finset.mem_union_right _ (Nat.mem_primesLE.mpr ⟨hqy, hqp⟩)
  · apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hqI, ?_⟩
    apply Nat.Coprime.symm
    rw [hqp.coprime_iff_not_dvd]
    intro hdvd
    have hmem : q ∈ (primorial y).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqp, hdvd, primorial_ne_zero y⟩
    rw [primeFactors_primorial] at hmem
    exact hqy (Nat.mem_primesLE.mp hmem).1

theorem primes_bound (y0 L y : ℕ) (hy : 2 ≤ y) :
    (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ) ≤
      2 * (L : ℝ) / Real.log ((y : ℝ) + 1) +
        ((y ^ 4 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 4 : ℕ) : ℝ)) ^ 4 + (y : ℝ) := by
  have h1 := Finset.card_le_card (primes_subset y0 L y)
  have h2 := Finset.card_union_le
    ((Finset.Ioc y0 (y0 + L)).filter (fun x => (primorial y).Coprime x)) y.primesLE
  have h3 : (Nat.primesLE y).card ≤ y := by
    have := Finset.card_le_card (s := y.primesLE) (t := Finset.Icc 1 y) (fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩)
    simpa using this
  have h4 : (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ) ≤
      (((Finset.Ioc y0 (y0 + L)).filter (fun x => (primorial y).Coprime x)).card : ℝ) +
        (y : ℝ) := by
    exact_mod_cast (h1.trans h2).trans (Nat.add_le_add_left h3 _)
  have h5 := sift_bound y0 L y hy
  linarith

theorem bt_small (y0 L : ℕ) (T : ℝ) (hT2 : 2 ≤ T) (hT : T < (2 : ℝ) ^ 16) (hL : (L : ℝ) ≤ T) :
    (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ) ≤
      (100032 : ℝ) * T / Real.log T := by
  have hc : (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ) ≤ L := by
    have h1 := Finset.card_filter_le (Finset.Ioc y0 (y0 + L)) Nat.Prime
    simp only [Nat.card_Ioc, add_tsub_cancel_left] at h1
    exact_mod_cast h1
  have hc0 : (0 : ℝ) ≤ (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ) :=
    Nat.cast_nonneg _
  have hlog0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog16 : Real.log T ≤ 16 := by
    have h1 : Real.log T ≤ Real.log ((2 : ℝ) ^ 16) := Real.log_le_log (by linarith) hT.le
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast at h1
    linarith
  rw [le_div_iff₀ hlog0]
  have h4 := mul_le_mul (hc.trans hL) hlog16 hlog0.le (by linarith : (0 : ℝ) ≤ T)
  linarith

theorem bt_large (y0 L : ℕ) (T : ℝ) (hT : (2 : ℝ) ^ 16 ≤ T) (hL : (L : ℝ) ≤ T) :
    (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ) ≤
      (100032 : ℝ) * T / Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hT1 : 1 < T := lt_of_lt_of_le (by norm_num) hT
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log T := ⟨_, rfl⟩
  rw [← hl]
  have hlpos : 0 < l := by
    rw [hl]
    exact Real.log_pos hT1
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (l / 16) := ⟨_, rfl⟩
  have hwpos : 0 < w := by
    rw [hw]
    exact Real.exp_pos _
  have hw16 : w ^ 16 = T := by
    rw [hw, ← Real.exp_nat_mul]
    have h1 : ((16 : ℕ) : ℝ) * (l / 16) = l := by
      push_cast
      ring
    rw [h1, hl, Real.exp_log hT0]
  have hw2 : 2 ≤ w := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 := pow_lt_pow_left₀ hcon hwpos.le (by norm_num : (16 : ℕ) ≠ 0)
    rw [hw16] at h1
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = ⌊w⌋₊ := ⟨_, rfl⟩
  have hyw : (y : ℝ) ≤ w := by
    rw [hy]
    exact Nat.floor_le hwpos.le
  have hwy : w < (y : ℝ) + 1 := by
    rw [hy]
    exact Nat.lt_floor_add_one w
  have hy2 : 2 ≤ y := by
    rw [hy]
    exact Nat.le_floor (by exact_mod_cast hw2)
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hy16 : (y : ℝ) ^ 16 ≤ T := by
    rw [← hw16]
    exact pow_le_pow_left₀ (by positivity) hyw 16
  have hT16 : T < ((y : ℝ) + 1) ^ 16 := by
    rw [← hw16]
    exact pow_lt_pow_left₀ hwy hwpos.le (by norm_num)
  have hlog1 : l < 16 * Real.log ((y : ℝ) + 1) := by
    have h1 := Real.log_lt_log hT0 hT16
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogy : 16 * Real.log (y : ℝ) ≤ l := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (y : ℝ) ^ 16) hy16
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by linarith)
  have hmain := primes_bound y0 L y hy2
  have t1 : 2 * (L : ℝ) / Real.log ((y : ℝ) + 1) ≤ 32 * T / l := by
    have hlp : 0 < Real.log ((y : ℝ) + 1) := by linarith
    rw [div_le_div_iff₀ hlp hlpos]
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hlog1.le hL0, mul_le_mul_of_nonneg_right hL hlp.le]
  have hsq : (y : ℝ) ^ 8 ≤ Real.sqrt T := by
    rw [Real.le_sqrt' (by positivity)]
    calc ((y : ℝ) ^ 8) ^ 2 = (y : ℝ) ^ 16 := by ring
      _ ≤ T := hy16
  have t2a : ((y ^ 4 : ℕ) : ℝ) ^ 2 = (y : ℝ) ^ 8 := by
    push_cast
    ring
  have t2e : Real.log ((y ^ 4 : ℕ) : ℝ) = 4 * Real.log (y : ℝ) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have t2 : ((y ^ 4 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 4 : ℕ) : ℝ)) ^ 4 ≤
      Real.sqrt T * (1 + l) ^ 4 := by
    rw [t2a, t2e]
    exact mul_le_mul hsq (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by positivity)
      (Real.sqrt_nonneg T)
  have t3 : (y : ℝ) ≤ Real.sqrt T :=
    le_trans (le_self_pow₀ (by linarith) (by norm_num)) hsq
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.exp (l / 10) := ⟨_, rfl⟩
  have hvpos : 0 < v := by
    rw [hv]
    exact Real.exp_pos _
  have hv10 : v ^ 10 = T := by
    rw [hv, ← Real.exp_nat_mul]
    have h1 : ((10 : ℕ) : ℝ) * (l / 10) = l := by
      push_cast
      ring
    rw [h1, hl, Real.exp_log hT0]
  have hv5 : Real.sqrt T = v ^ 5 := by
    rw [← hv10, show v ^ 10 = (v ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hv1 : 1 + l ≤ 10 * v := by
    have h1 := Real.add_one_le_exp (l / 10)
    rw [← hv] at h1
    linarith
  have h5 : (1 + l) ^ 5 ≤ (100000 : ℝ) * Real.sqrt T := by
    have h1 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + l) hv1 5
    rw [hv5]
    calc (1 + l) ^ 5 ≤ (10 * v) ^ 5 := h1
      _ = 100000 * v ^ 5 := by ring
  have h4 : l ≤ (1 + l) ^ 4 := by
    have a1 : 1 + 2 * l ≤ (1 + l) ^ 2 := by nlinarith
    have a2 : (1 + l) ^ 4 = ((1 + l) ^ 2) ^ 2 := by ring
    nlinarith
  have hfin : Real.sqrt T * (1 + l) ^ 4 + Real.sqrt T ≤ 100000 * T / l := by
    rw [le_div_iff₀ hlpos]
    have hsT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
    have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
    have e1 : l * (1 + l) ^ 4 + l ≤ (1 + l) ^ 5 := by
      have e2 : (1 + l) ^ 5 = (1 + l) ^ 4 + l * (1 + l) ^ 4 := by ring
      linarith
    calc (Real.sqrt T * (1 + l) ^ 4 + Real.sqrt T) * l
        = Real.sqrt T * (l * (1 + l) ^ 4 + l) := by ring
      _ ≤ Real.sqrt T * (1 + l) ^ 5 := mul_le_mul_of_nonneg_left e1 hs0
      _ ≤ Real.sqrt T * (100000 * Real.sqrt T) := mul_le_mul_of_nonneg_left h5 hs0
      _ = 100000 * T := by
        rw [show Real.sqrt T * (100000 * Real.sqrt T) =
          100000 * (Real.sqrt T * Real.sqrt T) by ring, hsT]
  have hsum : (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ) ≤
      32 * T / l + 100000 * T / l := by linarith
  calc (((Finset.Ioc y0 (y0 + L)).filter Nat.Prime).card : ℝ)
      ≤ 32 * T / l + 100000 * T / l := hsum
    _ = 100032 * T / l := by ring

theorem bt_exists (y0 L : ℕ) (T : ℝ) (hT2 : 2 ≤ T) (hL : (L : ℝ) ≤ T) :
    ∃ Q : Finset ℕ, (∀ q : ℕ, q ∈ Q ↔ (y0 < q ∧ q ≤ y0 + L ∧ q.Prime)) ∧
      (Q.card : ℝ) ≤ (100032 : ℝ) * T / Real.log T := by
  refine ⟨(Finset.Ioc y0 (y0 + L)).filter Nat.Prime, fun q => ?_, ?_⟩
  · simp [Finset.mem_filter, Finset.mem_Ioc, and_assoc]
  · by_cases hc : T < (2 : ℝ) ^ 16
    · exact bt_small y0 L T hT2 hc hL
    · exact bt_large y0 L T (not_lt.mp hc) hL

theorem comb (S P Q : Finset ℕ) (a : ℕ)
    (h : ∀ n ∈ S, ∃ p ∈ P, ∃ q ∈ Q, n = p + a * q ∨ n = a * q - p) :
    S.card ≤ 2 * (P.card * Q.card) := by
  have hsub : S ⊆ (P ×ˢ Q).image (fun x : ℕ × ℕ => x.1 + a * x.2) ∪
      (P ×ˢ Q).image (fun x : ℕ × ℕ => a * x.2 - x.1) := by
    intro n hn
    obtain ⟨p, hp, q, hq, hpq⟩ := h n hn
    rcases hpq with h1 | h2
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, h1.symm⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, h2.symm⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((P ×ˢ Q).image (fun x : ℕ × ℕ => x.1 + a * x.2))
    ((P ×ˢ Q).image (fun x : ℕ × ℕ => a * x.2 - x.1))
  have h3 := Finset.card_image_le (s := P ×ˢ Q) (f := fun x : ℕ × ℕ => x.1 + a * x.2)
  have h4 := Finset.card_image_le (s := P ×ˢ Q) (f := fun x : ℕ × ℕ => a * x.2 - x.1)
  rw [Finset.card_product] at h3 h4
  have h5 : S.card ≤ P.card * Q.card + P.card * Q.card :=
    h1.trans (h2.trans (Nat.add_le_add h3 h4))
  linarith

theorem pick (F1 F2 : Finset ℕ) (hF : F1.card + F2.card ≥ 1) :
    (∃ p, p ∈ F1) ∨ (∃ p, p ∈ F2) := by
  by_cases h1 : F1.card = 0
  · right
    have h2 : 0 < F2.card := by omega
    exact Finset.card_pos.mp h2
  · left
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero h1)

theorem core (X h : ℝ) (hX : 16 ≤ X) (hh : 3 ≤ h) (a : ℕ) (ha : 1 ≤ a) (H : ℝ)
    (hH : max h ((a : ℝ) * Real.sqrt X) ≤ H) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H ∧ ∃ p q : ℕ, p.Prime ∧ (p : ℝ) ≤ h ∧
      q.Prime ∧ ((n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ) ∨
        (n : ℤ) + (p : ℤ) = (a : ℤ) * (q : ℤ))) :
    (S.card : ℝ) ≤
      16 * (100032 : ℝ) ^ 2 * H * h / ((a : ℝ) * Real.log X * Real.log h) := by
  have hhH : h ≤ H := (le_max_left _ _).trans hH
  have haH : (a : ℝ) * Real.sqrt X ≤ H := (le_max_right _ _).trans hH
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hsX : 4 ≤ Real.sqrt X := by
    rw [Real.le_sqrt' (by norm_num)]
    linarith
  have hHa : Real.sqrt X ≤ H / a := by
    rw [le_div_iff₀ ha0]
    linarith
  have haH2 : (a : ℝ) ≤ H := by
    nlinarith [mul_le_mul_of_nonneg_left hsX ha0.le]
  have hfl : ((⌊h⌋₊ : ℕ) : ℝ) ≤ h := Nat.floor_le (by linarith)
  obtain ⟨P, hPmem, hPcard⟩ := bt_exists 0 ⌊h⌋₊ h (by linarith) hfl
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (X - h) / a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (X + H + h) / a := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℕ, y0 = ⌈A⌉₊ - 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = ⌊B⌋₊ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = U - y0 := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 4 * (H / a) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact div_nonneg (by linarith) ha0.le
  have hAB : A ≤ B := by
    rw [hA, hB]
    exact div_le_div_of_nonneg_right (by linarith) ha0.le
  have hBA : B - A + 1 ≤ T := by
    rw [hA, hB, hTdef]
    have e1 : (X + H + h) / a - (X - h) / a + 1 = (H + 2 * h + a) / a := by
      field_simp
      ring
    have e2 : 4 * (H / (a : ℝ)) = (4 * H) / a := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) ha0.le
  have hLT : (L : ℝ) ≤ T := by
    refine le_trans ?_ hBA
    by_cases hc : y0 ≤ U
    · rw [hLdef, Nat.cast_sub hc]
      have h1 : ((U : ℕ) : ℝ) ≤ B := by
        rw [hU]
        exact Nat.floor_le hB0
      have h3 : A ≤ ((⌈A⌉₊ : ℕ) : ℝ) := Nat.le_ceil A
      have h4 : ⌈A⌉₊ ≤ y0 + 1 := by omega
      have h5 : ((⌈A⌉₊ : ℕ) : ℝ) ≤ (y0 : ℝ) + 1 := by exact_mod_cast h4
      linarith
    · have h0 : L = 0 := by omega
      rw [h0]
      push_cast
      linarith
  have hT16 : 16 ≤ T := by
    rw [hTdef]
    linarith
  obtain ⟨Q, hQmem, hQcard⟩ := bt_exists y0 L T (by linarith) hLT
  have hcomb : S.card ≤ 2 * (P.card * Q.card) := by
    apply comb S P Q a
    intro n hn
    obtain ⟨hnX, hnH, p, q, hp, hph, hq, hpq⟩ := hS n hn
    have hpP : p ∈ P := by
      rw [hPmem]
      refine ⟨hp.pos, ?_, hp⟩
      rw [zero_add]
      exact Nat.le_floor hph
    have hq1 : 1 ≤ q := hq.one_le
    have hpR0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hqA : A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B := by
      rcases hpq with e | e
      · have e1 : (n : ℝ) - (p : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast e
        constructor
        · rw [hA, div_le_iff₀ ha0]
          linarith
        · rw [hB, le_div_iff₀ ha0]
          linarith
      · have e1 : (n : ℝ) + (p : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast e
        constructor
        · rw [hA, div_le_iff₀ ha0]
          linarith
        · rw [hB, le_div_iff₀ ha0]
          linarith
    have hqQ : q ∈ Q := by
      rw [hQmem]
      have h1 : ⌈A⌉₊ ≤ q := Nat.ceil_le.mpr hqA.1
      have h2 : q ≤ U := by
        rw [hU]
        exact Nat.le_floor hqA.2
      refine ⟨by omega, by omega, hq⟩
    refine ⟨p, hpP, q, hqQ, ?_⟩
    rcases hpq with e | e
    · left
      have e2 : (n : ℤ) = ((p + a * q : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast e2
    · right
      have e2 : ((n + p : ℕ) : ℤ) = ((a * q : ℕ) : ℤ) := by
        push_cast
        linarith
      have e3 : n + p = a * q := by exact_mod_cast e2
      exact Nat.eq_sub_of_add_eq e3
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogh : 0 < Real.log h := Real.log_pos (by linarith)
  have hlogT : Real.log X / 2 ≤ Real.log T := by
    have h1 : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt (by linarith)
    rw [← h1]
    apply Real.log_le_log (by linarith)
    rw [hTdef]
    linarith
  have hQ2 : (Q.card : ℝ) ≤ 8 * 100032 * H / ((a : ℝ) * Real.log X) := by
    refine hQcard.trans ?_
    have hT0 : (0 : ℝ) ≤ 100032 * T := by linarith
    calc 100032 * T / Real.log T ≤ 100032 * T / (Real.log X / 2) :=
          div_le_div_of_nonneg_left hT0 (by linarith) hlogT
      _ = 8 * 100032 * H / ((a : ℝ) * Real.log X) := by
          rw [hTdef]
          field_simp
          ring
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have hprod := mul_le_mul hPcard hQ2 hQ0 (le_trans hP0 hPcard)
  have hcombR : (S.card : ℝ) ≤ 2 * ((P.card : ℝ) * (Q.card : ℝ)) := by exact_mod_cast hcomb
  calc (S.card : ℝ) ≤ 2 * ((P.card : ℝ) * (Q.card : ℝ)) := hcombR
    _ ≤ 2 * ((100032 * h / Real.log h) * (8 * 100032 * H / ((a : ℝ) * Real.log X))) := by
        linarith
    _ = 16 * (100032 : ℝ) ^ 2 * H * h / ((a : ℝ) * Real.log X * Real.log h) := by
        field_simp
        ring

end KcMult

theorem Conjectures.Goldbach.KcDeviationMultiplierCounting : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (X h : ℝ), 16 ≤ X → 3 ≤ h → ∀ (a : ℕ), 1 ≤ a → ∀ H : ℝ, max h ((a : ℝ) * Real.sqrt X) ≤ H → (((Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter (fun n : ℕ => (((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ))).card + ((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + (p : ℤ) = (a : ℤ) * (q : ℤ))).card) ≥ 1)).card : ℝ) ≤ C * H * h / ((a : ℝ) * Real.log X * Real.log h)) := by
  classical
  refine ⟨16 * (100032 : ℝ) ^ 2, by positivity, ?_⟩
  intro X h hX hh a ha H hH
  apply KcMult.core X h hX hh a ha H hH
  intro n hn
  obtain ⟨hnI, hcard⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnI
  have hhH : h ≤ H := (le_max_left _ _).trans hH
  have hXH : 0 ≤ X + H := by linarith
  have hn2R : (n : ℝ) ≤ X + H :=
    (Nat.cast_le.mpr hn2).trans (Nat.floor_le hXH)
  refine ⟨Nat.ceil_le.mp hn1, hn2R, ?_⟩
  rcases KcMult.pick _ _ hcard with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨hpI, hpp, q, hq, e⟩ := Finset.mem_filter.mp hp
    have hph : (p : ℝ) ≤ h :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le (by linarith))
    exact ⟨p, q, hpp, hph, hq, Or.inl e⟩
  · obtain ⟨hpI, hpp, q, hq, e⟩ := Finset.mem_filter.mp hp
    have hph : (p : ℝ) ≤ h :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le (by linarith))
    exact ⟨p, q, hpp, hph, hq, Or.inr e⟩

end SourcePart001

