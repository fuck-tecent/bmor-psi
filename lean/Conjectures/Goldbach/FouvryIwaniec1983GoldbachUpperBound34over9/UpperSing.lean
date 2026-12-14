import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperDefs

/-!
Prime divisors above the logarithmic cutoff have a uniformly vanishing
effect on the truncated singular product.
-/

noncomputable section
namespace FIGold
open Filter Finset
open scoped Topology

private theorem upper_prime_count {H : ℕ} (hH : 0 < H) {t : ℝ} (ht : 0 < t)
    {S : Finset ℕ} (hs : S ⊆ H.primeFactors) (hp : ∀ p ∈ S, t ≤ (p : ℝ)) :
    (S.card : ℝ) * Real.log t ≤ Real.log H := by
  have h0 (p : ℕ) (h : p ∈ S) : (0 : ℝ) < p := ht.trans_le (hp p h)
  have hnat : ∏ p ∈ S, p ≤ H := by
    refine le_trans ?_ (Nat.le_of_dvd hH (Nat.prod_primeFactors_dvd H))
    exact prod_le_prod_of_subset_of_one_le hs (fun p h _ => (Nat.prime_of_mem_primeFactors h).pos)
  calc
    _ = ∑ _ ∈ S, Real.log t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, Real.log p := sum_le_sum (fun p h => Real.log_le_log ht (hp p h))
    _ = Real.log (∏ p ∈ S, (p : ℝ)) := (Real.log_prod (fun p h => (h0 p h).ne')).symm
    _ ≤ _ := Real.log_le_log (prod_pos h0) (by rw [← Nat.cast_prod]; exact_mod_cast hnat)

theorem upper_large_divisor_product {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ H.primeFactors →
      (∀ p ∈ S, max 3 ⌊Real.log (H : ℝ)⌋₊ < p) →
      ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 + δ := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun H : ℕ => 2 / Real.log (Real.log (H : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht)
  have he := hlim.rexp.eventually_le_const (by simpa using hδ : Real.exp 0 < 1 + δ)
  filter_upwards [he, ht.eventually_ge_atTop 4, eventually_gt_atTop 0] with H hlimit hlog hH
  intro S hs hp
  let t := Real.log (H : ℝ)
  have ht4 : 4 ≤ t := hlog
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have htp (p : ℕ) (h : p ∈ S) : t ≤ (p : ℝ) :=
    (Nat.lt_of_floor_lt ((le_max_right _ _).trans_lt (hp p h))).le
  have hcard : (S.card : ℝ) * Real.log t ≤ t := upper_prime_count hH ht0 hs htp
  calc
    _ ≤ ∏ _ ∈ S, Real.exp (2 / t) := by
      apply Finset.prod_le_prod₀
      · intro p h
        have h' := htp p h
        exact div_nonneg (by linarith) (by linarith)
      · intro p h
        have h' := htp p h
        refine le_trans ?_ (Real.add_one_le_exp (2 / t))
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < p - 2)]
        field_simp
        nlinarith
    _ = Real.exp ((S.card : ℝ) * (2 / t)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ Real.exp (2 / Real.log t) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_div_iff₀ ht0 hlt]
      linarith only [hcard]
    _ ≤ _ := hlimit

end FIGold

/-!
The singular product at the logarithmic cutoff. We use the twin
prime factors and the Mertens product from logtrusoul's
Dyadic2kLitP3starUpperSieveGrh.Proof1 and
Dyadic2kLitRiNarrowStripSieve.RI.FullDensity (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Filter Finset Dyadic2k.RI
open Dyadic2k.P3star (twinFactor twinDefect twinFactor_pos twinFactor_le_one)
open GoldbachReflectedMertens (oddPrimeProduct)

def singCut (H : ℕ) := max 3 ⌊Real.log (H : ℝ)⌋₊

private def twinPart (P : ℕ) := ∏ p ∈ range (P + 1), twinFactor p

private def corrPrimes (H Z : ℕ) := (oddPrimesUpTo Z).filter (fun p => p ∣ H)

private def corrPart (H Z : ℕ) :=
  ∏ p ∈ corrPrimes H Z, (((p : ℝ) - 1) / ((p : ℝ) - 2))

private theorem twinPart_mono {P Z : ℕ} (hp : P ≤ Z) : twinPart Z ≤ twinPart P :=
  prod_le_prod_of_subset_of_le_one₀ (range_mono (Nat.succ_le_succ hp))
    (fun p _ => (twinFactor_pos p).le) (fun p _ _ => twinFactor_le_one p)

private theorem twinPart_lower_aux (P : ℕ) (hP : 2 ≤ P) :
    (P : ℝ) / (2 * (P - 1 : ℝ)) ≤ twinPart P := by
  induction P, hP using Nat.le_induction with
  | base => norm_num [twinPart, prod_range_succ, twinFactor, twinDefect]
  | succ n hn ih =>
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    have hp0 : 0 ≤ (1 : ℝ) - 1 / (n : ℝ)^2 :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
    have hp : (1 : ℝ) - 1 / (n : ℝ)^2 ≤ twinFactor (n + 1) := by
      unfold twinFactor twinDefect
      split
      · simp
      · exact sub_le_sub_left (by positivity) _
    have heq : twinPart (n + 1) = twinPart n * twinFactor (n + 1) :=
      prod_range_succ _ _
    rw [heq]
    calc
      _ = (n : ℝ) / (2 * (n - 1 : ℝ)) * (1 - 1 / (n : ℝ)^2) := by
        push_cast
        rw [add_sub_cancel_right]
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih hp hp0 ((by positivity : 0 ≤ (n : ℝ) / (2 * (n - 1 : ℝ))).trans ih)

private theorem twinPart_lower (P : ℕ) : (1 / 2 : ℝ) ≤ twinPart P := by
  by_cases hp : 2 ≤ P
  · have h : (2 : ℝ) ≤ P := by exact_mod_cast hp
    exact le_trans ((le_div_iff₀ (by linarith : 0 < 2 * (P - 1 : ℝ))).mpr
      (by linarith)) (twinPart_lower_aux P hp)
  · have h : twinPart 2 = 1 := by norm_num [twinPart, prod_range_succ, twinFactor, twinDefect]
    exact le_trans (by rw [h]; norm_num) (twinPart_mono (not_le.mp hp).le)

private theorem oddPrime_above_two {p Z : ℕ} (hp : p ∈ oddPrimesUpTo Z) : 2 < p := by
  obtain ⟨_, hp, ho⟩ := mem_filter.mp hp
  have h2 := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

private theorem corrPart_one (H P : ℕ) : 1 ≤ corrPart H P := by
  apply one_le_prod₀
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast oddPrime_above_two (mem_filter.mp hp).1
  exact (one_le_div (by linarith)).mpr (by linarith)

private theorem sing_eq (H : ℕ) :
    sing H = 2 * twinPart (singCut H) * corrPart H (singCut H) := by
  have hc : (Icc 3 (singCut H)).filter (fun p => p.Prime ∧ p ∣ H) = corrPrimes H (singCut H) := by
    ext p
    constructor
    · intro hp
      obtain ⟨ha, hpr, hd⟩ := mem_filter.mp hp
      obtain ⟨hl, hh⟩ := mem_Icc.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpr,
        hpr.odd_of_ne_two (by omega)⟩, hd⟩
    · intro hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      have hlo := oddPrime_above_two hp
      obtain ⟨ha, hpr, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, Nat.le_of_lt_succ (mem_range.mp ha)⟩, hpr, hd⟩
  have ht : (Icc 3 (singCut H)).filter Nat.Prime =
      (range (singCut H + 1)).filter (fun p => p.Prime ∧ 2 < p) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨hl, hh⟩, hp⟩
      exact ⟨by omega, hp, hl⟩
    · rintro ⟨hh, hp, hl⟩
      exact ⟨⟨hl, by omega⟩, hp⟩
  change 2 * (∏ p ∈ (Icc 3 (singCut H)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
    (∏ p ∈ (Icc 3 (singCut H)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ H),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))) = _
  rw [hc, ht, prod_filter]
  unfold twinPart corrPart
  congr 2
  refine prod_congr rfl fun p _ => ?_
  by_cases h : p.Prime ∧ 2 < p <;> simp [twinFactor, twinDefect, h]

theorem sing_one (H : ℕ) : 1 ≤ sing H := by
  rw [sing_eq]
  have h := twinPart_lower (singCut H)
  exact one_le_mul_of_one_le_of_one_le (by linarith) (corrPart_one H _)

private theorem corr_split {H P Z : ℕ} (hp : P ≤ Z) :
    corrPart H Z = corrPart H P *
      ∏ p ∈ corrPrimes H Z \ corrPrimes H P, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hs : corrPrimes H P ⊆ corrPrimes H Z := by
    intro p h
    obtain ⟨h, hd⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨range_mono (Nat.succ_le_succ hp) ha, hb⟩, hd⟩
  rw [mul_comm, corrPart, corrPart, prod_sdiff hs]

private theorem corr_eventual :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, singCut H ≤ Z →
      corrPart H Z ≤ corrPart H (singCut H) * (1 + 1 / 100000) := by
  filter_upwards [upper_large_divisor_product (by norm_num : (0 : ℝ) < 1 / 100000),
    eventually_gt_atTop 0] with H he hH
  intro Z hz
  rw [corr_split hz]
  refine mul_le_mul_of_nonneg_left (he _ ?_ ?_) (zero_le_one.trans (corrPart_one _ _))
  · intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1, hd, hH.ne'⟩
  · intro p hp
    obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨_, hpr⟩ := mem_filter.mp hp
    by_contra! hle
    exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩, hd⟩)

private theorem corr_product (H Z : ℕ) :
    rosserDensityProduct ((oddPrimesUpTo Z).filter (fun p => ¬p ∣ H)) =
      goldbachEulerProduct Z * corrPart H Z := by
  unfold rosserDensityProduct goldbachEulerProduct corrPart corrPrimes
  rw [← prod_filter_mul_prod_filter_not (oddPrimesUpTo Z) (fun p => p ∣ H)
    (fun p => 1 - 1 / ((p : ℝ) - 1)), mul_right_comm, ← prod_mul_distrib]
  have he : (∏ p ∈ (oddPrimesUpTo Z).filter (fun p => p ∣ H),
      (1 - 1 / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    apply prod_eq_one
    intro p hp
    have h : (2 : ℝ) < p := by exact_mod_cast oddPrime_above_two (mem_filter.mp hp).1
    field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]
    ring
  rw [he, one_mul]

theorem upper_odd_product_nonneg (Z : ℕ) : 0 ≤ oddPrimeProduct Z := by
  apply prod_nonneg
  intro p hp
  have h := (mem_filter.mp (mem_erase.mp hp).2).2.one_lt
  have h' : (1 : ℝ) < p := by exact_mod_cast h
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h'.le)

theorem upper_density_product :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, singCut H ≤ Z →
      rosserDensityProduct ((oddPrimesUpTo Z).filter (fun p => ¬p ∣ H)) ≤
        oddPrimeProduct Z * sing H / 2 * (1 + 1 / 100000) := by
  filter_upwards [corr_eventual] with H hc
  intro Z hz
  rw [corr_product, goldbachEulerProduct_factorization, sing_eq]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (twinPart_mono hz)
    (upper_odd_product_nonneg Z)) (hc Z hz) (zero_le_one.trans (corrPart_one _ _))
    (mul_nonneg (upper_odd_product_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1/2).trans
      (twinPart_lower _)))) ?_
  exact le_of_eq (by ring)

end FIGold
