import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.HighModulus.FiniteReduction

noncomputable section

namespace Goldbach.Dyadic2k.HighModulus

theorem grh_dyadic_odd_progression (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ k r : ℕ, 0 < k → Odd r →
      |progressionError (2 ^ k) r| ≤
        C * Real.sqrt (2 ^ k : ℕ) * (Real.log (4 * (r : ℝ) * ((2 ^ k : ℕ) : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C, hC, ?_⟩
  intro k r hk hr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let H : ℕ := 2 ^ (j + 1)
  have heven : Even H := by
    refine ⟨2 ^ j, ?_⟩
    simp only [H, pow_succ, mul_two]
  have hlarge : 2 ≤ H := by
    have hpow : 0 < (2 : ℕ) ^ j := by positivity
    simp only [H, pow_succ, mul_two]
    omega
  have hrpos : 0 < r := by
    obtain ⟨a, ha⟩ := hr
    omega
  have hc : H.Coprime r := hr.coprime_two_left.pow_left _
  have hin := hAP (2 * r) (H + r) H (by positivity)
    (coprime_doubled_modulus heven hr hc) hlarge
  rw [← progressionError_doubled_modulus heven hr] at hin
  change |progressionError H r| ≤ C * Real.sqrt H * (Real.log (4 * (r : ℝ) * (H : ℝ))) ^ 2
  have harg : 2 * ((2 * r : ℕ) : ℝ) * (H : ℝ) = 4 * (r : ℝ) * (H : ℝ) := by
    push_cast
    ring
  simpa only [harg] using hin

theorem grh_lowModulus_weighted_mass (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k cutoff : ℕ) (c : ℕ → ℝ), 0 < k → cutoff ≤ 2 ^ k →
      |weightedError (oddInterval 0 cutoff) c (progressionError (2 ^ k))| ≤
        C * Real.sqrt (2 ^ k : ℕ) * (Real.log (2 ^ k : ℕ)) ^ 2 *
          ∑ r ∈ oddInterval 0 cutoff, |c r| := by
  obtain ⟨C, hC, hpoint⟩ := grh_dyadic_odd_progression hGRH
  refine ⟨16 * C, by positivity, ?_⟩
  intro k cutoff c hk hcutoff
  have hH₂_nat : 2 ≤ (2 : ℕ) ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hpow : 0 < (2 : ℕ) ^ j := by positivity
    rw [pow_succ, mul_two]
    omega
  let H : ℝ := (2 ^ k : ℕ)
  have hH₂ : 2 ≤ H := by
    dsimp only [H]
    exact_mod_cast hH₂_nat
  have hl : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hpoint' (r : ℕ) (hr : r ∈ oddInterval 0 cutoff) :
      |progressionError (2 ^ k) r| ≤ 16 * C * Real.sqrt H * (Real.log H) ^ 2 := by
    obtain ⟨hinterval, hodd⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrpos, hrcut⟩ := Finset.mem_Ioc.mp hinterval
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hrpos
    have hrH : (r : ℝ) ≤ H := by
      dsimp only [H]
      exact_mod_cast hrcut.trans hcutoff
    have harg : 4 * (r : ℝ) * H ≤ H ^ 4 := by
      calc
        _ ≤ 4 * H * H := by gcongr
        _ = 4 * H ^ 2 := by ring
        _ ≤ H ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg H)
        _ = _ := by ring
    have harg₀ : 1 ≤ 4 * (r : ℝ) * H := by nlinarith
    have hlog : Real.log (4 * (r : ℝ) * H) ≤ 4 * Real.log H := by
      calc
        _ ≤ Real.log (H ^ (4 : ℕ)) := Real.log_le_log (by positivity) harg
        _ = _ := by rw [Real.log_pow]; norm_num
    have hlog₀ : 0 ≤ Real.log (4 * (r : ℝ) * H) := Real.log_nonneg harg₀
    calc
      _ ≤ C * Real.sqrt H * (Real.log (4 * (r : ℝ) * H)) ^ 2 := hpoint k r hk hodd
      _ ≤ C * Real.sqrt H * (4 * Real.log H) ^ 2 := by gcongr
      _ = _ := by ring
  unfold weightedError
  calc
    _ ≤ ∑ r ∈ oddInterval 0 cutoff, |c r * progressionError (2 ^ k) r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ oddInterval 0 cutoff, 16 * C * Real.sqrt H * (Real.log H) ^ 2 * |c r| := by
      apply Finset.sum_le_sum
      intro r hr
      rw [abs_mul, mul_comm |c r|]
      exact mul_le_mul_of_nonneg_right (hpoint' r hr) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

private theorem divisorFactor_power_bound (B p a : ℕ) (hB : 0 < B) (hp : 2 ≤ p) :
    (a + 1) ^ B ≤ (if p < 2 ^ B then B ^ B else 1) * p ^ a := by
  split_ifs with hpB
  · have hquot : B * (a / B) ≤ a := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self a B
    have hdecomp := Nat.mod_add_div a B
    have hmod := Nat.mod_lt a hB
    have ha : a + 1 ≤ B * (a / B + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hshort : a / B + 1 ≤ p ^ (a / B) :=
      (show a / B < 2 ^ (a / B) from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp _)
    calc
      _ ≤ (B * p ^ (a / B)) ^ B := Nat.pow_le_pow_left
        (ha.trans (Nat.mul_le_mul_left B hshort)) _
      _ = B ^ B * p ^ (B * (a / B)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (a / B) B]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hquot)
  · calc
      _ ≤ ((2 : ℕ) ^ a) ^ B := Nat.pow_le_pow_left (show a < 2 ^ a from Nat.lt_two_pow_self) _
      _ = ((2 : ℕ) ^ B) ^ a := pow_right_comm _ _ _
      _ ≤ _ := by simpa only [one_mul] using Nat.pow_le_pow_left (le_of_not_gt hpB) a

theorem card_divisors_le_rpow (B n : ℕ) (hB : 0 < B) (hn : n ≠ 0) :
    (n.divisors.card : ℝ) ≤ (B : ℝ) ^ (2 ^ B : ℕ) * (n : ℝ) ^ (1 / (B : ℝ)) := by
  let weight : ℕ → ℕ := fun p => if p < 2 ^ B then B ^ B else 1
  have hsize : (n.primeFactors.filter (fun p => p < 2 ^ B)).card ≤ 2 ^ B := by
    calc
      _ ≤ (Finset.range (2 ^ B)).card := Finset.card_le_card
        (fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = _ := Finset.card_range _
  have hprod : (∏ p ∈ n.primeFactors, weight p) ≤ (B ^ (2 ^ B)) ^ B := by
    unfold weight
    rw [← Finset.prod_filter, Finset.prod_const, pow_right_comm B]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hB hsize) B
  have hpow : n.divisors.card ^ B ≤ (B ^ (2 ^ B)) ^ B * n := by
    calc
      _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ B := by
        rw [Nat.card_divisors hn, Finset.prod_pow]
      _ ≤ ∏ p ∈ n.primeFactors, weight p * p ^ n.factorization p := by
        apply Finset.prod_le_prod
        intro p hp
        exact divisorFactor_power_bound B p (n.factorization p) hB
          (Nat.prime_of_mem_primeFactors hp).two_le
      _ = (∏ p ∈ n.primeFactors, weight p) * n := by
        rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
      _ ≤ _ := Nat.mul_le_mul_right n hprod
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hB.ne').mp
  rw [mul_pow]
  have hpower : ((n : ℝ) ^ (1 / (B : ℝ))) ^ B = (n : ℝ) := by
    have hdiv : 1 / (B : ℝ) * (B : ℝ) = 1 := by field_simp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hdiv, Real.rpow_one]
  rw [hpower]
  exact_mod_cast hpow

def lowCutoff (k : ℕ) : ℕ :=
  ⌊((2 ^ k : ℕ) : ℝ) ^ (499 / 1000 : ℝ)⌋₊

theorem grh_lowCutoff_power_bound (hGRH : DirichletGRH) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (c : ℕ → ℝ), 0 < k →
      (∀ r ∈ oddInterval 0 (lowCutoff k), |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (oddInterval 0 (lowCutoff k)) c (progressionError (2 ^ k))| ≤
        C * (((2 ^ k : ℕ) : ℝ) ^ (1999 / 2000 : ℝ)) * (Real.log (2 ^ k : ℕ)) ^ 2 := by
  obtain ⟨C, hC, hmass⟩ := grh_lowModulus_weighted_mass hGRH
  let B : ℕ := 2000 * (J + 1)
  have hB : 0 < B := by positivity
  let M : ℝ := (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ J
  have hM : 0 < M := by positivity
  refine ⟨C * M, by positivity, ?_⟩
  intro k c hk hc
  let H : ℝ := (2 ^ k : ℕ)
  let T : ℕ := lowCutoff k
  have hH : 1 ≤ H := by
    dsimp only [H]
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) : 1 ≤ (2 : ℕ) ^ k)
  have hH0 : 0 < H := by positivity
  have hT : (T : ℝ) ≤ H ^ (499 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hTH : T ≤ 2 ^ k := by
    have hreal : (T : ℝ) ≤ H := hT.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (499 / 1000 : ℝ) ≤ 1))
    dsimp only [H] at hreal
    exact_mod_cast hreal
  have hJ : 1 / (B : ℝ) * (J : ℝ) ≤ 1 / 2000 := by
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity : 0 < (B : ℝ))).mpr
    dsimp only [B]
    push_cast
    linarith
  have hterm (r : ℕ) (hr : r ∈ oddInterval 0 T) : |c r| ≤ M * H ^ (1 / 2000 : ℝ) := by
    obtain ⟨hr0, hrT⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hrH : (r : ℝ) ≤ H := by
      dsimp only [H]
      exact_mod_cast hrT.trans hTH
    have hdiv := card_divisors_le_rpow B r hB hr0.ne'
    calc
      _ ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := hc r hr
      _ ≤ (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ) * H ^ (1 / (B : ℝ))) ^ J := by
        gcongr
        exact hdiv.trans (by gcongr)
      _ = M * H ^ (1 / (B : ℝ) * (J : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / (B : ℝ))), ← Real.rpow_mul hH0.le]
        dsimp only [M]
        rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hJ) hM.le
  have hcard : (oddInterval 0 T).card ≤ T := (Finset.card_filter_le _ _).trans (by simp)
  have hcoeff : (∑ r ∈ oddInterval 0 T, |c r|) ≤ H ^ (499 / 1000 : ℝ) * (M * H ^ (1 / 2000 : ℝ)) := by
    calc
      _ ≤ ∑ _r ∈ oddInterval 0 T, M * H ^ (1 / 2000 : ℝ) := Finset.sum_le_sum hterm
      _ = ((oddInterval 0 T).card : ℝ) * (M * H ^ (1 / 2000 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard :
        ((oddInterval 0 T).card : ℝ) ≤ (T : ℝ)).trans hT) (by positivity)
  calc
    _ ≤ C * Real.sqrt H * (Real.log H) ^ 2 * (∑ r ∈ oddInterval 0 T, |c r|) :=
      hmass k T c hk hTH
    _ ≤ C * Real.sqrt H * (Real.log H) ^ 2 * (H ^ (499 / 1000 : ℝ) * (M * H ^ (1 / 2000 : ℝ))) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = (C * M) * (H ^ (1 / 2 : ℝ) * H ^ (499 / 1000 : ℝ) * H ^ (1 / 2000 : ℝ)) * (Real.log H) ^ 2 := by
      rw [Real.sqrt_eq_rpow]
      ac_rfl
    _ = _ := by
      change C * M * (H ^ (1 / 2 : ℝ) * H ^ (499 / 1000 : ℝ) * H ^ (1 / 2000 : ℝ)) *
        (Real.log H) ^ 2 = C * M * H ^ (1999 / 2000 : ℝ) * (Real.log H) ^ 2
      rw [← Real.rpow_add hH0, ← Real.rpow_add hH0,
        show (1 / 2 : ℝ) + 499 / 1000 + 1 / 2000 = 1999 / 2000 by norm_num]

open Filter Asymptotics

theorem grh_lowCutoff_saving (hGRH : DirichletGRH) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      (∀ r ∈ oddInterval 0 (lowCutoff k), |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (oddInterval 0 (lowCutoff k)) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  obtain ⟨C, hC, hpow⟩ := grh_lowCutoff_power_bound hGRH J
  have hlogs : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (3 : ℕ) ≤ (ε / C) * x ^ (1 / 2000 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 3
      (by norm_num : (0 : ℝ) < 1 / 2000)).bound (div_pos hε hC),
      eventually_ge_atTop (1 : ℝ)] with x hx h1
    have hnonneg : 0 ≤ x := by linarith
    have hlog := Real.log_nonneg h1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
      abs_of_nonneg (Real.rpow_nonneg hnonneg _), ← Real.rpow_natCast,
      Nat.cast_ofNat] using hx
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hlogs
  refine ⟨max 64 ⌈Y⌉₊, le_max_left _ _, ?_⟩
  intro k hk c hc
  have hk₆₄ : 64 ≤ k := (le_max_left _ _).trans hk
  have hk₀ : 0 < k := by omega
  let H : ℝ := (2 ^ k : ℕ)
  have hkH_nat : k < 2 ^ k := Nat.lt_two_pow_self
  have hkH : (k : ℝ) < H := by
    dsimp only [H]
    exact_mod_cast hkH_nat
  have hH₁ : 1 < H := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
    exact hk₁.trans_lt hkH
  have hH₀ : 0 < H := by linarith
  have hceil : ⌈Y⌉₊ ≤ k := (le_max_right 64 ⌈Y⌉₊).trans hk
  have hceil' : (⌈Y⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hceil
  have hYH : Y ≤ H := (Nat.le_ceil Y).trans (hceil'.trans hkH.le)
  have hlog : 0 < Real.log H := Real.log_pos hH₁
  have hh := hpow k c hk₀ hc
  refine hh.trans ?_
  change C * H ^ (1999 / 2000 : ℝ) * (Real.log H) ^ 2 ≤ ε * (H / Real.log H)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = C * H ^ (1999 / 2000 : ℝ) * (Real.log H) ^ 3 := by ring
    _ ≤ C * H ^ (1999 / 2000 : ℝ) * ((ε / C) * H ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hY H hYH) (by positivity)
    _ = (C * (ε / C)) * (H ^ (1999 / 2000 : ℝ) * H ^ (1 / 2000 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hH₀, show (1999 / 2000 : ℝ) + 1 / 2000 = 1 by norm_num,
        Real.rpow_one, show C * (ε / C) = ε by field_simp]

end Goldbach.Dyadic2k.HighModulus
