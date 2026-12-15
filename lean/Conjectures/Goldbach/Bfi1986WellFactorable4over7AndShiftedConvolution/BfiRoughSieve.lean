import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiLayer1Sw

/-!
Path A (`BfiRoughSieve`): Unconditional `P₀`-roughness sieve (`P₀ = ⌊(log X)^B_P⌋₊`) for Layer 1
and Stage 1 of BFI `4/7 - ε`:
- `IsRough P₀ n` and `IsSmooth P₀ n`, complete multiplicativity of `IsRough` under `dirConv`,
- `vonMangoldt_sub_rough_sum_bound`: restricting `Λ` to `P₀`-rough integers costs only
  `O(Q * P₀ * (log X)^2)`,
- Exact alternating-binomial Bonferroni identity + trivial-harmonic tail bound (`exists_bonf_param`),
- Exact smooth–Möbius convolution identity `(1_{IsSmooth P₀} * μ)(n) = 1_{IsRough P₀}(n) * μ(n)`
  + telescoping & Rankin's trick (`sum_isSmooth_inv_le`, `sum_isSmooth_rpow_neg_le`),
- Rough Type I bound (`typeI_rough_sum_bound`),
- Rough `HasLogSW` for monotone `1, log` (`hasLogSW_monotone_rough_single`) and for truncated Möbius
  (`exists_hasLogSW_moebius_rough_single`), with ZERO GRH and ZERO Mertens!
-/

namespace Bfi47

open Finset ArithmeticFunction Filter OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-! ### 1. `IsRough` and `IsSmooth` basics and complete multiplicativity -/

/-- `n` has no prime divisor `< P₀`. -/
def IsRough (P₀ n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → P₀ ≤ p

/-- `n ≥ 1` and every prime divisor of `n` is `< P₀`. -/
def IsSmooth (P₀ n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p < P₀

theorem isRough_one (P₀ : ℕ) : IsRough P₀ 1 := fun p hp hd =>
  absurd (Nat.dvd_one.mp hd) hp.ne_one

theorem isRough_mul {P₀ a b : ℕ} : IsRough P₀ (a * b) ↔ IsRough P₀ a ∧ IsRough P₀ b := by
  constructor
  · intro h
    exact ⟨fun p hp hda => h p hp (dvd_mul_of_dvd_left hda b),
      fun p hp hdb => h p hp (dvd_mul_of_dvd_right hdb a)⟩
  · rintro ⟨ha, hb⟩ p hp hd
    rcases hp.dvd_mul.mp hd with hda | hdb
    · exact ha p hp hda
    · exact hb p hp hdb

theorem isRough_odd {P₀ n : ℕ} (hP : 3 ≤ P₀) (h : IsRough P₀ n) : Odd n := by
  refine Nat.not_even_iff_odd.mp fun hev => ?_
  have h2 : P₀ ≤ 2 := h 2 Nat.prime_two (even_iff_two_dvd.mp hev)
  omega

theorem isRough_coprime_of_gcd_lt {P₀ k₁ k₂ : ℕ} (h₁ : IsRough P₀ k₁)
    (hlt : Nat.gcd k₁ k₂ < P₀) (hk₁ : 1 ≤ k₁) : Nat.Coprime k₁ k₂ := by
  unfold Nat.Coprime
  by_contra hne
  have hgpos : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left k₂ hk₁
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hp_ge : P₀ ≤ p := h₁ p hp (dvd_trans hpg (Nat.gcd_dvd_left k₁ k₂))
  have hp_le : p ≤ Nat.gcd k₁ k₂ := Nat.le_of_dvd hgpos hpg
  omega

theorem isRough_dirConv_mul {P₀ : ℕ} (f g : ℕ → ℂ) (n : ℕ) :
    (if IsRough P₀ n then dirConv f g n else 0) =
      dirConv (fun k => if IsRough P₀ k then f k else 0)
        (fun k => if IsRough P₀ k then g k else 0) n := by
  unfold dirConv
  by_cases hn : IsRough P₀ n
  · rw [ite_eq_left hn]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    obtain ⟨h1, h2⟩ := isRough_mul.mp (hmul.symm ▸ hn)
    dsimp only; rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right hn]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    dsimp only
    by_cases h1 : IsRough P₀ p.1
    · have h2 : ¬ IsRough P₀ p.2 := fun h2 => hn (hmul ▸ isRough_mul.mpr ⟨h1, h2⟩)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `P₀`-rough twisted Heath–Brown `k = 2` pointwise identity for `n ≤ X`. -/
theorem isRough_twisted_vonMangoldt_eq_hbTwo {P₀ q X n : ℕ} (hn : n ≤ X)
    (χ : DirichletCharacter ℂ q) :
    (if IsRough P₀ n then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) =
      2 * dirConv
            (fun k => if IsRough P₀ k then χ (k : ZMod q) * (Real.log (k : ℝ) : ℂ) else 0)
            (fun k => if IsRough P₀ k then
              χ (k : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) n -
      dirConv
        (dirConv
          (fun k => if IsRough P₀ k then χ (k : ZMod q) * (Real.log (k : ℝ) : ℂ) else 0)
          (fun k => if IsRough P₀ k then
            χ (k : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0))
        (dirConv
          (fun k => if IsRough P₀ k then χ (k : ZMod q) else 0)
          (fun k => if IsRough P₀ k then
            χ (k : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0)) n := by
  have hhb := twisted_vonMangoldt_eq_hbTwo hn χ
  rw [hhb]
  have h1 : ∀ A B : ℂ, (if IsRough P₀ n then 2 * A - B else 0) =
      2 * (if IsRough P₀ n then A else 0) - (if IsRough P₀ n then B else 0) := by
    intro A B; split_ifs <;> ring
  rw [h1, isRough_dirConv_mul, isRough_dirConv_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only; rw [isRough_dirConv_mul, isRough_dirConv_mul]

/-! ### 2. Restricting `Λ` to `P₀`-rough integers -/

/-- Difference between twisted `Λ` and `P₀`-rough twisted `Λ`, summed over coprime moduli `d ≤ Q`,
is bounded by `2 * Q * P₀ * (Nat.log 2 X + 1) * log X`. -/
theorem vonMangoldt_sub_rough_sum_bound (a : ℤ) {v X Q P₀ : ℕ}
    (hX : 2 ≤ X) (hP : 2 ≤ P₀) (χ : DirichletCharacter ℂ (2 ^ v)) (lam : ℕ → ℝ)
    (hlam : ∀ d, |lam d| ≤ 1) :
    ‖∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs),
        (lam d : ℂ) * centeredErrZ a X d
          (fun n => χ (n : ZMod (2 ^ v)) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖ ≤
      2 * (Q : ℝ) * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
  let f : ℕ → ℂ := fun n =>
    χ (n : ZMod (2 ^ v)) * (ArithmeticFunction.vonMangoldt n : ℂ) -
      if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0
  let S_bad : Finset ℕ := (Finset.Icc 1 X).filter (fun n => ¬ IsRough P₀ n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_sub : S_bad ⊆ ((Finset.range P₀) ×ˢ (Finset.Icc 1 (Nat.log 2 X))).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hnI, hnr, hΛ⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
    have hpp : IsPrimePow n := by
      by_contra hnot
      exact hΛ (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
    rcases hpp with ⟨p, k, hp_pr, hk_pos, hpk⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp_pr
    have hp_lt : p < P₀ := by
      by_contra hge
      apply hnr
      intro q hq hqn
      have hqp : q ∣ p := hq.dvd_of_dvd_pow (hpk.symm ▸ hqn)
      rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl
      · exact absurd rfl hq.ne_one
      · omega
    have hk_le : k ≤ Nat.log 2 X := by
      have h2k : 2 ^ k ≤ X := (Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans hnX)
      exact Nat.le_log_of_pow_le (by decide) h2k
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hp_lt, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, hpk⟩
  have hS_card : S_bad.card ≤ P₀ * (Nat.log 2 X + 1) := by
    calc S_bad.card
        ≤ (((Finset.range P₀) ×ˢ (Finset.Icc 1 (Nat.log 2 X))).image (fun pk => pk.1 ^ pk.2)).card :=
          Finset.card_le_card hS_sub
      _ ≤ ((Finset.range P₀) ×ˢ (Finset.Icc 1 (Nat.log 2 X))).card := Finset.card_image_le
      _ = P₀ * Nat.log 2 X := by rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ P₀ * (Nat.log 2 X + 1) := Nat.mul_le_mul_left P₀ (Nat.le_succ _)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hsum_f : ∑ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
    have hfilt : ∑ n ∈ Finset.Icc 1 X, ‖f n‖ = ∑ n ∈ S_bad, ‖f n‖ := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) (fun n hn => ?_) (fun _ _ => rfl)
      obtain ⟨hnI, hnot⟩ := Finset.mem_sdiff.mp hn
      have hcond : IsRough P₀ n ∨ ArithmeticFunction.vonMangoldt n = 0 := by
        by_contra hc; push Not at hc; exact hnot (Finset.mem_filter.mpr ⟨hnI, hc.1, hc.2⟩)
      dsimp only [f]
      rcases hcond with hr | hΛ
      · rw [ite_eq_left hr, sub_self, norm_zero]
      · rw [hΛ, Complex.ofReal_zero, mul_zero]; simp
    rw [hfilt]
    calc ∑ n ∈ S_bad, ‖f n‖
        ≤ ∑ _n ∈ S_bad, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hnI, hnr, _⟩ := Finset.mem_filter.mp hn
          dsimp only [f]
          rw [ite_eq_right hnr, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          refine (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans ?_
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hnI).2))
      _ = (S_bad.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((P₀ * (Nat.log 2 X + 1) : ℕ) : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) hlogX_nn
      _ = (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by push_cast; ring
  have hper_d : ∀ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs),
      ‖(lam d : ℂ) * centeredErrZ a X d f‖ ≤
        2 * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hphi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hlam d)).trans ?_
    unfold centeredErrZ
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), f n‖ ≤
        ∑ n ∈ Finset.Icc 1 X, ‖f n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)
    have h2 : ‖(∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n d), f n) / (Nat.totient d : ℂ)‖ ≤
        ∑ n ∈ Finset.Icc 1 X, ‖f n‖ := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) hphi1).trans
        ((norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _))
    linarith only [h1, h2, hsum_f]
  have hcard_d : (((Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs)).card : ℝ) ≤ (Q : ℝ) := by
    have hc : ((Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs)).card ≤ Q :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact_mod_cast hc
  calc ‖∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs), (lam d : ℂ) * centeredErrZ a X d f‖
      ≤ ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs), ‖(lam d : ℂ) * centeredErrZ a X d f‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs),
          (2 * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := Finset.sum_le_sum hper_d
    _ = (((Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs)).card : ℝ) *
          (2 * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ) * (2 * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_d (by positivity)
    _ = 2 * (Q : ℝ) * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by ring

/-! ### 3. Exact Bonferroni truncated Möbius sieve and trivial-harmonic tail bound -/

/-- Primes strictly below `P₀`. -/
def smallPrimes (P₀ : ℕ) : Finset ℕ :=
  (Finset.Ico 2 P₀).filter Nat.Prime

/-- Subsets of `smallPrimes P₀` of cardinality `≤ K`. -/
def smoothSqf (P₀ K : ℕ) : Finset (Finset ℕ) :=
  (smallPrimes P₀).powerset.filter (fun s => s.card ≤ K)

/-- Subsets of `smallPrimes P₀` of cardinality `= K`. -/
def smoothSqfEq (P₀ K : ℕ) : Finset (Finset ℕ) :=
  (smallPrimes P₀).powerset.filter (fun s => s.card = K)

/-- Squarefree product of a finite set of primes. -/
def sqfProd (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p

theorem sqfProd_pos {P₀ : ℕ} {s : Finset ℕ} (hs : s ⊆ smallPrimes P₀) : 1 ≤ sqfProd s := by
  unfold sqfProd
  refine Finset.one_le_prod fun p hp => ?_
  exact (Finset.mem_filter.mp (hs hp)).2.one_lt.le

theorem sqfProd_dvd_iff {P₀ n : ℕ} {s : Finset ℕ} (hs : s ⊆ smallPrimes P₀) :
    sqfProd s ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp [sqfProd]
  | insert a t hat ih =>
    have ha_mem : a ∈ smallPrimes P₀ := hs (Finset.mem_insert_self a t)
    have ht_sub : t ⊆ smallPrimes P₀ := fun p hp => hs (Finset.mem_insert_of_mem hp)
    have ha_pr : a.Prime := (Finset.mem_filter.mp ha_mem).2
    have hcop : Nat.Coprime a (sqfProd t) := by
      unfold sqfProd
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : p.Prime := (Finset.mem_filter.mp (ht_sub hp)).2
      exact (Nat.coprime_primes ha_pr hp_pr).mpr (fun heq => hat (heq ▸ hp))
    rw [sqfProd, Finset.prod_insert hat]
    change a * sqfProd t ∣ n ↔ ∀ p ∈ insert a t, p ∣ n
    constructor
    · intro hd p hp
      rcases Finset.mem_insert.mp hp with rfl | hpt
      · exact dvd_trans (dvd_mul_right p _) hd
      · exact (ih ht_sub).mp (dvd_trans (dvd_mul_left _ a) hd) p hpt
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall a (Finset.mem_insert_self a t))
        ((ih ht_sub).mpr fun p hp => hall p (Finset.mem_insert_of_mem hp))

/-- Exact alternating binomial sum identity: for `m ≥ 1`,
`∑_{j=0}^k (-1)^j C(m, j) = (-1)^k C(m - 1, k)`. -/
theorem alt_choose_sum (m k : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) =
      ((-1 : ℝ) ^ k) * (Nat.choose (m - 1) k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : Nat.choose m (k + 1) = Nat.choose (m - 1) k + Nat.choose (m - 1) (k + 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm1]
      exact Nat.choose_succ_succ (m - 1) k
    rw [hpascal, Nat.cast_add, pow_succ]
    ring

/-- Upper Bonferroni sieve weight of depth `2 * R` for `P₀`-roughness. -/
def bonfUpper (P₀ R n : ℕ) : ℝ :=
  ∑ s ∈ smoothSqf P₀ (2 * R), ((-1 : ℝ) ^ s.card) * (if sqfProd s ∣ n then (1 : ℝ) else 0)

/-- Exact Bonferroni inequalities: for every `n ≥ 1` and `R : ℕ`,
`0 ≤ bonfUpper P₀ R n - 1_{IsRough P₀ n} ≤ ∑_{s ∈ smoothSqfEq P₀ (2 * R)} 1_{sqfProd s ∣ n}`. -/
theorem bonfUpper_sub_rough_bounds (P₀ R n : ℕ) (hn : 1 ≤ n) :
    0 ≤ bonfUpper P₀ R n - (if IsRough P₀ n then (1 : ℝ) else 0) ∧
    bonfUpper P₀ R n - (if IsRough P₀ n then (1 : ℝ) else 0) ≤
      ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ n then (1 : ℝ) else 0) := by
  let T : Finset ℕ := (smallPrimes P₀).filter (fun p => p ∣ n)
  have hT_sub : T ⊆ smallPrimes P₀ := Finset.filter_subset _ _
  have hrough_iff : IsRough P₀ n ↔ T = ∅ := by
    constructor
    · intro hr
      ext p; simp only [T, smallPrimes, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨_, hp_lt⟩, hp_pr⟩, hpn⟩
      have := hr p hp_pr hpn; omega
    · intro hTe p hp hpn
      by_contra hlt
      have hmem : p ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le, by omega⟩, hp⟩, hpn⟩
      rw [hTe] at hmem; exact Finset.notMem_empty p hmem
  have hdvd_T : ∀ s ∈ (smallPrimes P₀).powerset, (sqfProd s ∣ n ↔ s ⊆ T) := by
    intro s hs
    rw [sqfProd_dvd_iff (Finset.mem_powerset.mp hs)]
    constructor
    · intro h p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hs hp, h p hp⟩
    · intro h p hp; exact (Finset.mem_filter.mp (h hp)).2
  have hbonf_T : bonfUpper P₀ R n =
      ∑ j ∈ Finset.range (2 * R + 1), ((-1 : ℝ) ^ j) * (Nat.choose T.card j : ℝ) := by
    unfold bonfUpper smoothSqf
    have hfilt : ∑ s ∈ (smallPrimes P₀).powerset.filter (fun s => s.card ≤ 2 * R),
          ((-1 : ℝ) ^ s.card) * (if sqfProd s ∣ n then (1 : ℝ) else 0) =
        ∑ s ∈ T.powerset.filter (fun s => s.card ≤ 2 * R), ((-1 : ℝ) ^ s.card) := by
      have hsub : T.powerset.filter (fun s => s.card ≤ 2 * R) ⊆
          (smallPrimes P₀).powerset.filter (fun s => s.card ≤ 2 * R) := by
        intro s hs
        obtain ⟨hsT, hsc⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsT).trans hT_sub), hsc⟩
      symm
      refine Finset.sum_subset_zero_on_sdiff hsub (fun s hs => ?_) (fun s hs => ?_)
      · obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hsP, hsc⟩ := Finset.mem_filter.mp hs1
        have hnotT : ¬ s ⊆ T := fun h => hs2 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hsc⟩)
        rw [ite_eq_right (fun hd => hnotT ((hdvd_T s hsP).mp hd)), mul_zero]
      · obtain ⟨hsT, _⟩ := Finset.mem_filter.mp hs
        have hsP : s ∈ (smallPrimes P₀).powerset := Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsT).trans hT_sub)
        rw [ite_eq_left ((hdvd_T s hsP).mpr (Finset.mem_powerset.mp hsT)), mul_one]
    rw [hfilt]
    have hmaps : ∀ s ∈ T.powerset.filter (fun s => s.card ≤ 2 * R), s.card ∈ Finset.range (2 * R + 1) :=
      fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ 2 * R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfib : (T.powerset.filter (fun s => s.card ≤ 2 * R)).filter (fun s => s.card = j) =
        Finset.powersetCard j T := by
      ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsT, _⟩, rfl⟩; exact ⟨hsT, rfl⟩
      · rintro ⟨hsT, rfl⟩; exact ⟨⟨hsT, hj_le⟩, rfl⟩
    rw [hfib, Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]),
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  have hrhs_T : ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ n then (1 : ℝ) else 0) =
      (Nat.choose T.card (2 * R) : ℝ) := by
    unfold smoothSqfEq
    have hsub : Finset.powersetCard (2 * R) T ⊆
        (smallPrimes P₀).powerset.filter (fun s => s.card = 2 * R) := by
      intro s hs
      obtain ⟨hsT, hsc⟩ := Finset.mem_powersetCard.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsT.trans hT_sub), hsc⟩
    have heq : ∑ s ∈ (smallPrimes P₀).powerset.filter (fun s => s.card = 2 * R),
          (if sqfProd s ∣ n then (1 : ℝ) else 0) =
        ∑ _s ∈ Finset.powersetCard (2 * R) T, (1 : ℝ) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff hsub (fun s hs => ?_) (fun s hs => ?_)
      · obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hsP, hsc⟩ := Finset.mem_filter.mp hs1
        have hnotT : ¬ s ⊆ T := fun h => hs2 (Finset.mem_powersetCard.mpr ⟨h, hsc⟩)
        exact ite_eq_right (fun hd => hnotT ((hdvd_T s hsP).mp hd))
      · obtain ⟨hsT, _⟩ := Finset.mem_powersetCard.mp hs
        have hsP : s ∈ (smallPrimes P₀).powerset := Finset.mem_powerset.mpr (hsT.trans hT_sub)
        exact (ite_eq_left ((hdvd_T s hsP).mpr hsT)).symm
    rw [heq, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  rw [hbonf_T, hrhs_T]
  by_cases hT : T = ∅
  · have hr : IsRough P₀ n := hrough_iff.mpr hT
    rw [ite_eq_left hr, hT, Finset.card_empty]
    have hsum0 : ∑ j ∈ Finset.range (2 * R + 1), ((-1 : ℝ) ^ j) * (Nat.choose 0 j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0; cases j with | zero => exact absurd rfl hj0 | succ k => simp [Nat.choose_zero_succ]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    rw [hsum0, sub_self]
    exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · have hnr : ¬ IsRough P₀ n := fun h => hT (hrough_iff.mp h)
    rw [ite_eq_right hnr, sub_zero]
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
    rw [alt_choose_sum T.card (2 * R) hTpos]
    have heven : (-1 : ℝ) ^ (2 * R) = 1 := by rw [pow_mul]; norm_num
    rw [heven, one_mul]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast Nat.choose_le_choose (2 * R) (Nat.sub_le T.card 1)

theorem sqfProd_le_pow {P₀ K : ℕ} (hP : 1 ≤ P₀) {s : Finset ℕ} (hs : s ∈ smoothSqf P₀ K) :
    sqfProd s ≤ P₀ ^ K := by
  obtain ⟨hsP, hsc⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hsP
  calc sqfProd s = ∏ p ∈ s, p := rfl
    _ ≤ ∏ _p ∈ s, P₀ := Finset.prod_le_prod fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub hp)).1).2.le
    _ = P₀ ^ s.card := Finset.prod_const P₀
    _ ≤ P₀ ^ K := Nat.pow_le_pow_right hP hsc

theorem card_smoothSqf_le (P₀ K : ℕ) (hP : 2 ≤ P₀) :
    (smoothSqf P₀ K).card ≤ (K + 1) * P₀ ^ K := by
  have hsub : smallPrimes P₀ ⊆ Finset.Ico 2 P₀ := Finset.filter_subset _ _
  have hcardP : (smallPrimes P₀).card ≤ P₀ :=
    (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have hunion : smoothSqf P₀ K = (Finset.range (K + 1)).biUnion (fun j => Finset.powersetCard j (smallPrimes P₀)) := by
    ext s; simp only [smoothSqf, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hs, hsc⟩; exact ⟨s.card, Nat.lt_succ_of_le hsc, hs, rfl⟩
    · rintro ⟨j, hj, hs, rfl⟩; exact ⟨hs, Nat.lt_succ_iff.mp hj⟩
  rw [hunion]
  calc ((Finset.range (K + 1)).biUnion (fun j => Finset.powersetCard j (smallPrimes P₀))).card
      ≤ ∑ j ∈ Finset.range (K + 1), (Finset.powersetCard j (smallPrimes P₀)).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (K + 1), Nat.choose (smallPrimes P₀).card j := by
        refine Finset.sum_congr rfl fun j _ => Finset.card_powersetCard j (smallPrimes P₀)
    _ ≤ ∑ _j ∈ Finset.range (K + 1), P₀ ^ K := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch : Nat.choose (smallPrimes P₀).card j ≤ (smallPrimes P₀).card ^ j := by
          clear hj hj_le hcardP hsub hunion
          induction j with
          | zero => simp
          | succ j ih =>
            have h1 : (j + 1) * Nat.choose (smallPrimes P₀).card (j + 1) ≤
                (smallPrimes P₀).card * Nat.choose (smallPrimes P₀).card j := by
              rcases eq_or_ne (smallPrimes P₀).card 0 with h0 | hpos
              · rw [h0, Nat.choose_zero_succ]; simp
              · have hmul := Nat.choose_succ_right_eq (smallPrimes P₀).card j
                have hle : (smallPrimes P₀).card - j ≤ (smallPrimes P₀).card := Nat.sub_le _ _
                nlinarith
            have h2 : Nat.choose (smallPrimes P₀).card (j + 1) ≤
                (smallPrimes P₀).card * Nat.choose (smallPrimes P₀).card j := by
              nlinarith
            calc Nat.choose (smallPrimes P₀).card (j + 1)
                ≤ (smallPrimes P₀).card * Nat.choose (smallPrimes P₀).card j := h2
              _ ≤ (smallPrimes P₀).card * (smallPrimes P₀).card ^ j := Nat.mul_le_mul_left _ ih
              _ = (smallPrimes P₀).card ^ (j + 1) := by rw [pow_succ']
        exact hch.trans ((Nat.pow_le_pow_left hcardP j).trans (Nat.pow_le_pow_right (by omega) hj_le))
    _ = (K + 1) * P₀ ^ K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Trivial harmonic bound on `∑_{s ∈ smoothSqfEq P₀ K} 1 / sqfProd s` by elementary induction on `K`. -/
theorem sum_smoothSqfEq_inv_le (P₀ K : ℕ) (hP : 2 ≤ P₀) :
    ∑ s ∈ smoothSqfEq P₀ K, (1 : ℝ) / (sqfProd s : ℝ) ≤
      (1 + Real.log (P₀ : ℝ)) ^ K / (Nat.factorial K : ℝ) := by
  have hharmP : ∑ p ∈ smallPrimes P₀, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (P₀ : ℝ) := by
    have hsub : smallPrimes P₀ ⊆ Finset.Icc 1 P₀ := fun p hp => by
      have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, hI.2.le⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (harmonic_sum_le_one_add_log (by omega : 1 ≤ P₀))
  have h1log_nn : 0 ≤ 1 + Real.log (P₀ : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₀) : (1 : ℝ) ≤ (P₀ : ℝ)); linarith
  induction K with
  | zero =>
    have heq : smoothSqfEq P₀ 0 = {∅} := by
      ext s; simp only [smoothSqfEq, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Finset.card_eq_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [heq, Finset.sum_singleton]; simp [sqfProd]
  | succ K ih =>
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((K + 1 : ℕ) : ℝ) * ∑ s ∈ smoothSqfEq P₀ (K + 1), (1 : ℝ) / (sqfProd s : ℝ) ≤
        (∑ p ∈ smallPrimes P₀, (1 : ℝ) / (p : ℝ)) * ∑ t ∈ smoothSqfEq P₀ K, (1 : ℝ) / (sqfProd t : ℝ) := by
      have hL : ((K + 1 : ℕ) : ℝ) * ∑ s ∈ smoothSqfEq P₀ (K + 1), (1 : ℝ) / (sqfProd s : ℝ) =
          ∑ s ∈ smoothSqfEq P₀ (K + 1), ∑ p ∈ s, (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (sqfProd (s.erase p) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsc : s.card = K + 1 := (Finset.mem_filter.mp hs).2
        have hterm : ∀ p ∈ s, (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (sqfProd (s.erase p) : ℝ)) =
            (1 : ℝ) / (sqfProd s : ℝ) := by
          intro p hp
          have hmul : p * sqfProd (s.erase p) = sqfProd s := Finset.mul_prod_erase s id hp
          rw [← hmul, Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hsc, nsmul_eq_mul]
      rw [hL, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sigma (f := fun x : Σ _ : Finset ℕ, ℕ => (1 : ℝ) / (x.2 : ℝ) * ((1 : ℝ) / (sqfProd (x.1.erase x.2) : ℝ))),
        ← Finset.sum_sigma (f := fun x : Σ _ : ℕ, Finset ℕ => (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (sqfProd x.2 : ℝ)))]
      -- Direct injective embedding `(s, p) ↦ (p, s.erase p)` into `smallPrimes P₀ × smoothSqfEq P₀ K`:
      have hinj : ∑ x ∈ (smoothSqfEq P₀ (K + 1)).sigma (fun s => s),
            (1 : ℝ) / (x.2 : ℝ) * ((1 : ℝ) / (sqfProd (x.1.erase x.2) : ℝ)) ≤
          ∑ y ∈ (smallPrimes P₀).sigma (fun _ => smoothSqfEq P₀ K),
            (1 : ℝ) / (y.1 : ℝ) * ((1 : ℝ) / (sqfProd y.2 : ℝ)) := by
        let g : (Σ _ : Finset ℕ, ℕ) → (Σ _ : ℕ, Finset ℕ) := fun x => ⟨x.2, x.1.erase x.2⟩
        have hmap : ∀ x ∈ (smoothSqfEq P₀ (K + 1)).sigma (fun s => s),
            g x ∈ (smallPrimes P₀).sigma (fun _ => smoothSqfEq P₀ K) := by
          rintro ⟨s, p⟩ hx
          obtain ⟨hs, hp⟩ := Finset.mem_sigma.mp hx
          obtain ⟨hsP, hsc⟩ := Finset.mem_filter.mp hs
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mp hsP hp, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_powerset.mpr ((Finset.erase_subset p s).trans (Finset.mem_powerset.mp hsP))
          · rw [Finset.card_erase_of_mem hp, hsc]; omega
        have hginj : Set.InjOn g ↑((smoothSqfEq P₀ (K + 1)).sigma (fun s => s)) := by
          rintro ⟨s₁, p₁⟩ hx₁ ⟨s₂, p₂⟩ hx₂ heq
          have hp₁ : p₁ ∈ s₁ := (Finset.mem_sigma.mp hx₁).2
          have hp₂ : p₂ ∈ s₂ := (Finset.mem_sigma.mp hx₂).2
          have h1 : p₁ = p₂ := congrArg Sigma.fst heq
          subst h1
          have h2 : s₁.erase p₁ = s₂.erase p₁ := by simpa [g] using heq
          have hs : s₁ = s₂ := by rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, h2]
          subst hs; rfl
        have hsum_img : ∑ x ∈ (smoothSqfEq P₀ (K + 1)).sigma (fun s => s),
              (1 : ℝ) / (x.2 : ℝ) * ((1 : ℝ) / (sqfProd (x.1.erase x.2) : ℝ)) =
            ∑ y ∈ ((smoothSqfEq P₀ (K + 1)).sigma (fun s => s)).image g,
              (1 : ℝ) / (y.1 : ℝ) * ((1 : ℝ) / (sqfProd y.2 : ℝ)) :=
          (Finset.sum_image (f := fun y : Σ _ : ℕ, Finset ℕ =>
            (1 : ℝ) / (y.1 : ℝ) * ((1 : ℝ) / (sqfProd y.2 : ℝ))) hginj).symm
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact hmap x hx
      exact hinj
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (K + 1) : ℝ))]
    have hfac : ((Nat.factorial (K + 1) : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) * (Nat.factorial K : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    have hih' : (Nat.factorial K : ℝ) * ∑ t ∈ smoothSqfEq P₀ K, (1 : ℝ) / (sqfProd t : ℝ) ≤
        (1 + Real.log (P₀ : ℝ)) ^ K := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial K : ℝ))).mp ih
    calc (∑ s ∈ smoothSqfEq P₀ (K + 1), (1 : ℝ) / (sqfProd s : ℝ)) * (((K + 1 : ℕ) : ℝ) * (Nat.factorial K : ℝ))
        = (Nat.factorial K : ℝ) * (((K + 1 : ℕ) : ℝ) * ∑ s ∈ smoothSqfEq P₀ (K + 1), (1 : ℝ) / (sqfProd s : ℝ)) := by ring
      _ ≤ (Nat.factorial K : ℝ) *
            ((∑ p ∈ smallPrimes P₀, (1 : ℝ) / (p : ℝ)) * ∑ t ∈ smoothSqfEq P₀ K, (1 : ℝ) / (sqfProd t : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ p ∈ smallPrimes P₀, (1 : ℝ) / (p : ℝ)) *
            ((Nat.factorial K : ℝ) * ∑ t ∈ smoothSqfEq P₀ K, (1 : ℝ) / (sqfProd t : ℝ)) := by ring
      _ ≤ (1 + Real.log (P₀ : ℝ)) * (1 + Real.log (P₀ : ℝ)) ^ K :=
          mul_le_mul hharmP hih' (by positivity) h1log_nn
      _ = (1 + Real.log (P₀ : ℝ)) ^ (K + 1) := by rw [pow_succ']

/-- Elementary Stirling lower bound: `(K / e)^K ≤ K!`. -/
theorem factorial_ge_pow_div_exp (K : ℕ) :
    ((K : ℝ) / Real.exp 1) ^ K ≤ (Nat.factorial K : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) (K + 1)
  have hsingle : (K : ℝ) ^ K / (Nat.factorial K : ℝ) ≤ ∑ i ∈ Finset.range (K + 1), (K : ℝ) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => (K : ℝ) ^ i / (Nat.factorial i : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self K))
  have hle : (K : ℝ) ^ K / (Nat.factorial K : ℝ) ≤ (Real.exp 1) ^ K := by
    have hexp : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
    linarith only [hsingle, hsum, hexp]
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (Real.exp 1) ^ K)]
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial K : ℝ))).mp hle
  linarith only [h1]

/-- Master Bonferroni parameter chooser: for any `B_P, E, δ > 0`, for all large `X` and
`2 ≤ P₀ ≤ (log X)^B_P`, there exists `R ≥ 1` such that `#(smoothSqf P₀ (2R)) ≤ X^δ`,
`∀ s ∈ smoothSqf P₀ (2R), sqfProd s ≤ X^δ`, and `∑_{s ∈ smoothSqfEq P₀ (2R)} 1/sqfProd s ≤ (log X)^(-E)`. -/
theorem exists_bonf_param (B_P E δ : ℝ) (hBP : 0 < B_P) (hE : 0 < E) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (X P₀ : ℕ), X₀ ≤ (X : ℝ) → 2 ≤ P₀ → (P₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P →
        ∃ R : ℕ, 1 ≤ R ∧
          ((smoothSqf P₀ (2 * R)).card : ℝ) ≤ (X : ℝ) ^ δ ∧
          (∀ s ∈ smoothSqf P₀ (2 * R), (sqfProd s : ℝ) ≤ (X : ℝ) ^ δ) ∧
          ∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ E := by
  let C_R : ℝ := 3 * B_P + 2 * E + 10
  have hCR_pos : 0 < C_R := by dsimp only [C_R]; positivity
  -- Asymptotically, `(2 C_R log log x + 3) * (1 + B_P log log x) ≤ δ log x`!
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp 20 ≤ x ∧
      (4 : ℝ) ≤ Real.log (Real.log x) ∧
      (2 * C_R * Real.log (Real.log x) + 4) * (1 + B_P * Real.log (Real.log x)) ≤ δ * Real.log x := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp 20 ≤ x := eventually_ge_atTop _
    have hll : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have h2 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ Real.log (Real.log x) := hll.eventually_ge_atTop 4
    have h3 : ∀ᶠ x : ℝ in atTop,
        (2 * C_R * Real.log (Real.log x) + 4) * (1 + B_P * Real.log (Real.log x)) ≤ δ * Real.log x := by
      have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto Real.tendsto_log_atTop
      have hbd := ho.bound (show 0 < δ / ((2 * C_R + 4) * (1 + B_P)) by positivity)
      filter_upwards [hbd, h2, eventually_ge_atTop (Real.exp 20)] with x hx hll4 hx20
      have hlogx : 20 ≤ Real.log x := by
        rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hlogx_pos : 0 < Real.log x := by linarith
      have hll_pos : 0 < Real.log (Real.log x) := by linarith
      simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hll_pos.le _),
        Real.rpow_one, Real.norm_of_nonneg hlogx_pos.le] at hx
      have hsq : (Real.log (Real.log x)) ^ (2 : ℝ) = (Real.log (Real.log x)) ^ 2 := by
        exact_mod_cast Real.rpow_natCast (Real.log (Real.log x)) 2
      rw [hsq] at hx
      have hpoly : (2 * C_R * Real.log (Real.log x) + 4) * (1 + B_P * Real.log (Real.log x)) ≤
          ((2 * C_R + 4) * (1 + B_P)) * (Real.log (Real.log x)) ^ 2 := by
        have h1' : 2 * C_R * Real.log (Real.log x) + 4 ≤ (2 * C_R + 4) * Real.log (Real.log x) := by nlinarith
        have h2' : 1 + B_P * Real.log (Real.log x) ≤ (1 + B_P) * Real.log (Real.log x) := by nlinarith
        calc _ ≤ ((2 * C_R + 4) * Real.log (Real.log x)) * ((1 + B_P) * Real.log (Real.log x)) :=
              mul_le_mul h1' h2' (by positivity) (by positivity)
          _ = ((2 * C_R + 4) * (1 + B_P)) * (Real.log (Real.log x)) ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ (2 * C_R + 4) * (1 + B_P) by positivity)
      have hsimp : (2 * C_R + 4) * (1 + B_P) * (δ / ((2 * C_R + 4) * (1 + B_P)) * Real.log x) = δ * Real.log x := by
        field_simp [show (2 * C_R + 4) * (1 + B_P) ≠ 0 by positivity]
      linarith only [hpoly, hmul, hsimp]
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 using ⟨hx1, hx2, hx3⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 20), le_max_right _ _, ?_⟩
  intro X P₀ hXX₀ hP2 hPle
  obtain ⟨hXe20, hll4, hprod_le⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hXX₀)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hXe20
  have hlogX_ge20 : 20 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hXe20
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  let R : ℕ := ⌈C_R * Real.log (Real.log (X : ℝ))⌉₊
  have hR_ge_real : C_R * Real.log (Real.log (X : ℝ)) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le_real : (R : ℝ) ≤ C_R * Real.log (Real.log (X : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hR1 : 1 ≤ R := by
    have hCR1 : 1 ≤ C_R := by dsimp only [C_R]; linarith
    have : (1 : ℝ) ≤ (R : ℝ) := by nlinarith only [hR_ge_real, hll4, hCR1]
    exact_mod_cast this
  have hlogP : Real.log (P₀ : ℝ) ≤ B_P * Real.log (Real.log (X : ℝ)) := by
    calc Real.log (P₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ B_P) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < P₀)) hPle
      _ = B_P * Real.log (Real.log (X : ℝ)) := Real.log_rpow hlogX_pos B_P
  have hcard_bd : ((smoothSqf P₀ (2 * R)).card : ℝ) ≤ (X : ℝ) ^ δ := by
    have hc1 : ((smoothSqf P₀ (2 * R)).card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) * (P₀ : ℝ) ^ (2 * R) := by
      exact_mod_cast card_smoothSqf_le P₀ (2 * R) hP2
    have hexp_bound : ((2 * R + 1 : ℕ) : ℝ) * (P₀ : ℝ) ^ (2 * R) ≤ Real.exp (δ * Real.log (X : ℝ)) := by
      have h2R1_le : ((2 * R + 1 : ℕ) : ℝ) ≤ Real.exp ((2 * R + 1 : ℕ) : ℝ) := by
        linarith [Real.add_one_le_exp ((2 * R + 1 : ℕ) : ℝ)]
      have hP_pow : (P₀ : ℝ) ^ (2 * R) = Real.exp ((2 * R : ℝ) * Real.log (P₀ : ℝ)) := by
        rw [show (2 * R : ℝ) * Real.log (P₀ : ℝ) = ((2 * R : ℕ) : ℝ) * Real.log (P₀ : ℝ) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < P₀))]
      rw [hP_pow]
      refine (mul_le_mul_of_nonneg_right h2R1_le (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h2R1' : ((2 * R + 1 : ℕ) : ℝ) ≤ 2 * C_R * Real.log (Real.log (X : ℝ)) + 4 := by
        push_cast; linarith only [hR_le_real]
      have h2R' : (2 * R : ℝ) ≤ 2 * C_R * Real.log (Real.log (X : ℝ)) + 4 := by linarith only [hR_le_real]
      have hlogP_nn : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₀))
      have hm1 : (2 * R : ℝ) * Real.log (P₀ : ℝ) ≤
          (2 * C_R * Real.log (Real.log (X : ℝ)) + 4) * (B_P * Real.log (Real.log (X : ℝ))) :=
        mul_le_mul h2R' hlogP hlogP_nn (by positivity)
      linarith only [h2R1', hm1, hprod_le]
    have hXδ : Real.exp (δ * Real.log (X : ℝ)) = (X : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hXpos, mul_comm]
    exact hc1.trans (hexp_bound.trans_eq hXδ)
  have hsqf_bd : ∀ s ∈ smoothSqf P₀ (2 * R), (sqfProd s : ℝ) ≤ (X : ℝ) ^ δ := by
    intro s hs
    have h1 : (sqfProd s : ℝ) ≤ (P₀ : ℝ) ^ (2 * R) := by exact_mod_cast sqfProd_le_pow (by omega : 1 ≤ P₀) hs
    have h2 : (P₀ : ℝ) ^ (2 * R) ≤ ((2 * R + 1 : ℕ) : ℝ) * (P₀ : ℝ) ^ (2 * R) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos _)
    have hXδ : Real.exp (δ * Real.log (X : ℝ)) = (X : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hXpos, mul_comm]
    have hP_pow : (P₀ : ℝ) ^ (2 * R) = Real.exp ((2 * R : ℝ) * Real.log (P₀ : ℝ)) := by
      rw [show (2 * R : ℝ) * Real.log (P₀ : ℝ) = ((2 * R : ℕ) : ℝ) * Real.log (P₀ : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < P₀))]
    refine h1.trans ?_
    rw [hP_pow, ← hXδ]
    refine Real.exp_le_exp.mpr ?_
    have h2R' : (2 * R : ℝ) ≤ 2 * C_R * Real.log (Real.log (X : ℝ)) + 4 := by linarith only [hR_le_real]
    have hlogP_nn : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₀))
    have hm1 : (2 * R : ℝ) * Real.log (P₀ : ℝ) ≤
        (2 * C_R * Real.log (Real.log (X : ℝ)) + 4) * (1 + B_P * Real.log (Real.log (X : ℝ))) :=
      mul_le_mul h2R' (by linarith only [hlogP]) hlogP_nn (by positivity)
    exact hm1.trans hprod_le
  have htail_bd : ∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ E := by
    have h1 := sum_smoothSqfEq_inv_le P₀ (2 * R) hP2
    have h2 := factorial_ge_pow_div_exp (2 * R)
    have hratio : Real.exp 1 * (1 + Real.log (P₀ : ℝ)) / ((2 * R : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * R : ℕ) : ℝ))]
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := by linarith
      have h1logP : 1 + Real.log (P₀ : ℝ) ≤ (B_P + 1) * Real.log (Real.log (X : ℝ)) := by
        nlinarith only [hlogP, hll4]
      have hl : Real.exp 1 * (1 + Real.log (P₀ : ℝ)) ≤ 3 * ((B_P + 1) * Real.log (Real.log (X : ℝ))) :=
        mul_le_mul he3 h1logP (by positivity) (by positivity)
      have h2R : (1 / 2 : ℝ) * ((2 * R : ℕ) : ℝ) = (R : ℝ) := by push_cast; ring
      rw [h2R]
      have hCR_ge : 3 * (B_P + 1) ≤ C_R := by dsimp only [C_R]; linarith
      nlinarith only [hl, hR_ge_real, hCR_ge, hll_pos]
    have hhalf_pow : (1 / 2 : ℝ) ^ (2 * R) ≤ 1 / (Real.log (X : ℝ)) ^ E := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hpow_exp : (1 / 2 : ℝ) ^ (2 * R) = Real.exp (-((2 * R : ℝ) * Real.log 2)) := by
        rw [Real.exp_neg, show (2 * R : ℝ) * Real.log 2 = ((2 * R : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
      have hrhs_exp : 1 / (Real.log (X : ℝ)) ^ E = Real.exp (-(E * Real.log (Real.log (X : ℝ)))) := by
        rw [Real.exp_neg, one_div, Real.rpow_def_of_pos hlogX_pos, mul_comm]
      rw [hpow_exp, hrhs_exp]
      refine Real.exp_le_exp.mpr ?_
      have h2R_lb : E ≤ (2 * R : ℝ) * Real.log 2 / Real.log (Real.log (X : ℝ)) := by
        rw [le_div_iff₀ (by linarith : 0 < Real.log (Real.log (X : ℝ)))]
        have h1' : (2 * E) * Real.log (Real.log (X : ℝ)) ≤ (R : ℝ) := by
          have : 2 * E ≤ C_R := by dsimp only [C_R]; linarith
          nlinarith only [hR_ge_real, this, hll4]
        nlinarith only [h1', hlog2]
      have hE_le := (le_div_iff₀ (by linarith : 0 < Real.log (Real.log (X : ℝ)))).mp h2R_lb
      linarith only [hE_le]
    calc ∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ)
        ≤ (1 + Real.log (P₀ : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) := h1
      _ ≤ (1 + Real.log (P₀ : ℝ)) ^ (2 * R) / (((2 * R : ℕ) : ℝ) / Real.exp 1) ^ (2 * R) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ = (Real.exp 1 * (1 + Real.log (P₀ : ℝ)) / ((2 * R : ℕ) : ℝ)) ^ (2 * R) := by
          rw [← div_pow]; congr 1; field_simp [show ((2 * R : ℕ) : ℝ) ≠ 0 by positivity, (Real.exp_pos 1).ne']
      _ ≤ (1 / 2 : ℝ) ^ (2 * R) := pow_le_pow_left₀ (by positivity) hratio (2 * R)
      _ ≤ 1 / (Real.log (X : ℝ)) ^ E := hhalf_pow
  exact ⟨R, hR1, hcard_bd, hsqf_bd, htail_bd⟩

/-! ### 4. Smooth–Möbius convolution identity & elementary Rankin tail bound -/

/-- Exact pointwise convolution identity `(1_{IsSmooth P₀} * μ)(n) = 1_{IsRough P₀}(n) * μ(n)`
for every `n ≥ 1`! -/
theorem isSmooth_conv_moebius_eq (P₀ n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ n.divisorsAntidiagonal, (if IsSmooth P₀ p.1 then (1 : ℤ) else 0) * (moebius p.2 : ℤ) =
      (if IsRough P₀ n then (1 : ℤ) else 0) * (moebius n : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  let u₀ : ℕ := ∏ p ∈ n.primeFactors.filter (· < P₀), p ^ (n.factorization p)
  let r₀ : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P₀), p ^ (n.factorization p)
  have hu₀r₀ : u₀ * r₀ = n := by
    have hprod := Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < P₀) (fun p => p ^ (n.factorization p))
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    exact hprod.trans hfac
  have hu₀_pos : 1 ≤ u₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hu₀r₀; exact hn0 hu₀r₀.symm
  have hr₀_pos : 1 ≤ r₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu₀r₀; exact hn0 hu₀r₀.symm
  have hpr_dvd_prod : ∀ {p : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}, p.Prime → p ∣ ∏ q ∈ S, f q → ∃ q ∈ S, p ∣ f q := by
    intro p S f hp
    induction S using Finset.induction_on with
    | empty => simp; intro hd; exact hp.ne_one hd
    | insert a t hat ih =>
      rw [Finset.prod_insert hat]
      intro hd
      rcases hp.dvd_mul.mp hd with ha | ht
      · exact ⟨a, Finset.mem_insert_self a t, ha⟩
      · obtain ⟨q, hqt, hq⟩ := ih ht
        exact ⟨q, Finset.mem_insert_of_mem hqt, hq⟩
  have hu₀_sm : IsSmooth P₀ u₀ := by
    refine ⟨hu₀_pos, fun p hp hpu => ?_⟩
    obtain ⟨q, hq, hpq⟩ := hpr_dvd_prod hp hpu
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq_lt : q < P₀ := (Finset.mem_filter.mp hq).2
    have hqp : p ∣ q := hp.dvd_of_dvd_pow hpq
    rcases (Nat.dvd_prime hq_pr).mp hqp with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact hq_lt
  have hr₀_rg : IsRough P₀ r₀ := by
    intro p hp hpr
    obtain ⟨q, hq, hpq⟩ := hpr_dvd_prod hp hpr
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq_ge : P₀ ≤ q := not_lt.mp (Finset.mem_filter.mp hq).2
    have hqp : p ∣ q := hp.dvd_of_dvd_pow hpq
    rcases (Nat.dvd_prime hq_pr).mp hqp with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact hq_ge
  have hcop_ur : Nat.Coprime u₀ r₀ := by
    refine Nat.coprime_of_dvd fun p hp hpu hpr => ?_
    have h1 := hu₀_sm.2 p hp hpu
    have h2 := hr₀_rg p hp hpr
    omega
  have hdvd_sm_iff : ∀ d : ℕ, (d ∣ n ∧ IsSmooth P₀ d) ↔ d ∣ u₀ := by
    intro d
    constructor
    · rintro ⟨hdn, hds⟩
      have hcop_dr : Nat.Coprime d r₀ := Nat.coprime_of_dvd fun p hp hpd hpr => by
        have h1 := hds.2 p hp hpd; have h2 := hr₀_rg p hp hpr; omega
      rw [← hu₀r₀] at hdn
      exact hcop_dr.dvd_of_dvd_mul_right hdn
    · intro hdu
      refine ⟨dvd_trans hdu (hu₀r₀ ▸ dvd_mul_right u₀ r₀),
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_dvd_iff] at hdu; omega),
        fun p hp hpd => hu₀_sm.2 p hp (dvd_trans hpd hdu)⟩
  have hL : ∑ p ∈ n.divisorsAntidiagonal, (if IsSmooth P₀ p.1 then (1 : ℤ) else 0) * (moebius p.2 : ℤ) =
      (moebius r₀ : ℤ) * ∑ d ∈ u₀.divisors, (moebius d : ℤ) := by
    rw [Finset.mul_sum]
    have h1 : ∑ p ∈ n.divisorsAntidiagonal, (if IsSmooth P₀ p.1 then (1 : ℤ) else 0) * (moebius p.2 : ℤ) =
        ∑ p ∈ n.divisorsAntidiagonal.filter (fun p => IsSmooth P₀ p.1), (moebius p.2 : ℤ) := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [h1]
    refine Finset.sum_bij (fun p _ => u₀ / p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpa, hsm⟩ := Finset.mem_filter.mp hp
      have hdvd_u : p.1 ∣ u₀ := (hdvd_sm_iff p.1).mp ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hpa).1.symm⟩, hsm⟩
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd_u, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hpa₁, hsm₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hpa₂, hsm₂⟩ := Finset.mem_filter.mp hp₂
      have hd₁ : p₁.1 ∣ u₀ := (hdvd_sm_iff p₁.1).mp ⟨⟨p₁.2, (Nat.mem_divisorsAntidiagonal.mp hpa₁).1.symm⟩, hsm₁⟩
      have hd₂ : p₂.1 ∣ u₀ := (hdvd_sm_iff p₂.1).mp ⟨⟨p₂.2, (Nat.mem_divisorsAntidiagonal.mp hpa₂).1.symm⟩, hsm₂⟩
      have hdiv_pos : 0 < u₀ / p₁.1 := Nat.div_pos (Nat.le_of_dvd hu₀_pos hd₁) hsm₁.1
      have hp1_eq : p₁.1 = p₂.1 := by
        have hm₁ := Nat.mul_div_cancel' hd₁
        have hm₂ := Nat.mul_div_cancel' hd₂
        rw [← heq] at hm₂
        exact Nat.eq_of_mul_eq_mul_right hdiv_pos (hm₁.trans hm₂.symm)
      have hp2_eq : p₁.2 = p₂.2 := by
        have hm₁ := (Nat.mem_divisorsAntidiagonal.mp hpa₁).1
        have hm₂ := (Nat.mem_divisorsAntidiagonal.mp hpa₂).1
        rw [← hp1_eq] at hm₂
        exact Nat.eq_of_mul_eq_mul_left hsm₁.1 (hm₁.trans hm₂.symm)
      exact Prod.ext hp1_eq hp2_eq
    · intro d hd
      obtain ⟨hdu, _⟩ := Nat.mem_divisors.mp hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      let d' := u₀ / d
      have hd'_dvd : d' ∣ u₀ := Nat.div_dvd_of_dvd hdu
      have hdd' : d' * d = u₀ := Nat.div_mul_cancel hdu
      have hmul : d' * (d * r₀) = n := by rw [← mul_assoc, hdd', hu₀r₀]
      refine ⟨(d', d * r₀), Finset.mem_filter.mpr
        ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hmul, hn0⟩, ((hdvd_sm_iff d').mpr hd'_dvd).2⟩, ?_⟩
      change u₀ / d' = d
      have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hu₀_pos hdu) hd_pos
      exact Nat.div_eq_of_eq_mul_left hd'_pos (by rw [mul_comm]; exact hdd'.symm)
    · intro p hp
      obtain ⟨hpa, hsm⟩ := Finset.mem_filter.mp hp
      have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hpa).1
      have hdvd_u : p.1 ∣ u₀ := (hdvd_sm_iff p.1).mp ⟨⟨p.2, hmul.symm⟩, hsm⟩
      have hp2_eq : p.2 = (u₀ / p.1) * r₀ := by
        have h1 : p.1 * ((u₀ / p.1) * r₀) = p.1 * p.2 := by
          rw [← mul_assoc, Nat.mul_div_cancel' hdvd_u, hu₀r₀, hmul]
        exact (Nat.eq_of_mul_eq_mul_left hsm.1 h1).symm
      have hcop_dr : Nat.Coprime (u₀ / p.1) r₀ := hcop_ur.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd_u)
      rw [hp2_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dr, mul_comm]
  rw [hL]
  by_cases hu1 : u₀ = 1
  · have hrn : r₀ = n := by rw [hu1, one_mul] at hu₀r₀; exact hu₀r₀
    have hr : IsRough P₀ n := hrn ▸ hr₀_rg
    rw [hu1, hrn, ite_eq_left hr, one_mul]; simp
  · have hnr : ¬ IsRough P₀ n := by
      intro hr
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
      have h1 := hu₀_sm.2 p hp hpu
      have h2 := hr p hp (dvd_trans hpu (hu₀r₀ ▸ dvd_mul_right u₀ r₀))
      omega
    rw [ite_eq_right hnr, zero_mul]
    have hsum0 : ∑ d ∈ u₀.divisors, (moebius d : ℤ) = 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hu1]
    rw [hsum0, mul_zero]

/-- Smoothness restricted to a finite set `S` of primes. -/
private def IsSmoothIn (S : Finset ℕ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S

/-- Elementary Euler-product upper bound for `∑_{u ≤ B, IsSmoothIn S u} u^(-s)` (`s > 0`). -/
private theorem sum_isSmoothIn_rpow_neg_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (B : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ u ∈ (Finset.Icc 1 B).filter (IsSmoothIn S), (u : ℝ) ^ (-s) ≤
      ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 B).filter (IsSmoothIn ∅) ⊆ {1} := by
      intro u hu
      obtain ⟨huI, hu1, hupr⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_singleton.mpr ?_
      by_contra hne
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hupr p hp hpu)
    calc ∑ u ∈ (Finset.Icc 1 B).filter (IsSmoothIn ∅), (u : ℝ) ^ (-s)
        ≤ ∑ u ∈ ({1} : Finset ℕ), (u : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p T hpT ih =>
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT_pr : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.one_lt
    have hr_lt1 : (p : ℝ) ^ (-s) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs)
    have hr_nn : 0 ≤ (p : ℝ) ^ (-s) := by positivity
    rw [Finset.prod_insert hpT]
    let M := Nat.log 2 B + 1
    let g : ℕ → ℕ × ℕ := fun u => (u.factorization p, u / p ^ (u.factorization p))
    have hmap : ∀ u ∈ (Finset.Icc 1 B).filter (IsSmoothIn (insert p T)),
        g u ∈ (Finset.range M) ×ˢ ((Finset.Icc 1 B).filter (IsSmoothIn T)) := by
      intro u hu
      obtain ⟨huI, hu1, hupr⟩ := Finset.mem_filter.mp hu
      have hu0 : u ≠ 0 := by omega
      have hpow_dvd : p ^ (u.factorization p) ∣ u := Nat.ordProj_dvd u p
      have hv_pos : 1 ≤ u / p ^ (u.factorization p) := Nat.div_pos (Nat.le_of_dvd hu1 hpow_dvd) (Nat.pow_pos hp_pr.pos)
      have hv_le : u / p ^ (u.factorization p) ≤ B := (Nat.div_le_self u _).trans (Finset.mem_Icc.mp huI).2
      have hk_lt : u.factorization p < M := by
        have h2k : 2 ^ (u.factorization p) ≤ B :=
          (Nat.pow_le_pow_left hp_pr.two_le _).trans ((Nat.le_of_dvd hu1 hpow_dvd).trans (Finset.mem_Icc.mp huI).2)
        have hlog := Nat.le_log_of_pow_le (by decide) h2k
        dsimp only [M]; omega
      have hv_sm : IsSmoothIn T (u / p ^ (u.factorization p)) := by
        refine ⟨hv_pos, fun q hq hqv => ?_⟩
        have hqu : q ∣ u := dvd_trans hqv (Nat.div_dvd_of_dvd hpow_dvd)
        rcases Finset.mem_insert.mp (hupr q hq hqu) with rfl | hqT
        · exfalso
          have hpow1 : q ^ (u.factorization q + 1) ∣ u := by
            rw [pow_succ]; conv_rhs => rw [← Nat.mul_div_cancel' hpow_dvd]
            exact Nat.mul_dvd_mul_left _ hqv
          have hle := (hp_pr.pow_dvd_iff_le_factorization hu0).mp hpow1
          omega
        · exact hqT
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩, hv_sm⟩⟩
    have hinj : Set.InjOn g ↑((Finset.Icc 1 B).filter (IsSmoothIn (insert p T))) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁.factorization p = u₂.factorization p := congrArg Prod.fst heq
      have h2 : u₁ / p ^ (u₁.factorization p) = u₂ / p ^ (u₂.factorization p) := congrArg Prod.snd heq
      calc u₁ = p ^ (u₁.factorization p) * (u₁ / p ^ (u₁.factorization p)) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd u₁ p)).symm
        _ = p ^ (u₂.factorization p) * (u₂ / p ^ (u₂.factorization p)) := by rw [h2, h1]
        _ = u₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd u₂ p)
    have hterm : ∀ u ∈ (Finset.Icc 1 B).filter (IsSmoothIn (insert p T)),
        (u : ℝ) ^ (-s) = ((p : ℝ) ^ (-s)) ^ (g u).1 * (((g u).2 : ℕ) : ℝ) ^ (-s) := by
      intro u hu
      have hmul : p ^ (g u).1 * (g u).2 = u := Nat.mul_div_cancel' (Nat.ordProj_dvd u p)
      conv_lhs => rw [← hmul]
      rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (p : ℝ) (g u).1, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((p : ℝ) ^ (-s)) (g u).1, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    have hgeom : ∑ k ∈ Finset.range M, ((p : ℝ) ^ (-s)) ^ k ≤ (1 - (p : ℝ) ^ (-s))⁻¹ := by
      rw [geom_sum_eq hr_lt1.ne, div_eq_mul_inv]
      have h1 : ((p : ℝ) ^ (-s)) ^ M - 1 = -(1 - ((p : ℝ) ^ (-s)) ^ M) := by ring
      have h2 : (p : ℝ) ^ (-s) - 1 = -(1 - (p : ℝ) ^ (-s)) := by ring
      rw [h1, h2, neg_mul_comm, neg_inv, neg_neg]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith [pow_nonneg hr_nn M])
    calc ∑ u ∈ (Finset.Icc 1 B).filter (IsSmoothIn (insert p T)), (u : ℝ) ^ (-s)
        = ∑ u ∈ (Finset.Icc 1 B).filter (IsSmoothIn (insert p T)),
            ((p : ℝ) ^ (-s)) ^ (g u).1 * (((g u).2 : ℕ) : ℝ) ^ (-s) := Finset.sum_congr rfl hterm
      _ = ∑ y ∈ ((Finset.Icc 1 B).filter (IsSmoothIn (insert p T))).image g,
            ((p : ℝ) ^ (-s)) ^ y.1 * ((y.2 : ℕ) : ℝ) ^ (-s) :=
          (Finset.sum_image (f := fun y : ℕ × ℕ => ((p : ℝ) ^ (-s)) ^ y.1 * ((y.2 : ℕ) : ℝ) ^ (-s)) hinj).symm
      _ ≤ ∑ y ∈ (Finset.range M) ×ˢ ((Finset.Icc 1 B).filter (IsSmoothIn T)),
            ((p : ℝ) ^ (-s)) ^ y.1 * ((y.2 : ℕ) : ℝ) ^ (-s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩; exact hmap u hu
      _ = (∑ k ∈ Finset.range M, ((p : ℝ) ^ (-s)) ^ k) *
            ∑ v ∈ (Finset.Icc 1 B).filter (IsSmoothIn T), (v : ℝ) ^ (-s) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (1 - (p : ℝ) ^ (-s))⁻¹ * ∏ q ∈ T, (1 - (q : ℝ) ^ (-s))⁻¹ :=
          mul_le_mul hgeom (ih hT_pr) (Finset.sum_nonneg fun _ _ => by positivity)
            (inv_nonneg.mpr (by linarith))

/-- Telescoping bound: `∑_{u ≤ B, IsSmooth P₀ u} 1 / u ≤ P₀`. -/
theorem sum_isSmooth_inv_le (P₀ B : ℕ) (hP : 2 ≤ P₀) :
    ∑ u ∈ (Finset.Icc 1 B).filter (IsSmooth P₀), (1 : ℝ) / (u : ℝ) ≤ (P₀ : ℝ) := by
  have hS_pr : ∀ p ∈ smallPrimes P₀, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have heq_set : (Finset.Icc 1 B).filter (IsSmooth P₀) = (Finset.Icc 1 B).filter (IsSmoothIn (smallPrimes P₀)) := by
    ext u; rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold IsSmooth IsSmoothIn smallPrimes
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hu1, hpr⟩; exact ⟨hu1, fun p hp hpu => ⟨⟨hp.two_le, hpr p hp hpu⟩, hp⟩⟩
    · rintro ⟨hu1, hpr⟩; exact ⟨hu1, fun p hp hpu => (hpr p hp hpu).1.2⟩
  have h1 := sum_isSmoothIn_rpow_neg_le (smallPrimes P₀) hS_pr B (s := 1) zero_lt_one
  have hL : ∑ u ∈ (Finset.Icc 1 B).filter (IsSmooth P₀), (1 : ℝ) / (u : ℝ) =
      ∑ u ∈ (Finset.Icc 1 B).filter (IsSmoothIn (smallPrimes P₀)), (u : ℝ) ^ (-(1 : ℝ)) := by
    rw [heq_set]
    refine Finset.sum_congr rfl fun u _ => by rw [Real.rpow_neg_one, one_div]
  rw [hL]
  refine h1.trans ?_
  have hfactor : ∀ p ∈ smallPrimes P₀, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    rw [Real.rpow_neg_one]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [Finset.prod_congr rfl hfactor]
  have hprod_le : ∏ p ∈ smallPrimes P₀, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ n ∈ Finset.Ico 2 P₀, ((n : ℝ) / ((n : ℝ) - 1)) := by
    rw [← Finset.prod_sdiff (Finset.filter_subset Nat.Prime (Finset.Ico 2 P₀))]
    have hge1 : 1 ≤ ∏ n ∈ Finset.Ico 2 P₀ \ smallPrimes P₀, ((n : ℝ) / ((n : ℝ) - 1)) := by
      have hall : ∀ n ∈ Finset.Ico 2 P₀ \ smallPrimes P₀, (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
        intro n hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hn).1).1
        rw [one_le_div (by linarith)]; linarith
      generalize Finset.Ico 2 P₀ \ smallPrimes P₀ = S at hall ⊢
      induction S using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat]
        exact one_le_mul_of_one_le_of_one_le (hall a (Finset.mem_insert_self a t))
          (ih fun n hn => hall n (Finset.mem_insert_of_mem hn))
    have hnn : 0 ≤ ∏ p ∈ smallPrimes P₀, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        exact div_nonneg (by linarith) (by linarith)
    exact le_mul_of_one_le_left hnn hge1
  have htele : ∀ K : ℕ, 2 ≤ K → ∏ n ∈ Finset.Ico 2 K, ((n : ℝ) / ((n : ℝ) - 1)) = ((K : ℝ) - 1) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp; norm_num
    | succ k hk ih =>
      have hIco : Finset.Ico 2 (k + 1) = insert k (Finset.Ico 2 k) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Ico 2 k := by simp
      rw [hIco, Finset.prod_insert hnot, ih]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; field_simp [show (k : ℝ) - 1 ≠ 0 by linarith]; ring
  calc ∏ p ∈ smallPrimes P₀, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ ∏ n ∈ Finset.Ico 2 P₀, ((n : ℝ) / ((n : ℝ) - 1)) := hprod_le
    _ = (P₀ : ℝ) - 1 := htele P₀ hP
    _ ≤ (P₀ : ℝ) := by linarith

/-- Elementary Rankin bound at `σ = 1 / (4 * log P₀)` (`P₀ ≥ 4`):
`∑_{u ≤ B, IsSmooth P₀ u} u^{-(1 - σ)} ≤ 3 * e^3 * P₀^3`. -/
theorem sum_isSmooth_rpow_neg_le (P₀ B : ℕ) (hP : 4 ≤ P₀) :
    let σ : ℝ := 1 / (4 * Real.log (P₀ : ℝ))
    ∑ u ∈ (Finset.Icc 1 B).filter (IsSmooth P₀), (u : ℝ) ^ (-(1 - σ)) ≤
      3 * Real.exp 3 * (P₀ : ℝ) ^ 3 := by
  intro σ
  have hlogP_gt1 : 1 < Real.log (P₀ : ℝ) := by
    have h4 : (Real.exp 1 : ℝ) < (P₀ : ℝ) := by
      have : (4 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP
      linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h4
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_le : σ ≤ 1 / 4 := by
    dsimp only [σ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs_pos : 0 < 1 - σ := by linarith
  have hS_pr : ∀ p ∈ smallPrimes P₀, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have heq_set : (Finset.Icc 1 B).filter (IsSmooth P₀) = (Finset.Icc 1 B).filter (IsSmoothIn (smallPrimes P₀)) := by
    ext u; rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold IsSmooth IsSmoothIn smallPrimes
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hu1, hpr⟩; exact ⟨hu1, fun p hp hpu => ⟨⟨hp.two_le, hpr p hp hpu⟩, hp⟩⟩
    · rintro ⟨hu1, hpr⟩; exact ⟨hu1, fun p hp hpu => (hpr p hp hpu).1.2⟩
  rw [heq_set]
  refine (sum_isSmoothIn_rpow_neg_le (smallPrimes P₀) hS_pr B hs_pos).trans ?_
  have hp_sig : ∀ p ∈ smallPrimes P₀, (p : ℝ) ^ σ ≤ 4 / 3 := by
    intro p hp
    have hp_le : (p : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.le
    have hP_sig : (P₀ : ℝ) ^ σ = Real.exp (1 / 4) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < P₀))]
      congr 1; dsimp only [σ]; field_simp [show Real.log (P₀ : ℝ) ≠ 0 by linarith]
    have he14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h43 : Real.exp 1 ≤ (4 / 3 : ℝ) ^ 4 := by
        have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
      by_contra hgt
      have hlt : (4 / 3 : ℝ) < Real.exp (1 / 4 : ℝ) := not_le.mp hgt
      have hlt4 : (4 / 3 : ℝ) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 := pow_lt_pow_left₀ hlt (by norm_num) (by decide)
      linarith
    exact (Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le hσ_pos.le).trans (hP_sig.le.trans he14)
  have h2_mem : 2 ∈ smallPrimes P₀ := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase _ _ h2_mem]
  have hfac2 : (1 - (2 : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 3 := by
    have h2s : (2 : ℝ) ^ (-(1 - σ)) ≤ 2 / 3 := by
      have hrew : (2 : ℝ) ^ (-(1 - σ)) = (2 : ℝ) ^ σ / 2 := by
        rw [show -(1 - σ) = σ + (-1 : ℝ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg_one, div_eq_mul_inv]
      rw [hrew]; linarith [hp_sig 2 h2_mem]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv_exp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    intro x hx0 hx12
    rw [inv_le_comm₀ (by linarith) (Real.exp_pos _)]
    have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    have h1x : 0 ≤ 1 - x := by linarith
    have hm := mul_le_mul_of_nonneg_left hexp h1x
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [hprod, hm]
  have hodd_prod : ∏ p ∈ (smallPrimes P₀).erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤
      Real.exp 3 * (P₀ : ℝ) ^ 3 := by
    have hterm : ∀ p ∈ (smallPrimes P₀).erase 2,
        (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ Real.exp ((8 / 3 : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
      intro p hp
      have hp_mem : p ∈ smallPrimes P₀ := Finset.mem_of_mem_erase hp
      have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp_mem).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have h2 := hp_pr.two_le; exact_mod_cast (show 3 ≤ p by omega)
      have hps : (p : ℝ) ^ (-(1 - σ)) = (p : ℝ) ^ σ / (p : ℝ) := by
        rw [show -(1 - σ) = σ + (-1 : ℝ) by ring, Real.rpow_add (by linarith), Real.rpow_neg_one, div_eq_mul_inv]
      have hx_le : (p : ℝ) ^ (-(1 - σ)) ≤ (4 / 3 : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
        rw [hps, div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right (hp_sig p hp_mem) (by positivity)
      have hx_half : (p : ℝ) ^ (-(1 - σ)) ≤ 1 / 2 := by
        have h13 : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
        linarith [mul_le_mul_of_nonneg_left h13 (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact (hinv_exp _ (by positivity) hx_half).trans (Real.exp_le_exp.mpr (by linarith))
    have hharm : ∑ p ∈ (smallPrimes P₀).erase 2, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (P₀ : ℝ) := by
      have hsub : (smallPrimes P₀).erase 2 ⊆ Finset.Icc 1 P₀ := fun p hp => by
        have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
        exact Finset.mem_Icc.mpr ⟨by omega, hI.2.le⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (harmonic_sum_le_one_add_log (by omega : 1 ≤ P₀))
    have hprod_le_real : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
        (∀ p ∈ S, 0 ≤ f p) → (∀ p ∈ S, f p ≤ g p) → ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p := by
      intro S f g
      induction S using Finset.induction_on with
      | empty => intros; simp
      | insert a t hat ih =>
        intro hf hfg
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
          (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp)) (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp))
          ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
    calc ∏ p ∈ (smallPrimes P₀).erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹
        ≤ ∏ p ∈ (smallPrimes P₀).erase 2, Real.exp ((8 / 3 : ℝ) * ((1 : ℝ) / (p : ℝ))) :=
          hprod_le_real _ _ _ (fun p hp => by
            have hp_mem := Finset.mem_of_mem_erase hp
            have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.one_lt
            have hlt : (p : ℝ) ^ (-(1 - σ)) < 1 := by
              rw [Real.rpow_neg (by positivity)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs_pos)
            exact inv_nonneg.mpr (by linarith)) hterm
      _ = Real.exp (∑ p ∈ (smallPrimes P₀).erase 2, (8 / 3 : ℝ) * ((1 : ℝ) / (p : ℝ))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (3 * (1 + Real.log (P₀ : ℝ))) := by
          rw [← Finset.mul_sum]; refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ ∑ p ∈ (smallPrimes P₀).erase 2, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          linarith only [hharm, hnn, hlogP_gt1]
      _ = Real.exp 3 * (P₀ : ℝ) ^ 3 := by
          rw [show 3 * (1 + Real.log (P₀ : ℝ)) = 3 + (3 : ℕ) * Real.log (P₀ : ℝ) by push_cast; ring,
            Real.exp_add, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < P₀))]
  have hprod_nn : 0 ≤ ∏ p ∈ (smallPrimes P₀).erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ :=
    Finset.prod_nonneg fun p hp => by
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.one_lt
      have hlt : (p : ℝ) ^ (-(1 - σ)) < 1 := by
        rw [Real.rpow_neg (by positivity)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs_pos)
      exact inv_nonneg.mpr (by linarith)
  calc (1 - (2 : ℝ) ^ (-(1 - σ)))⁻¹ * ∏ p ∈ (smallPrimes P₀).erase 2, (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹
      ≤ 3 * (Real.exp 3 * (P₀ : ℝ) ^ 3) := mul_le_mul hfac2 hodd_prod hprod_nn (by norm_num)
    _ = 3 * Real.exp 3 * (P₀ : ℝ) ^ 3 := by ring

end
end Bfi47
