import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart008
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart010
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart014
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart015

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWTailBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wUniformCutoff (M Z : ℝ) (q r : ℕ) : ℕ :=
  ⌈(q.lcm r : ℝ) / M * Z⌉₊

theorem wUniformCutoff_scale {M : ℝ} (hM : 0 < M) (Z : ℝ)
    {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    Z ≤ (M / (q.lcm r : ℝ)) * wUniformCutoff M Z q r := by
  have hl : (0 : ℝ) < q.lcm r :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr))
  calc
    Z = (M / (q.lcm r : ℝ)) * ((q.lcm r : ℝ) / M * Z) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (div_pos hM hl).le

theorem sum_wMaskedTuples_abs_coefficient_le
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    (∑ t ∈ wMaskedTuples N Q a P, |wTupleCoefficient β c t|) ≤
      (∑ q ∈ Q, |c q|) ^ 2 * (∑ n ∈ N, |β n|) ^ 2 := by
  calc
    _ ≤ ∑ t ∈ (Q ×ˢ Q) ×ˢ (N ×ˢ N), |wTupleCoefficient β c t| := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        have hs := (mem_filter.mp (mem_filter.mp ht).1).1
        simp only [mem_product] at hs ⊢
        exact ⟨⟨(mem_filter.mp hs.1.1).1, (mem_filter.mp hs.1.2).1⟩, hs.2⟩
      · intro t _ _
        exact abs_nonneg _
    _ = _ := by
      simp only [wTupleCoefficient, abs_mul, sum_product, ← sum_mul, ← mul_sum]
      ring

theorem wMaskedTailEnvelope_uniformCutoff_le
    (l : ℕ) {M Z : ℝ} (hM : 0 < M) (hZ : 0 < Z)
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    wMaskedTailEnvelope l M (wUniformCutoff M Z) N Q β c a P ≤
      ((∑ q ∈ Q, |c q|) ^ 2 * (∑ n ∈ N, |β n|) ^ 2) / Z ^ l := by
  calc
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P, |wTupleCoefficient β c t| / Z ^ l := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hq, hr, _, _⟩ := wMaskedTuples_spec ht
      have hb := wUniformCutoff_scale hM Z (hQ _ hq) (hQ _ hr)
      apply div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hZ l)
      exact pow_le_pow_left₀ hZ.le (by linarith) l
    _ = (∑ t ∈ wMaskedTuples N Q a P, |wTupleCoefficient β c t|) / Z ^ l :=
      (sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right
      (sum_wMaskedTuples_abs_coefficient_le N Q β c a P) (pow_pos hZ l).le

theorem wMaskedTail_uniformCutoff_fouvryTau (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M Z : ℝ, 0 < M → 0 < Z →
      ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → ∀ T L : ℝ, 1 ≤ T → 1 ≤ L →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) → ∀ a : ℤ,
      ∀ P : WOriginalTuple → Prop,
      |wMaskedTail M (wUniformCutoff M Z) N Q β c a P| ≤
        C * ((L * (1 + Real.log L) ^ (j - 1)) ^ 2 *
          (T * (1 + Real.log T) ^ (k - 1)) ^ 2) / Z ^ l := by
  obtain ⟨C, hC, hb⟩ := wMaskedTail_uniform l
  refine ⟨C, hC, fun M Z hM hZ k j hk hj T L hT hL N Q hN hQ β c hβ hc a P ↦ ?_⟩
  have hQ0 : ∀ q ∈ Q, q ≠ 0 := fun q hq ↦ (mem_Ioc.mp (hQ hq)).1.ne'
  calc
    _ ≤ C * wMaskedTailEnvelope l M (wUniformCutoff M Z) N Q β c a P :=
      hb M hM _ N Q β c a P hQ0
    _ ≤ C * (((∑ q ∈ Q, |c q|) ^ 2 * (∑ n ∈ N, |β n|) ^ 2) / Z ^ l) :=
      mul_le_mul_of_nonneg_left
        (wMaskedTailEnvelope_uniformCutoff_le l hM hZ N Q β c a P hQ0) hC.le
    _ ≤ C * (((L * (1 + Real.log L) ^ (j - 1)) ^ 2 *
        (T * (1 + Real.log T) ^ (k - 1)) ^ 2) / Z ^ l) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply div_le_div_of_nonneg_right _ (pow_pos hZ l).le
      exact mul_le_mul
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _))
          (sum_abs_le_fouvryTau_mean hj hL Q hQ c hc) 2)
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _))
          (sum_abs_le_fouvryTau_mean hk hT N hN β hβ) 2)
        (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosPrimeWeil

noncomputable section

open Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable (p : ℕ) [Fact p.Prime]

theorem harcosReciprocalRoots_norm_le (hp2 : p ≠ 2) (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (m : ZMod p) (hm : m ≠ 0) :
    ‖harcosReciprocalRootPlus (m * a) (m * b)‖ ≤ Real.sqrt (p : ℝ) ∧
      ‖harcosReciprocalRootMinus (m * a) (m * b)‖ ≤ Real.sqrt (p : ℝ) := by
  let s := (univ : Finset (ZMod p)).erase 0 ×ˢ (univ : Finset Bool)
  let z : ZMod p × Bool → ℂ := fun i =>
    if i.2 then harcosReciprocalRootPlus (i.1 * a) (i.1 * b)
      else harcosReciprocalRootMinus (i.1 * a) (i.1 * b)
  have hsum (n : ℕ) (hn : 4 ≤ n) :
      (∑ i ∈ s, z i ^ n) =
        -(∑ k ∈ (univ : Finset (ZMod p)).erase 0,
          harcosExtensionKloosterman p a b k n) := by
    simp only [s, z, sum_product, Fintype.sum_bool, Bool.false_eq_true,
      ite_false, ite_true]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [harcosExtensionKloosterman_eq_reciprocalRoots p a b k ha
      (mem_erase.mp hk).1 n (by omega), neg_neg]
  have hg : ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ s, z i ^ n‖ ≤ (16 * (p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [hsum n hn, norm_neg]
    exact harcosExtensionKloosterman_total_growth p hp2 a b ha hb n hn
  have hz := harcos_norm_le_of_finset_power_sum_bound s z
    (Real.sqrt_pos.mpr (show (0 : ℝ) < p by
      exact_mod_cast (Fact.out : p.Prime).pos)) hg
  exact ⟨hz (m, true) (by simp [s, hm]), hz (m, false) (by simp [s, hm])⟩

theorem harcosReciprocalRoots_norm_eq (hp2 : p ≠ 2) (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖harcosReciprocalRootPlus a b‖ = Real.sqrt (p : ℝ) ∧
      ‖harcosReciprocalRootMinus a b‖ = Real.sqrt (p : ℝ) := by
  have hle := harcosReciprocalRoots_norm_le p hp2 a b ha hb 1 one_ne_zero
  simp only [one_mul] at hle
  have hprod := congrArg norm (harcosReciprocalRoots_mul_prime a b ha hb)
  rw [norm_mul, Complex.norm_natCast] at hprod
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hpos : 0 < Real.sqrt (p : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hl := mul_le_mul_of_nonneg_left hle.2
    (norm_nonneg (harcosReciprocalRootPlus a b))
  have hr := mul_le_mul_of_nonneg_right hle.1
    (norm_nonneg (harcosReciprocalRootMinus a b))
  constructor <;> nlinarith [hle.1, hle.2]

theorem completeKloosterman_odd_prime_weil (hp2 : p ≠ 2)
    (a : ZMod p) (d : ℤ) (ha : a ≠ 0) (hd : (d : ZMod p) ≠ 0) :
    ‖completeKloosterman p a d‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hs : harcosReciprocalRootPlus a (d : ZMod p) +
      harcosReciprocalRootMinus a (d : ZMod p) = -completeKloosterman p a d := by
    rw [harcosReciprocalRoots_add, harcosCoefficient_one]
  have hn := harcosReciprocalRoots_norm_eq p hp2 a (d : ZMod p) ha hd
  calc
    ‖completeKloosterman p a d‖ =
        ‖harcosReciprocalRootPlus a (d : ZMod p) +
          harcosReciprocalRootMinus a (d : ZMod p)‖ := by rw [hs, norm_neg]
    _ ≤ ‖harcosReciprocalRootPlus a (d : ZMod p)‖ +
        ‖harcosReciprocalRootMinus a (d : ZMod p)‖ := norm_add_le _ _
    _ = _ := by rw [hn.1, hn.2]; ring

theorem completeKloosterman_prime_primitive_weil (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman p (a : ZMod p) d‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hone : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  by_cases hp2 : p = 2
  · subst p
    rw [completeKloosterman_eq_sum_units]
    calc
      _ ≤ ∑ u : (ZMod 2)ˣ, ‖ZMod.stdAddChar
        ((a : ZMod 2) * (u : ZMod 2) + (d : ZMod 2) * (↑u⁻¹ : ZMod 2))‖ :=
          norm_sum_le _ _
      _ = 1 := by simp only [stdAddChar_norm, sum_const, card_univ,
        ZMod.card_units, nsmul_eq_mul]; norm_num
      _ ≤ _ := by linarith
  by_cases ha : (a : ZMod p) = 0
  · have hd : ¬ (p : ℤ) ∣ d :=
      hprimitive.resolve_left (not_not.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha))
    rw [ha, completeKloosterman_prime_zero_left p d hd, norm_neg, norm_one]
    linarith
  by_cases hd : (d : ZMod p) = 0
  · have he : completeKloosterman p (a : ZMod p) d =
        completeKloosterman p (a : ZMod p) 0 := by
      simp only [completeKloosterman_eq, hd, Int.cast_zero]
    rw [he, completeKloosterman_prime_zero_frequency p _ ha, norm_neg, norm_one]
    linarith
  exact completeKloosterman_odd_prime_weil p hp2 (a : ZMod p) d ha hd

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePower

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem oddPrimePower_modulus_congr (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl

private theorem wu1569_oddPrimePower_unit_frequencies_sqrt (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 2 ≤ k) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hrpos : 1 ≤ r := by omega
    subst k
    rw [oddPrimePower_modulus_congr _ _ (pow_add p r r) a d]
    have hs : Real.sqrt (((p ^ r * p ^ r : ℕ) : ℝ)) = (p : ℝ) ^ r := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
    rw [pow_add, hs]
    exact completeKloosterman_odd_even_power_norm_le p r hp2 hrpos a d ha hd
  · have hrpos : 1 ≤ r := by omega
    subst k
    have hq : p ^ (2 * r + 1) = p * (p ^ r * p ^ r) := by
      rw [pow_succ, mul_comm 2 r, pow_mul, pow_two]
      ring
    rw [oddPrimePower_modulus_congr _ _ hq a d]
    have hs : Real.sqrt (((p * (p ^ r * p ^ r) : ℕ) : ℝ)) =
        (p : ℝ) ^ r * Real.sqrt (p : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p),
        Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
      ring
    rw [hq, hs]
    simpa only [mul_assoc] using
      completeKloosterman_odd_odd_power_norm_le p r hp2 hrpos a d ha hd

theorem completeKloosterman_odd_prime_power_primitive_sqrt (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  by_cases hk1 : k = 1
  · subst k
    rw [oddPrimePower_modulus_congr _ _ (pow_one p) a d]
    simpa only [pow_one] using completeKloosterman_prime_primitive_weil p a d hprimitive
  have hk2 : 2 ≤ k := by omega
  have hq : p ^ k = p * p ^ ((k - 2) + 1) := by
    rw [← pow_succ']
    congr 1
    omega
  by_cases ha : (p : ℤ) ∣ a
  · have hd := hprimitive.resolve_left (not_not.mpr ha)
    rw [oddPrimePower_modulus_congr _ _ hq a d,
      completeKloosterman_prime_power_vanish_left p (k - 2) a d ha hd, norm_zero]
    positivity
  by_cases hd : (p : ℤ) ∣ d
  · rw [oddPrimePower_modulus_congr _ _ hq a d,
      completeKloosterman_prime_power_vanish p (k - 2) a d ha hd, norm_zero]
    positivity
  exact wu1569_oddPrimePower_unit_frequencies_sqrt p k hp2 hk2 a d ha hd

theorem completeKloosterman_odd_prime_power_primitive_weil (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  rcases k with _ | k
  · rw [oddPrimePower_modulus_congr _ _ (pow_zero p) a d,
      completeKloosterman_modulus_one, norm_one]
    norm_num
  · refine (completeKloosterman_odd_prime_power_primitive_sqrt p (k + 1) hp2
      (by omega) a d hprimitive).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ k + 1 + 1 by omega))
      (Real.sqrt_nonneg _)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem completeKloosterman_prime_power_primitive_weil (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ) := by
  by_cases hp : p = 2
  · subst p
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      completeKloosterman_two_power_primitive_weil k a d hprimitive
  · exact completeKloosterman_odd_prime_power_primitive_weil p k hp a d hprimitive

theorem completeKloosterman_weil_zmod (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  exact completeKloosterman_weil_zmod_of_primitive_prime_power
    (fun p k _ a d ↦ completeKloosterman_prime_power_primitive_weil p k a d) q m d

theorem reciprocalInterval_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (X Y : ℝ),
      X ≤ Y → Y - X ≤ q →
      ‖reciprocalInterval q d X Y‖ ≤
        C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  exact reciprocalInterval_weil_to_fouvry
    (fun q _ m d ↦ completeKloosterman_weil_zmod q m d) hε

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility

open scoped Classical

def LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L

noncomputable def lowerWeight (M : ℕ) (L : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n : ℝ) < L ∧
      LowerAdmissibleSet L n.primeFactors then (-1 : ℝ) ^ n.primeFactors.card else 0,
    by simp⟩

@[simp]
theorem lowerWeight_apply (M n : ℕ) (L : ℝ) :
    lowerWeight M L n =
      if n ∈ M.divisors ∧ (n : ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors
      then (-1 : ℝ) ^ n.primeFactors.card else 0 := rfl

theorem lowerWeight_eq_producer (M : ℕ) (L : ℝ) :
    (lowerWeight M L : ℕ → ℝ) = LinearSieve.lowerRosserWeight M ⌈L⌉₊ := by
  funext n
  simp only [lowerWeight_apply, LinearSieve.lowerRosserWeight,
    LinearSieve.LowerRosserAdmissible, LinearSieve.LowerRosserAdmissibleSet,
    LowerAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]

theorem lowerWeight_active {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n : ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors := by
  by_contra hn
  rw [lowerWeight_apply, ite_eq_right hn] at h
  exact h rfl

theorem lowerWeight_boundedOne (M : ℕ) (L : ℝ) : BoundedOne (lowerWeight M L) := by
  intro n
  rw [lowerWeight_apply]
  split <;> simp

theorem lowerWeight_lt_level {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) :
    (n : ℝ) < L :=
  (lowerWeight_active h).2.1

theorem lowerWeight_supportedAt (M : ℕ) (L : ℝ) :
    SupportedAt (lowerWeight M L) L :=
  fun _ hn => (lowerWeight_lt_level hn).le

theorem lowerWeight_dvd {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) : n ∣ M :=
  (Nat.mem_divisors.mp (lowerWeight_active h).1).1

theorem lowerWeight_squarefree {M n : ℕ} {L : ℝ}
    (hM : Squarefree M) (h : lowerWeight M L n ≠ 0) : Squarefree n :=
  Squarefree.squarefree_of_dvd (lowerWeight_dvd h) hM

@[simp]
theorem lowerWeight_one {M : ℕ} {L : ℝ} (hM : M ≠ 0) (hL : 1 < L) :
    lowerWeight M L 1 = 1 := by
  simp [lowerWeight_apply, Nat.mem_divisors, hM, hL, LowerAdmissibleSet]

theorem lowerWeight_primeSupported (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p ∈ B, p.Prime) :
    PrimeSupported B (lowerWeight (B.prod id) L) := by
  intro n hn
  have hprod : B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub := Nat.primeFactors_mono (lowerWeight_dvd hn) hprod
  simpa only [id_eq, Nat.primeFactors_prod hB] using hsub

theorem primeProduct_squarefree (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) : Squarefree (B.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hB p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hB p hp) (hB q hq)).mpr hpq)

noncomputable def lowerSmallWeight (P : Finset ℕ) (D ε : ℝ) : ArithmeticFunction ℝ :=
  lowerWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)

theorem smallPrimes_prime (P : Finset ℕ) (D ε : ℝ) :
    ∀ p ∈ geometricSmallPrimes P D ε, p.Prime :=
  fun _ hp => (Finset.mem_filter.mp hp).2.1

theorem lowerSmallWeight_boundedOne (P : Finset ℕ) (D ε : ℝ) :
    BoundedOne (lowerSmallWeight P D ε) :=
  lowerWeight_boundedOne _ _

theorem lowerSmallWeight_primeSupported (P : Finset ℕ) (D ε : ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (lowerSmallWeight P D ε) :=
  lowerWeight_primeSupported _ _ (smallPrimes_prime P D ε)

theorem lowerSmallWeight_supportedAt (P : Finset ℕ) (D ε : ℝ) :
    SupportedAt (lowerSmallWeight P D ε) (D ^ ε) :=
  lowerWeight_supportedAt _ _

theorem lowerSmallWeight_squarefree {P : Finset ℕ} {D ε : ℝ} {n : ℕ}
    (hn : lowerSmallWeight P D ε n ≠ 0) : Squarefree n :=
  lowerWeight_squarefree
    (primeProduct_squarefree _ (smallPrimes_prime P D ε)) hn

@[simp]
theorem lowerSmallWeight_one (P : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) : lowerSmallWeight P D ε 1 = 1 := by
  apply lowerWeight_one
  · exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => (smallPrimes_prime P D ε p hp).ne_zero)
  · exact Real.one_lt_rpow (by linarith) hε

theorem smallPrime_lt_level (P : Finset ℕ) {D ε : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {p : ℕ}
    (hp : p ∈ geometricSmallPrimes P D ε) : (p : ℝ) < D ^ ε := by
  apply lt_of_lt_of_le (Finset.mem_filter.mp hp).2.2
  exact Real.rpow_le_rpow_of_exponent_le hD (by nlinarith)

noncomputable def lowerBoxTerm (P : Finset ℕ) (D ε : ℝ)
    (input : List ℕ) : ArithmeticFunction ℝ :=
  geometricBoxTerm P D ε (ε ^ 9) input (lowerSmallWeight P D ε)

theorem iwaniec_lowerBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input) :
    WellFactorable (lowerBoxTerm P D ε input) (D ^ (1 + ε + ε ^ 9)) :=
  iwaniec_boxTerm_wellFactorable P input (lowerSmallWeight P D ε)
    hD hε hεsmall hadm (lowerSmallWeight_primeSupported P D ε)
    (lowerSmallWeight_boundedOne P D ε) (lowerSmallWeight_supportedAt P D ε)

noncomputable def setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
  if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
    if Even s.card then 1 else -1
  else 0

theorem admissible_insert_min_of_even
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerAdmissibleSet L s)
    (heven : Even s.card) : LowerAdmissibleSet L (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r => q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr => by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h => hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r => p ≤ r) =
        s.filter (fun r => p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

theorem admissible_of_insert_min
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerAdmissibleSet L (insert q s)) :
    LowerAdmissibleSet L s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r => p ≤ r) =
      s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

theorem prod_insert_min_lt_of_even
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqL : (q : ℝ) < L) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerAdmissibleSet L s) (heven : Even s.card) :
    (((insert q s).prod id : ℕ) : ℝ) < L := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqL
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr => Finset.min'_le s r hr
    have hfilter : s.filter (fun r => p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    have hqp2real : (q : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hqp2
    rw [Finset.prod_insert hqs, Nat.cast_mul]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_right hqp2real (Nat.cast_nonneg (s.prod id))) htest

theorem sum_powerset_insert_pairs (f : Finset ℕ → ℝ)
    {q : ℕ} {T : Finset ℕ} (hqT : q ∉ T) :
    ∑ s ∈ (insert q T).powerset, f s =
      ∑ s ∈ T.powerset, (f s + f (insert q s)) := by
  rw [Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]

theorem sum_divisors_eq_sum_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

theorem lowerWeight_prod_eq_setWeight {M : ℕ} {L : ℝ}
    (hM : Squarefree M) {s : Finset ℕ} (hsub : s ⊆ M.primeFactors) :
    lowerWeight M L (s.prod id) = setWeight L s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ M.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hM.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hM]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s M.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [lowerWeight_apply, hpf]
  simp only [hdiv, true_and, neg_one_pow_eq_ite, setWeight]

theorem lowerWeight_divisor_sum {M n : ℕ} {L : ℝ}
    (hM : Squarefree M) (hL : ∀ p ∈ M.primeFactors, (p : ℝ) < L) (hn : n ∣ M) :
    ∑ d ∈ n.divisors, lowerWeight M L d ≤ if n = 1 then 1 else 0 := by
  simp_rw [lowerWeight_eq_producer]
  exact LinearSieve.lowerRosserWeight_divisor_sum
    (LinearSieve.lowerRosserWeight_certificate hM hM.ne_zero
      (fun p hp => Nat.lt_ceil.mpr (hL p hp))) hn

theorem lowerSmallWeight_divisor_sum (P : Finset ℕ) {D ε : ℝ} {n : ℕ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hn : n ∣ (geometricSmallPrimes P D ε).prod id) :
    ∑ d ∈ n.divisors, lowerSmallWeight P D ε d ≤ if n = 1 then 1 else 0 := by
  apply lowerWeight_divisor_sum
    (primeProduct_squarefree _ (smallPrimes_prime P D ε)) _ hn
  intro p hp
  have hmem : p ∈ geometricSmallPrimes P D ε := by
    simpa only [id_eq, Nat.primeFactors_prod (smallPrimes_prime P D ε)] using hp
  exact smallPrime_lt_level P hD hε hε1 hmem

def UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L

noncomputable def upperWeight (M : ℕ) (L : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n : ℝ) < L ∧
      UpperAdmissibleSet L n.primeFactors then (-1 : ℝ) ^ n.primeFactors.card else 0,
    by simp⟩

@[simp]
theorem upperWeight_apply (M n : ℕ) (L : ℝ) :
    upperWeight M L n =
      if n ∈ M.divisors ∧ (n : ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors
      then (-1 : ℝ) ^ n.primeFactors.card else 0 := rfl

theorem upperWeight_eq_producer (M : ℕ) (L : ℝ) :
    (upperWeight M L : ℕ → ℝ) = LinearSieve.upperRosserWeight M ⌈L⌉₊ := by
  funext n
  simp only [upperWeight_apply, LinearSieve.upperRosserWeight,
    LinearSieve.UpperRosserAdmissible, LinearSieve.UpperRosserAdmissibleSet,
    UpperAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]

theorem upperWeight_active {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n : ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors := by
  by_contra hn
  rw [upperWeight_apply, ite_eq_right hn] at h
  exact h rfl

theorem upperWeight_boundedOne (M : ℕ) (L : ℝ) : BoundedOne (upperWeight M L) := by
  intro n
  rw [upperWeight_apply]
  split <;> simp

theorem upperWeight_lt_level {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) :
    (n : ℝ) < L :=
  (upperWeight_active h).2.1

theorem upperWeight_supportedAt (M : ℕ) (L : ℝ) :
    SupportedAt (upperWeight M L) L :=
  fun _ hn => (upperWeight_lt_level hn).le

theorem upperWeight_dvd {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) : n ∣ M :=
  (Nat.mem_divisors.mp (upperWeight_active h).1).1

theorem upperWeight_squarefree {M n : ℕ} {L : ℝ}
    (hM : Squarefree M) (h : upperWeight M L n ≠ 0) : Squarefree n :=
  Squarefree.squarefree_of_dvd (upperWeight_dvd h) hM

@[simp]
theorem upperWeight_one {M : ℕ} {L : ℝ} (hM : M ≠ 0) (hL : 1 < L) :
    upperWeight M L 1 = 1 := by
  simp [upperWeight_apply, Nat.mem_divisors, hM, hL, UpperAdmissibleSet]

theorem upperWeight_primeSupported (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p ∈ B, p.Prime) :
    PrimeSupported B (upperWeight (B.prod id) L) := by
  intro n hn
  have hprod : B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub := Nat.primeFactors_mono (upperWeight_dvd hn) hprod
  simpa only [id_eq, Nat.primeFactors_prod hB] using hsub

noncomputable def upperSmallWeight (P : Finset ℕ) (D ε : ℝ) : ArithmeticFunction ℝ :=
  upperWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)

theorem upperSmallWeight_boundedOne (P : Finset ℕ) (D ε : ℝ) :
    BoundedOne (upperSmallWeight P D ε) :=
  upperWeight_boundedOne _ _

theorem upperSmallWeight_primeSupported (P : Finset ℕ) (D ε : ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (upperSmallWeight P D ε) :=
  upperWeight_primeSupported _ _ (smallPrimes_prime P D ε)

theorem upperSmallWeight_supportedAt (P : Finset ℕ) (D ε : ℝ) :
    SupportedAt (upperSmallWeight P D ε) (D ^ ε) :=
  upperWeight_supportedAt _ _

theorem upperSmallWeight_squarefree {P : Finset ℕ} {D ε : ℝ} {n : ℕ}
    (hn : upperSmallWeight P D ε n ≠ 0) : Squarefree n :=
  upperWeight_squarefree
    (primeProduct_squarefree _ (smallPrimes_prime P D ε)) hn

@[simp]
theorem upperSmallWeight_one (P : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) : upperSmallWeight P D ε 1 = 1 := by
  apply upperWeight_one
  · exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => (smallPrimes_prime P D ε p hp).ne_zero)
  · exact Real.one_lt_rpow (by linarith) hε

noncomputable def upperBoxTerm (P : Finset ℕ) (D ε : ℝ)
    (input : List ℕ) : ArithmeticFunction ℝ :=
  geometricBoxTerm P D ε (ε ^ 9) input (upperSmallWeight P D ε)

theorem iwaniec_upperBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input) :
    WellFactorable (upperBoxTerm P D ε input) (D ^ (1 + ε + ε ^ 9)) :=
  iwaniec_boxTerm_wellFactorable P input (upperSmallWeight P D ε)
    hD hε hεsmall hadm (upperSmallWeight_primeSupported P D ε)
    (upperSmallWeight_boundedOne P D ε) (upperSmallWeight_supportedAt P D ε)

noncomputable def upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
  if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
    if Even s.card then 1 else -1
  else 0

theorem upperAdmissible_insert_min_of_odd
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperAdmissibleSet L s)
    (hodd : ¬Even s.card) : UpperAdmissibleSet L (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r => q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr => by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard hodd).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h => hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r => p ≤ r) =
        s.filter (fun r => p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

theorem upperAdmissible_of_insert_min
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperAdmissibleSet L (insert q s)) :
    UpperAdmissibleSet L s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r => p ≤ r) =
      s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

theorem prod_insert_min_lt_of_odd
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperAdmissibleSet L s)
    (hodd : ¬Even s.card) : (((insert q s).prod id : ℕ) : ℝ) < L := by
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hs0
    simp [hs0] at hodd
  let p := s.min' hsne
  have hp : p ∈ s := Finset.min'_mem s hsne
  have hpmin : ∀ r ∈ s, p ≤ r := fun r hr => Finset.min'_le s r hr
  have hfilter : s.filter (fun r => p ≤ r) = s :=
    Finset.filter_eq_self.mpr hpmin
  have htest := hs p hp (by simpa [hfilter] using hodd)
  rw [hfilter] at htest
  have hqp2 : q ≤ p ^ 2 := by
    calc
      q ≤ p := hqmin p hp
      _ ≤ p * p := Nat.le_mul_of_pos_right p
        (lt_of_lt_of_le hqprime.pos (hqmin p hp))
      _ = p ^ 2 := by ring
  have hqp2real : (q : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hqp2
  rw [Finset.prod_insert hqs, Nat.cast_mul]
  exact lt_of_le_of_lt (by
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_right hqp2real (Nat.cast_nonneg (s.prod id))) htest

theorem upperWeight_prod_eq_setWeight {M : ℕ} {L : ℝ}
    (hM : Squarefree M) {s : Finset ℕ} (hsub : s ⊆ M.primeFactors) :
    upperWeight M L (s.prod id) = upperSetWeight L s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ M.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hM.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hM]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s M.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [upperWeight_apply, hpf]
  simp only [hdiv, true_and, neg_one_pow_eq_ite, upperSetWeight]

theorem upperSmallWeight_divisor_sum_of_le_one (P : Finset ℕ) {D ε : ℝ} {n : ℕ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn : n ∣ (geometricSmallPrimes P D ε).prod id) :
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, upperSmallWeight P D ε d :=
by
  let B := geometricSmallPrimes P D ε
  have hB : Squarefree (B.prod id) := primeProduct_squarefree _ (smallPrimes_prime P D ε)
  have hpB : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod (smallPrimes_prime P D ε)
  have hL : 1 < D ^ ε := Real.one_lt_rpow (by linarith) hε
  have hcut : ∀ p ∈ (B.prod id).primeFactors, p < ⌈D ^ ε⌉₊ := by
    intro p hp
    rw [hpB] at hp
    exact Nat.lt_ceil.mpr (smallPrime_lt_level P (by linarith) hε.le hε1 hp)
  change (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, upperWeight (B.prod id) (D ^ ε) d
  simp_rw [upperWeight_eq_producer]
  exact LinearSieve.upperRosserWeight_divisor_sum
    (LinearSieve.upperRosserWeight_certificate hB hB.ne_zero
      (Nat.lt_ceil.mpr (by simpa using hL)) hcut) hn

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSmallDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset

open scoped Classical

noncomputable def lowerSetDensity (L : ℝ) (g : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, setWeight L s * ∏ p ∈ s, g p

noncomputable def upperSetDensity (L : ℝ) (g : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, upperSetWeight L s * ∏ p ∈ s, g p

def LowerBoundary (L : ℝ) (q : ℕ) (s : Finset ℕ) : Prop :=
  ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s ∧
    ¬Even s.card ∧ L ≤ ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3

def UpperBoundary (L : ℝ) (q : ℕ) (s : Finset ℕ) : Prop :=
  ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s ∧
    Even s.card ∧ L ≤ ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3

noncomputable def lowerBoundaryDensity (L : ℝ) (g : ℕ → ℝ)
    (q : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, if LowerBoundary L q s then ∏ p ∈ s, g p else 0

noncomputable def upperBoundaryDensity (L : ℝ) (g : ℕ → ℝ)
    (q : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, if UpperBoundary L q s then ∏ p ∈ s, g p else 0

private theorem wu1731_insert_cut_back {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime)
    (h : (((insert q s).prod id : ℕ) : ℝ) < L) :
    ((s.prod id : ℕ) : ℝ) < L := by
  apply lt_of_le_of_lt _ h
  exact_mod_cast (show s.prod id ≤ (insert q s).prod id by
    rw [Finset.prod_insert hqs]
    exact Nat.le_mul_of_pos_left (s.prod id) hq.pos)

private theorem wu1731_insert_cut_of_cube {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime)
    (h : ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L) :
    (((insert q s).prod id : ℕ) : ℝ) < L := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hcube : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
  rw [Finset.prod_insert hqs, Nat.cast_mul]
  exact lt_of_le_of_lt (by
    simpa only [mul_comm, id_eq] using
      mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg (s.prod id))) h

private theorem wu1731_lower_insert_test {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerAdmissibleSet L s) (hodd : ¬Even s.card) :
    LowerAdmissibleSet L (insert q s) ↔
      ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L := by
  have hmin : (insert q s).filter (fun r => q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · exact hqmin r hr
  constructor
  · intro h
    have ht := h q (Finset.mem_insert_self q s) (by
      simp only [hmin, Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd)
    simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
      mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
  · intro ht p hp hcard
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
        mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
    · have hpq : ¬p ≤ q :=
        not_le.mpr (lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp)))
      have hf : (insert q s).filter (fun r => p ≤ r) =
          s.filter (fun r => p ≤ r) := by simp [Finset.filter_insert, hpq]
      rw [hf] at hcard ⊢
      exact hs p hp hcard

private theorem wu1731_upper_insert_test {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperAdmissibleSet L s) (heven : Even s.card) :
    UpperAdmissibleSet L (insert q s) ↔
      ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L := by
  have hmin : (insert q s).filter (fun r => q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · exact hqmin r hr
  constructor
  · intro h
    have ht := h q (Finset.mem_insert_self q s) (by
      simp only [hmin, Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact not_not_intro heven)
    simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
      mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
  · intro ht p hp hcard
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
        mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
    · have hpq : ¬p ≤ q :=
        not_le.mpr (lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp)))
      have hf : (insert q s).filter (fun r => p ≤ r) =
          s.filter (fun r => p ≤ r) := by simp [Finset.filter_insert, hpq]
      rw [hf] at hcard ⊢
      exact hs p hp hcard

theorem lowerSetWeight_pair_eq_boundary {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime) (hqL : (q : ℝ) < L)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    setWeight L s + setWeight L (insert q s) =
      -(if LowerBoundary L q s then 1 else 0) := by
  have hcard : Even (insert q s).card ↔ ¬Even s.card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
  by_cases hbase : ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s
  · by_cases heven : Even s.card
    · have hins := And.intro
        (prod_insert_min_lt_of_even hqs hq hqL hqmin hbase.2 heven)
        (admissible_insert_min_of_even hqs hqmin hbase.2 heven)
      have hb : ¬LowerBoundary L q s := fun h => h.2.2.1 heven
      simp only [setWeight, ite_eq_left hbase, ite_eq_left hins, ite_eq_right hb, hcard]
      simp [heven]
    · have htest := wu1731_lower_insert_test hqs hqmin hbase.2 heven
      by_cases hc : ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L
      · have hins := And.intro (wu1731_insert_cut_of_cube hqs hq hc) (htest.mpr hc)
        have hb : ¬LowerBoundary L q s := fun h => (not_le.mpr hc) h.2.2.2
        simp only [setWeight, ite_eq_left hbase, ite_eq_left hins, ite_eq_right hb, hcard]
        simp [heven]
      · have hins : ¬LowerAdmissibleSet L (insert q s) := fun h => hc (htest.mp h)
        have hb : LowerBoundary L q s := ⟨hbase.1, hbase.2, heven, le_of_not_gt hc⟩
        simp only [setWeight, ite_eq_left hbase, hins, and_false, ite_false, ite_eq_right heven,
          ite_eq_left hb]
        norm_num
  · have hins : ¬((((insert q s).prod id : ℕ) : ℝ) < L ∧
        LowerAdmissibleSet L (insert q s)) :=
      fun h => hbase ⟨wu1731_insert_cut_back hqs hq h.1,
        admissible_of_insert_min hqs hqmin h.2⟩
    have hb : ¬LowerBoundary L q s := fun h => hbase ⟨h.1, h.2.1⟩
    simp only [setWeight, ite_eq_right hbase, ite_eq_right hins, ite_eq_right hb]
    norm_num

theorem upperSetWeight_pair_eq_boundary {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime) (hqmin : ∀ p ∈ s, q ≤ p) :
    upperSetWeight L s + upperSetWeight L (insert q s) =
      if UpperBoundary L q s then 1 else 0 := by
  have hcard : Even (insert q s).card ↔ ¬Even s.card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
  by_cases hbase : ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s
  · by_cases heven : Even s.card
    · have htest := wu1731_upper_insert_test hqs hqmin hbase.2 heven
      by_cases hc : ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L
      · have hins := And.intro (wu1731_insert_cut_of_cube hqs hq hc) (htest.mpr hc)
        have hb : ¬UpperBoundary L q s := fun h => (not_le.mpr hc) h.2.2.2
        simp only [upperSetWeight, ite_eq_left hbase, ite_eq_left hins, ite_eq_right hb, hcard]
        simp [heven]
      · have hins : ¬UpperAdmissibleSet L (insert q s) := fun h => hc (htest.mp h)
        have hb : UpperBoundary L q s := ⟨hbase.1, hbase.2, heven, le_of_not_gt hc⟩
        simp only [upperSetWeight, ite_eq_left hbase, hins, and_false, ite_false,
          ite_eq_left heven, ite_eq_left hb]
        norm_num
    · have hins := And.intro
        (prod_insert_min_lt_of_odd hqs hq hqmin hbase.2 heven)
        (upperAdmissible_insert_min_of_odd hqs hqmin hbase.2 heven)
      have hb : ¬UpperBoundary L q s := fun h => heven h.2.2.1
      simp only [upperSetWeight, ite_eq_left hbase, ite_eq_left hins, ite_eq_right hb, hcard]
      simp [heven]
  · have hins : ¬((((insert q s).prod id : ℕ) : ℝ) < L ∧
        UpperAdmissibleSet L (insert q s)) :=
      fun h => hbase ⟨wu1731_insert_cut_back hqs hq h.1,
        upperAdmissible_of_insert_min hqs hqmin h.2⟩
    have hb : ¬UpperBoundary L q s := fun h => hbase ⟨h.1, h.2.1⟩
    simp only [upperSetWeight, ite_eq_right hbase, ite_eq_right hins, ite_eq_right hb]
    norm_num

theorem lowerSetDensity_insert_min (g : ℕ → ℝ)
    {L : ℝ} {q : ℕ} {B : Finset ℕ} (hqB : q ∉ B) (hq : q.Prime)
    (hqL : (q : ℝ) < L) (hqmin : ∀ p ∈ B, q ≤ p) :
    lowerSetDensity L g (insert q B) =
      (1 - g q) * lowerSetDensity L g B - g q * lowerBoundaryDensity L g q B := by
  rw [lowerSetDensity, sum_powerset_insert_pairs _ hqB]
  unfold lowerSetDensity lowerBoundaryDensity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h => hqB (hsub h)
  have hp := lowerSetWeight_pair_eq_boundary hqs hq hqL
    (fun p hp => hqmin p (hsub hp))
  rw [Finset.prod_insert hqs]
  by_cases hb : LowerBoundary L q s
  · rw [ite_eq_left hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp
  · rw [ite_eq_right hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp

theorem upperSetDensity_insert_min (g : ℕ → ℝ)
    {L : ℝ} {q : ℕ} {B : Finset ℕ} (hqB : q ∉ B) (hq : q.Prime)
    (hqmin : ∀ p ∈ B, q ≤ p) :
    upperSetDensity L g (insert q B) =
      (1 - g q) * upperSetDensity L g B + g q * upperBoundaryDensity L g q B := by
  rw [upperSetDensity, sum_powerset_insert_pairs _ hqB]
  unfold upperSetDensity upperBoundaryDensity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h => hqB (hsub h)
  have hp := upperSetWeight_pair_eq_boundary (L := L) hqs hq
    (fun p hp => hqmin p (hsub hp))
  rw [Finset.prod_insert hqs]
  by_cases hb : UpperBoundary L q s
  · rw [ite_eq_left hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp
  · rw [ite_eq_right hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp

theorem lowerWeight_density_eq_setDensity {M : ℕ} (L : ℝ)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) (hM : Squarefree M) :
    ∑ d ∈ M.divisors, lowerWeight M L d * g d =
      lowerSetDensity L g M.primeFactors := by
  rw [sum_divisors_eq_sum_powerset hM]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  rw [lowerWeight_prod_eq_setWeight hM hsub]
  congr 1
  exact hg.map_prod_of_subset_primeFactors M s hsub

theorem upperWeight_density_eq_setDensity {M : ℕ} (L : ℝ)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) (hM : Squarefree M) :
    ∑ d ∈ M.divisors, upperWeight M L d * g d =
      upperSetDensity L g M.primeFactors := by
  rw [sum_divisors_eq_sum_powerset hM]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  rw [upperWeight_prod_eq_setWeight hM hsub]
  congr 1
  exact hg.map_prod_of_subset_primeFactors M s hsub

noncomputable def lowerDensityDefect (L : ℝ) (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | q :: ps => (1 - g q) * lowerDensityDefect L g ps +
      g q * lowerBoundaryDensity L g q ps.toFinset

noncomputable def upperDensityDefect (L : ℝ) (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | q :: ps => (1 - g q) * upperDensityDefect L g ps +
      g q * upperBoundaryDensity L g q ps.toFinset

theorem lowerSetDensity_eq_euler_sub_defect (g : ℕ → ℝ)
    {L : ℝ} (hL : 1 < L) (ps : List ℕ) (hnd : ps.Nodup)
    (hsorted : ps.Pairwise (· ≤ ·)) (hp : ∀ p ∈ ps, p.Prime)
    (hcut : ∀ p ∈ ps, (p : ℝ) < L) :
    lowerSetDensity L g ps.toFinset =
      (∏ p ∈ ps.toFinset, (1 - g p)) - lowerDensityDefect L g ps := by
  induction ps with
  | nil =>
      simp [lowerSetDensity, setWeight, LowerAdmissibleSet, hL, lowerDensityDefect]
  | cons q ps ih =>
      obtain ⟨hqnot, hnd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hqmin, hsorted⟩ := List.pairwise_cons.mp hsorted
      have hqB : q ∉ ps.toFinset := by simpa using hqnot
      simp only [List.toFinset_cons]
      rw [lowerSetDensity_insert_min g hqB (hp q (by simp)) (hcut q (by simp))
        (fun p h => hqmin p (List.mem_toFinset.mp h)), Finset.prod_insert hqB,
        ih hnd hsorted (fun p h => hp p (by simp [h])) (fun p h => hcut p (by simp [h])),
        lowerDensityDefect]
      ring

theorem upperSetDensity_eq_euler_add_defect (g : ℕ → ℝ)
    {L : ℝ} (hL : 1 < L) (ps : List ℕ) (hnd : ps.Nodup)
    (hsorted : ps.Pairwise (· ≤ ·)) (hp : ∀ p ∈ ps, p.Prime) :
    upperSetDensity L g ps.toFinset =
      (∏ p ∈ ps.toFinset, (1 - g p)) + upperDensityDefect L g ps := by
  induction ps with
  | nil =>
      simp [upperSetDensity, upperSetWeight, UpperAdmissibleSet, hL, upperDensityDefect]
  | cons q ps ih =>
      obtain ⟨hqnot, hnd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hqmin, hsorted⟩ := List.pairwise_cons.mp hsorted
      have hqB : q ∉ ps.toFinset := by simpa using hqnot
      simp only [List.toFinset_cons]
      rw [upperSetDensity_insert_min g hqB (hp q (by simp))
        (fun p h => hqmin p (List.mem_toFinset.mp h)), Finset.prod_insert hqB,
        ih hnd hsorted (fun p h => hp p (by simp [h])), upperDensityDefect]
      ring

theorem lowerBoundaryDensity_nonneg {L : ℝ} {g : ℕ → ℝ}
    {q : ℕ} {B : Finset ℕ} (hg : ∀ p ∈ B, 0 ≤ g p) :
    0 ≤ lowerBoundaryDensity L g q B := by
  apply Finset.sum_nonneg
  intro s hs
  split
  · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.mp hs hp)
  · exact le_rfl

theorem upperBoundaryDensity_nonneg {L : ℝ} {g : ℕ → ℝ}
    {q : ℕ} {B : Finset ℕ} (hg : ∀ p ∈ B, 0 ≤ g p) :
    0 ≤ upperBoundaryDensity L g q B := by
  apply Finset.sum_nonneg
  intro s hs
  split
  · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.mp hs hp)
  · exact le_rfl

theorem lowerDensityDefect_nonneg {L : ℝ} {g : ℕ → ℝ}
    (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ lowerDensityDefect L g ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih =>
      have hq := hg q (by simp)
      have ht : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (by simp [hp])
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (ih ht))
        (mul_nonneg hq.1 (lowerBoundaryDensity_nonneg
          (fun p hp => (ht p (List.mem_toFinset.mp hp)).1)))

theorem upperDensityDefect_nonneg {L : ℝ} {g : ℕ → ℝ}
    (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ upperDensityDefect L g ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih =>
      have hq := hg q (by simp)
      have ht : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (by simp [hp])
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (ih ht))
        (mul_nonneg hq.1 (upperBoundaryDensity_nonneg
          (fun p hp => (ht p (List.mem_toFinset.mp hp)).1)))

theorem lowerWeight_density_eq_euler_sub_defect (B : Finset ℕ)
    {L : ℝ} (hL : 1 < L) (hB : ∀ p ∈ B, p.Prime)
    (hcut : ∀ p ∈ B, (p : ℝ) < L) {g : ArithmeticFunction ℝ}
    (hg : g.IsMultiplicative) :
    ∑ d ∈ (B.prod id).divisors, lowerWeight (B.prod id) L d * g d =
      (∏ p ∈ B, (1 - g p)) - lowerDensityDefect L g (B.sort (· ≤ ·)) := by
  have hpf : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod hB
  rw [lowerWeight_density_eq_setDensity L hg (primeProduct_squarefree B hB), hpf]
  simpa using lowerSetDensity_eq_euler_sub_defect g hL (B.sort (· ≤ ·))
    (B.sort_nodup _) (B.pairwise_sort _)
    (fun p hp => hB p (by simpa using hp))
    (fun p hp => hcut p (by simpa using hp))

theorem upperWeight_density_eq_euler_add_defect (B : Finset ℕ)
    {L : ℝ} (hL : 1 < L) (hB : ∀ p ∈ B, p.Prime)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    ∑ d ∈ (B.prod id).divisors, upperWeight (B.prod id) L d * g d =
      (∏ p ∈ B, (1 - g p)) + upperDensityDefect L g (B.sort (· ≤ ·)) := by
  have hpf : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod hB
  rw [upperWeight_density_eq_setDensity L hg (primeProduct_squarefree B hB), hpf]
  simpa using upperSetDensity_eq_euler_add_defect g hL (B.sort (· ≤ ·))
    (B.sort_nodup _) (B.pairwise_sort _)
    (fun p hp => hB p (by simpa using hp))

noncomputable def primeDensity (ω : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => ω n / (n : ℝ), by simp⟩

@[simp]
theorem primeDensity_apply (ω : ArithmeticFunction ℝ) (n : ℕ) :
    primeDensity ω n = ω n / (n : ℝ) := rfl

theorem primeDensity_isMultiplicative {ω : ArithmeticFunction ℝ}
    (hω : ω.IsMultiplicative) : (primeDensity ω).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [hω.map_one]
  · intro m n hmn
    simp only [primeDensity_apply, hω.map_mul_of_coprime hmn, Nat.cast_mul,
      div_mul_div_comm]

theorem lowerSmallWeight_density_eq_euler_sub_defect (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        lowerSmallWeight P D ε d * g d =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) -
        lowerDensityDefect (D ^ ε) g ((geometricSmallPrimes P D ε).sort (· ≤ ·)) :=
  lowerWeight_density_eq_euler_sub_defect _
    (Real.one_lt_rpow (by linarith) hε) (smallPrimes_prime P D ε)
    (fun _ hp => smallPrime_lt_level P (by linarith) hε.le (by linarith) hp) hg

theorem upperSmallWeight_density_eq_euler_add_defect (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        upperSmallWeight P D ε d * g d =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) +
        upperDensityDefect (D ^ ε) g ((geometricSmallPrimes P D ε).sort (· ≤ ·)) :=
  upperWeight_density_eq_euler_add_defect _
    (Real.one_lt_rpow (by linarith) hε) (smallPrimes_prime P D ε) hg

theorem smallWeight_density_bracket (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative)
    (hg01 : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p ≤ 1) :
    (∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        lowerSmallWeight P D ε d * g d) ≤
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) ∧
    (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) ≤
      ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        upperSmallWeight P D ε d * g d := by
  rw [lowerSmallWeight_density_eq_euler_sub_defect P hD hε hεsmall hg,
    upperSmallWeight_density_eq_euler_add_defect P hD hε hg]
  have hlo := lowerDensityDefect_nonneg (L := D ^ ε)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => hg01 p (by simpa using hp))
  have hup := upperDensityDefect_nonneg (L := D ^ ε)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => hg01 p (by simpa using hp))
  exact ⟨sub_le_self _ hlo, le_add_of_nonneg_right hup⟩

theorem smallWeight_source_density_identities (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    {ω : ArithmeticFunction ℝ} (hω : ω.IsMultiplicative) :
    (∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        lowerSmallWeight P D ε d * (ω d / (d : ℝ))) =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) -
        lowerDensityDefect (D ^ ε) (primeDensity ω)
          ((geometricSmallPrimes P D ε).sort (· ≤ ·)) ∧
    (∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        upperSmallWeight P D ε d * (ω d / (d : ℝ))) =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) +
        upperDensityDefect (D ^ ε) (primeDensity ω)
          ((geometricSmallPrimes P D ε).sort (· ≤ ·)) :=
  ⟨lowerSmallWeight_density_eq_euler_sub_defect P hD hε hεsmall
      (primeDensity_isMultiplicative hω),
    upperSmallWeight_density_eq_euler_add_defect P hD hε
      (primeDensity_isMultiplicative hω)⟩

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFIntervalDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open Finset

open scoped Classical

def DimensionOneProductBound (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ w z : ℝ, 2 ≤ w → w < z →
    (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
      (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFRoundedAdmissibility

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open LiLiuPrereqWFAdmissibility

def RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
    (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D

theorem rounded_prefix_eq_take (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) =
      ((s.sort (· ≥ ·)).take (i + 1)).toFinset := by
  ext q
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hq, hle⟩
    obtain ⟨j, hj, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hq)
    have hji := (s.sortedGT_sort.getElem_le_getElem_iff).mp hle
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  · intro hq
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hq
    refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)), ?_⟩
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr (by omega)

theorem rounded_prefix_card (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  rw [rounded_prefix_eq_take s i hi,
    List.toFinset_card_of_nodup
      (List.Nodup.sublist (List.take_sublist _ _) (s.sort_nodup (· ≥ ·)))]
  simp only [List.length_take]
  omega

theorem rounded_prefix_product (b : ℕ → ℝ) (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (∏ q ∈ s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q), b q) *
        (b (s.sort (· ≥ ·))[i]) ^ 2 =
      (((s.sort (· ≥ ·)).take i).map b).prod *
        (b (s.sort (· ≥ ·))[i]) ^ 3 := by
  rw [rounded_prefix_eq_take s i hi,
    List.prod_toFinset b
      (List.Nodup.sublist (List.take_sublist _ _) (s.sort_nodup (· ≥ ·))),
    List.take_succ_eq_append_getElem hi]
  simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
  ring

theorem roundedSetAdmissible_iff_cubicPrefixBound
    (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible upper b D s ↔
      CubicPrefixBound upper b D (s.sort (· ≥ ·)) := by
  constructor
  · intro h i hi hpar
    have hp : (s.sort (· ≥ ·))[i] ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card % 2 =
        (if upper then 1 else 0) := by
      rw [rounded_prefix_card s i hi]
      cases upper <;> simp_all <;> omega
    simpa only [rounded_prefix_product b s i hi] using h _ hp hcard
  · intro h p hp hpar
    obtain ⟨i, hi, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hp)
    rw [rounded_prefix_card s i hi] at hpar
    rw [rounded_prefix_product b s i hi]
    apply h i hi
    cases upper <;> simp_all <;> omega

theorem roundedSetAdmissible_to_admissible
    {upper : Bool} {b : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hone : ∀ p ∈ s, 1 ≤ b p)
    (hmono : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → b p ≤ b q)
    (hsq : ∀ p ∈ s, b p ^ 2 < D)
    (h : RoundedSetAdmissible upper b D s) :
    Admissible upper b D (s.sort (· ≥ ·)) := by
  refine ⟨?_, ?_, ?_, (roundedSetAdmissible_iff_cubicPrefixBound upper b D s).mp h⟩
  · intro p hp
    exact hone p ((Finset.mem_sort (· ≥ ·)).mp hp)
  · intro i j hi hj hij
    apply hmono _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj))
      _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr hij
  · intro hi
    have hp : (s.sort (· ≥ ·))[0] ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    exact (Real.lt_sqrt (le_trans (by norm_num) (hone _ hp))).mpr (hsq _ hp)

theorem roundedSetAdmissible_iff_admissible
    {upper : Bool} {b : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hone : ∀ p ∈ s, 1 ≤ b p)
    (hmono : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → b p ≤ b q)
    (hsq : ∀ p ∈ s, b p ^ 2 < D) :
    RoundedSetAdmissible upper b D s ↔
      Admissible upper b D (s.sort (· ≥ ·)) :=
  ⟨roundedSetAdmissible_to_admissible hone hmono hsq,
    fun h => (roundedSetAdmissible_iff_cubicPrefixBound upper b D s).mpr h.cubic⟩

theorem roundedSetAdmissible_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible false (fun p : ℕ => (p : ℝ)) D s ↔
      SmallRosser.LowerAdmissibleSet D s := by
  simp only [RoundedSetAdmissible, SmallRosser.LowerAdmissibleSet,
    Bool.false_eq_true, ↓reduceIte, Nat.even_iff, Nat.cast_prod, id_eq]

theorem roundedSetAdmissible_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible true (fun p : ℕ => (p : ℝ)) D s ↔
      SmallRosser.UpperAdmissibleSet D s := by
  simp only [RoundedSetAdmissible, SmallRosser.UpperAdmissibleSet,
    ↓reduceIte, Nat.not_even_iff_odd, Nat.odd_iff, Nat.cast_prod, id_eq]

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSignedRounding

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction

open scoped Classical

def RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
  (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s

theorem roundedSupport_mono {upper : Bool} {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbc : ∀ p ∈ s, b p ≤ c p) (h : RoundedSupport upper c D s) :
    RoundedSupport upper b D s := by
  refine ⟨lt_of_le_of_lt (Finset.prod_le_prod₀ hb hbc) h.1, ?_⟩
  intro p hp hpar
  apply lt_of_le_of_lt _ (h.2 p hp hpar)
  apply mul_le_mul
  · exact Finset.prod_le_prod₀
      (fun q hq => hb q (Finset.mem_filter.mp hq).1)
      (fun q hq => hbc q (Finset.mem_filter.mp hq).1)
  · exact pow_le_pow_left₀ (hb p hp) (hbc p hp) 2
  · exact sq_nonneg _
  · exact Finset.prod_nonneg
      (fun q hq => (hb q (Finset.mem_filter.mp hq).1).trans
        (hbc q (Finset.mem_filter.mp hq).1))

theorem roundedSupport_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSupport false (fun p : ℕ => (p : ℝ)) D s ↔
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s := by
  simp only [RoundedSupport, roundedSetAdmissible_cast_lower_iff, Nat.cast_prod, id_eq]

theorem roundedSupport_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSupport true (fun p : ℕ => (p : ℝ)) D s ↔
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s := by
  simp only [RoundedSupport, roundedSetAdmissible_cast_upper_iff, Nat.cast_prod, id_eq]

def TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : Prop :=
  Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s

noncomputable def normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : ℝ :=
  if Even s.card then
    if RoundedSupport true b D s then 1 else 0
  else
    if TightRoundedSupport true b c D s then -1 else 0

noncomputable def normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : ℝ :=
  if Even s.card then
    if TightRoundedSupport false b c D s then 1 else 0
  else
    if RoundedSupport false b D s then -1 else 0

theorem upperSetWeight_le_normalizedUpperSet {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    SmallRosser.upperSetWeight D s ≤ normalizedUpperSet b c D s := by
  have hlo :
      (((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s) →
        RoundedSupport true b D s :=
    fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_upper_iff D s).mpr h)
  have hhi : TightRoundedSupport true b c D s →
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s :=
    fun h => (roundedSupport_cast_upper_iff D s).mp
      (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
  unfold SmallRosser.upperSetWeight normalizedUpperSet
  split_ifs <;> simp_all
  linarith

theorem normalizedLowerSet_le_setWeight {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    normalizedLowerSet b c D s ≤ SmallRosser.setWeight D s := by
  have hlo :
      (((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s) →
        RoundedSupport false b D s :=
    fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_lower_iff D s).mpr h)
  have hhi : TightRoundedSupport false b c D s →
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s :=
    fun h => (roundedSupport_cast_lower_iff D s).mp
      (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
  unfold SmallRosser.setWeight normalizedLowerSet
  split_ifs <;> simp_all
  linarith

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoxProfiles

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset LiLiuPrereqWFAdmissibility

open scoped Classical

noncomputable def boxProfile (label : ℕ → ℕ) (S : Finset ℕ) : List ℕ :=
  (S.val.map label).sort (· ≥ ·)

@[simp]
theorem boxProfile_length (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).length = S.card := by
  simp [boxProfile]

@[simp]
theorem mem_boxProfile (label : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :
    j ∈ boxProfile label S ↔ ∃ p ∈ S, label p = j := by
  simp [boxProfile]

theorem boxProfile_count (label : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :
    (boxProfile label S).count j = (S.filter (fun p => label p = j)).card := by
  have h := congrArg (Multiset.count j) (Multiset.sort_eq (S.val.map label) (· ≥ ·))
  simpa only [Multiset.coe_count, Multiset.count_map, Finset.card,
    Finset.filter_val, boxProfile, eq_comm] using h

theorem boxProfile_pairwise (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem boxProfile_eq_map_sort (label : ℕ → ℕ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q) :
    boxProfile label S = (S.sort (· ≥ ·)).map label := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact boxProfile_pairwise label S
  · rw [List.pairwise_map]
    apply (S.pairwise_sort (· ≥ ·)).imp_of_mem
    intro p q hp hq hpq
    exact hmono q ((Finset.mem_sort _).mp hq) p ((Finset.mem_sort _).mp hp) hpq
  · apply Multiset.coe_eq_coe.mp
    change ↑(boxProfile label S) = Multiset.map label (↑(S.sort (· ≥ ·)) : Multiset ℕ)
    rw [boxProfile, Multiset.sort_eq, Finset.sort_eq]

theorem boxProfile_nodup_iff (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).Nodup ↔ Set.InjOn label (↑S : Set ℕ) := by
  change Multiset.Nodup (↑(boxProfile label S) : Multiset ℕ) ↔ _
  rw [boxProfile, Multiset.sort_eq, Finset.nodup_map_iff_injOn]

theorem boxProfile_prod (label : ℕ → ℕ) (b : ℕ → ℝ) (S : Finset ℕ) :
    ((boxProfile label S).map b).prod = ∏ p ∈ S, b (label p) := by
  change (Multiset.map b (↑(boxProfile label S) : Multiset ℕ)).prod = _
  rw [boxProfile, Multiset.sort_eq, Multiset.map_map]
  rfl

theorem cubicPrefixBound_map_iff (upper : Bool) (b : ℕ → ℝ) (D : ℝ)
    (label : ℕ → ℕ) (l : List ℕ) :
    CubicPrefixBound upper b D (l.map label) ↔
      CubicPrefixBound upper (fun p => b (label p)) D l := by
  simp only [CubicPrefixBound, List.length_map, ← List.map_take, List.map_map,
    List.getElem_map, Function.comp_def]

theorem admissible_map_iff (upper : Bool) (b : ℕ → ℝ) (D : ℝ)
    (label : ℕ → ℕ) (l : List ℕ) :
    Admissible upper b D (l.map label) ↔
      Admissible upper (fun p => b (label p)) D l := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, (cubicPrefixBound_map_iff _ _ _ _ _).mp h.cubic⟩
    · simpa using h.one_le
    · simpa using h.decreasing
    · simpa using h.head_lt_sqrt
  · intro h
    refine ⟨?_, ?_, ?_, (cubicPrefixBound_map_iff _ _ _ _ _).mpr h.cubic⟩
    · simpa using h.one_le
    · simpa using h.decreasing
    · simpa using h.head_lt_sqrt

theorem roundedSupport_boxProfile_iff (upper : Bool) (label : ℕ → ℕ)
    (b : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q) :
    RoundedSupport upper (fun p => b (label p)) D S ↔
      ((boxProfile label S).map b).prod < D ∧
        CubicPrefixBound upper b D (boxProfile label S) := by
  rw [RoundedSupport, boxProfile_prod, boxProfile_eq_map_sort label S hmono,
    cubicPrefixBound_map_iff, roundedSetAdmissible_iff_cubicPrefixBound]

theorem boxProfile_matches_iff (label : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (B₀ N : Finset ℕ) (t : List ℕ)
    (ht : t.Pairwise (· ≥ ·))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsep : ∀ j, Disjoint B₀ (B j))
    (hcover : ∀ p ∈ N \ B₀, p ∈ B (label p)) :
    (N ⊆ B₀ ∪ t.toFinset.biUnion B ∧
      (∀ j ∈ t.toFinset, (N ∩ B j).card = t.count j)) ↔
        t = boxProfile label (N \ B₀) := by
  have hfilter (j : ℕ) :
      (N \ B₀).filter (fun p => label p = j) = N ∩ B j := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hp, hj⟩
      exact ⟨hp.1, hj ▸ hcover p (Finset.mem_sdiff.mpr hp)⟩
    · rintro ⟨hp, hpj⟩
      have hp0 : p ∉ B₀ := fun h => Finset.disjoint_left.mp (hsep j) h hpj
      refine ⟨⟨hp, hp0⟩, ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (label p) j hne)
        (hcover p (Finset.mem_sdiff.mpr ⟨hp, hp0⟩)) hpj
  have hcount (j : ℕ) :
      (boxProfile label (N \ B₀)).count j = (N ∩ B j).card := by
    rw [boxProfile_count, hfilter]
  constructor
  · rintro ⟨hsupport, hcounts⟩
    apply List.Perm.eq_of_pairwise' ht (boxProfile_pairwise _ _)
    apply List.perm_iff_count.mpr
    intro j
    rw [hcount]
    by_cases hj : j ∈ t.toFinset
    · exact (hcounts j hj).symm
    · have hz : N ∩ B j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hpN, hpj⟩ := Finset.mem_inter.mp hp
        have hp0 : p ∉ B₀ := fun h => Finset.disjoint_left.mp (hsep j) h hpj
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp
          ((Finset.mem_union.mp (hsupport hpN)).resolve_left hp0)
        exact Finset.disjoint_left.mp (hdisj i j (by rintro rfl; exact hj hi)) hpi hpj
      rw [hz, Finset.card_empty]
      exact List.count_eq_zero.mpr (fun h => hj (List.mem_toFinset.mpr h))
  · rintro rfl
    refine ⟨?_, fun j _ => (hcount j).symm⟩
    intro p hp
    by_cases hp0 : p ∈ B₀
    · exact Finset.mem_union_left _ hp0
    · have hpS := Finset.mem_sdiff.mpr ⟨hp, hp0⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨label p, List.mem_toFinset.mpr ((mem_boxProfile _ _ _).mpr ⟨p, hpS, rfl⟩),
          hcover p hpS⟩)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSignedFamily

private theorem wu1729_wuArithmeticScalarValueLiLiuPrereqWFSignedFamily (f : ArithmeticFunction ℝ) (c : ℝ) (n : ℕ) :
    (c • f) n = c • f n :=
  smul_apply f c n


namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction LiLiuPrereqWFAdmissibility

open scoped Classical

def LooseSign (upper : Bool) (r : ℕ) : Prop :=
  if upper then Even r else ¬ Even r

def SignedTagAccepted (upper : Bool) (b c : ℕ → ℝ) (D : ℝ) (t : List ℕ) : Prop :=
  Admissible upper b D t ∧
    if LooseSign upper t.length then (t.map b).prod < D
    else t.Nodup ∧ (t.map c).prod < D ∧ CubicPrefixBound upper c D t

noncomputable def signedTags (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) : Finset (List ℕ) :=
  (((P \ geometricSmallPrimes P D ε).powerset).image (boxProfile label)).filter
    (SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D)

noncomputable def signedSmallWeight (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r : ℕ) : ArithmeticFunction ℝ :=
  if LooseSign upper r then SmallRosser.upperSmallWeight P D ε
  else SmallRosser.lowerSmallWeight P D ε

noncomputable def signedFamilyTerm (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (t : List ℕ) : ArithmeticFunction ℝ :=
  (-1 : ℝ) ^ t.length •
    geometricBoxTerm P D ε (ε ^ 9) t (signedSmallWeight upper P D ε t.length)

noncomputable def signedFamilyAggregate (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ∑ t ∈ signedTags upper P D ε label, signedFamilyTerm upper P D ε t

theorem signedFamilyAggregate_apply (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (n : ℕ) :
    signedFamilyAggregate upper P D ε label n =
      ∑ t ∈ signedTags upper P D ε label, signedFamilyTerm upper P D ε t n := by
  unfold signedFamilyAggregate
  generalize signedTags upper P D ε label = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih => simp [Finset.sum_insert ht, ih]

theorem wellFactorable_smul_of_abs_le_one {f : ArithmeticFunction ℝ} {Q r : ℝ}
    (hf : WellFactorable f Q) (hr : |r| ≤ 1) :
    WellFactorable (r • f) Q := by
  have hbound : ∀ g : ArithmeticFunction ℝ, BoundedOne g → BoundedOne (r • g) := by
    intro g hg n
    simpa only [wu1729_wuArithmeticScalarValueLiLiuPrereqWFSignedFamily, smul_eq_mul, abs_mul, one_mul] using
      mul_le_mul hr (hg n) (abs_nonneg _) zero_le_one
  refine ⟨hf.1, hbound f hf.2.1, supportedAt_smul _ hf.2.2.1, ?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ hsplit
  obtain ⟨a, b, ha, hsa, hb, hsb, heq⟩ := hf.2.2.2 Q₁ Q₂ hQ₁ hQ₂ hsplit
  exact ⟨r • a, b, hbound a ha, supportedAt_smul _ hsa, hb, hsb,
    by
      rw [heq]
      ext n
      simp only [wu1729_wuArithmeticScalarValueLiLiuPrereqWFSignedFamily, ArithmeticFunction.mul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]⟩

theorem signedSmallWeight_primeSupported (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r : ℕ) :
    PrimeSupported (geometricSmallPrimes P D ε) (signedSmallWeight upper P D ε r) := by
  unfold signedSmallWeight
  split
  · exact SmallRosser.upperSmallWeight_primeSupported P D ε
  · exact SmallRosser.lowerSmallWeight_primeSupported P D ε

theorem signedFamilyTerm_primeSupported (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (t : List ℕ) :
    PrimeSupported P (signedFamilyTerm upper P D ε t) := by
  apply primeSupported_smul
  apply primeSupported_mono
    (primeSupported_mul (signedSmallWeight_primeSupported upper P D ε t.length)
      (boxProduct_primeSupported t.toFinset (geometricPrimeBox P D ε (ε ^ 9)) t.count))
  intro p hp
  rcases Finset.mem_union.mp hp with hs | hb
  · exact (Finset.mem_filter.mp hs).1
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
    exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp hj).1

theorem signedFamilyTerm_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D t) :
    WellFactorable (signedFamilyTerm upper P D ε t) (D ^ (1 + ε + ε ^ 9)) := by
  apply wellFactorable_smul_of_abs_le_one
  · unfold signedSmallWeight
    split
    · exact SmallRosser.iwaniec_upperBoxTerm_wellFactorable P t hD hε hεsmall hadm
    · exact SmallRosser.iwaniec_lowerBoxTerm_wellFactorable P t hD hε hεsmall hadm
  · simp

theorem signedTags_common_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ∀ t ∈ signedTags upper P D ε label,
      WellFactorable (signedFamilyTerm upper P D ε t) (D ^ (1 + ε + ε ^ 9)) := by
  intro t ht
  exact signedFamilyTerm_wellFactorable upper P t hD hε hεsmall
    (Finset.mem_filter.mp ht).2.1

theorem signedFamilyTerm_squarefree (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    {n : ℕ} (hn : Squarefree n) :
    signedFamilyTerm upper P D ε t n =
      if n.primeFactors ⊆ geometricSmallPrimes P D ε ∪
          t.toFinset.biUnion (geometricPrimeBox P D ε (ε ^ 9)) ∧
        (∀ j ∈ t.toFinset,
          (n.primeFactors ∩ geometricPrimeBox P D ε (ε ^ 9) j).card = t.count j)
      then (-1 : ℝ) ^ t.length *
        signedSmallWeight upper P D ε t.length
          ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
      else 0 := by
  rw [signedFamilyTerm, wu1729_wuArithmeticScalarValueLiLiuPrereqWFSignedFamily, smul_eq_mul, geometricBoxTerm,
    smallWeight_boxProduct_squarefree_eq_indicator t.toFinset
      (geometricPrimeBox P D ε (ε ^ 9)) t.count
      (fun _ _ _ _ hij => geometricPrimeBox_disjoint P hD (pow_nonneg hε _) hij)
      (geometricSmallPrimes P D ε) (signedSmallWeight upper P D ε t.length)
      (geometricSmallPrimes_disjoint P hD (pow_nonneg hε _) _)
      (signedSmallWeight_primeSupported upper P D ε t.length) hn]
  split_ifs <;> simp

theorem geometricLower_strictMono {D ε θ : ℝ}
    (hD : 1 < D) (hε : 0 < ε) (hθ : 0 < θ) :
    StrictMono (geometricLower D ε θ) := by
  intro i j hij
  apply Real.rpow_lt_rpow_of_exponent_lt hD
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith) hij) (sq_pos_of_pos hε)

theorem geometric_boxLabel_monotoneOn (P S : Finset ℕ) {D ε θ : ℝ}
    (label : ℕ → ℕ) (hD : 1 ≤ D) (hθ : 0 ≤ θ)
    (hlabel : ∀ p ∈ S, p ∈ geometricPrimeBox P D ε θ (label p)) :
    ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q := by
  intro p hp q hq hpq
  by_contra h
  have hqp : label q + 1 ≤ label p := by omega
  have hlo := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p hp)).2.2.1
  have hhi := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel q hq)).2.2.2
  have hm := geometricLower_monotone (ε := ε) hD hθ hqp
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  linarith

theorem signedTagAccepted_boxProfile_iff (upper : Bool) (label : ℕ → ℕ)
    (b c : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q)
    (hbmono : Monotone b) (hbinj : Function.Injective b)
    (hone : ∀ p ∈ S, 1 ≤ b (label p))
    (hhead : ∀ p ∈ S, b (label p) ^ 2 < D)
    (hbc : ∀ p ∈ S, b (label p) ≤ c (label p)) :
    SignedTagAccepted upper b c D (boxProfile label S) ↔
      if LooseSign upper S.card then RoundedSupport upper (fun p => b (label p)) D S
      else TightRoundedSupport upper (fun p => b (label p)) (fun p => c (label p)) D S := by
  have hbase : Admissible upper b D (boxProfile label S) ↔
      RoundedSetAdmissible upper (fun p => b (label p)) D S := by
    rw [boxProfile_eq_map_sort label S hmono, admissible_map_iff]
    exact (roundedSetAdmissible_iff_admissible hone
      (fun p hp q hq hpq => hbmono (hmono p hp q hq hpq)) hhead).symm
  have hnodup : (boxProfile label S).Nodup ↔
      Set.InjOn (fun p => b (label p)) (↑S : Set ℕ) := by
    rw [boxProfile_nodup_iff]
    constructor
    · intro h p hp q hq heq
      exact h hp hq (hbinj heq)
    · intro h p hp q hq heq
      exact h hp hq (congrArg b heq)
  rw [SignedTagAccepted, boxProfile_length, hbase]
  by_cases hloose : LooseSign upper S.card
  · rw [ite_eq_left hloose, ite_eq_left hloose, boxProfile_prod, RoundedSupport]
    exact and_comm
  · rw [ite_eq_right hloose, ite_eq_right hloose, hnodup, TightRoundedSupport,
      ← roundedSupport_boxProfile_iff upper label c D S hmono]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(roundedSupport_mono (fun p hp => (by norm_num : (0 : ℝ) ≤ 1).trans
        (hone p hp)) hbc h.2).2, h⟩

noncomputable def normalizedSignedSet (upper : Bool) (b c : ℕ → ℝ)
    (D : ℝ) (S : Finset ℕ) : ℝ :=
  if upper then normalizedUpperSet b c D S else normalizedLowerSet b c D S

theorem normalizedSignedSet_eq_profile_indicator (upper : Bool) (label : ℕ → ℕ)
    (b c : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q)
    (hbmono : Monotone b) (hbinj : Function.Injective b)
    (hone : ∀ p ∈ S, 1 ≤ b (label p))
    (hhead : ∀ p ∈ S, b (label p) ^ 2 < D)
    (hbc : ∀ p ∈ S, b (label p) ≤ c (label p)) :
    normalizedSignedSet upper (fun p => b (label p)) (fun p => c (label p)) D S =
      if SignedTagAccepted upper b c D (boxProfile label S)
      then (-1 : ℝ) ^ S.card else 0 := by
  rw [signedTagAccepted_boxProfile_iff upper label b c D S hmono hbmono hbinj
    hone hhead hbc]
  cases upper <;> by_cases heven : Even S.card <;>
    simp [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet, LooseSign,
      heven, neg_one_pow_eq_ite]

theorem signedFamilyAggregate_squarefree_profile (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    signedFamilyAggregate upper P D ε label n =
      if SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
          (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D
          (boxProfile label (n.primeFactors \ geometricSmallPrimes P D ε))
      then (-1 : ℝ) ^ (n.primeFactors \ geometricSmallPrimes P D ε).card *
        signedSmallWeight upper P D ε (n.primeFactors \ geometricSmallPrimes P D ε).card
          ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
      else 0 := by
  let S := n.primeFactors \ geometricSmallPrimes P D ε
  let t₀ := boxProfile label S
  let v := (-1 : ℝ) ^ S.card * signedSmallWeight upper P D ε S.card
    ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
  have hS : S ⊆ P \ geometricSmallPrimes P D ε := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hp).1,
      (Finset.mem_sdiff.mp hp).2⟩
  have hterm : ∀ t ∈ signedTags upper P D ε label,
      signedFamilyTerm upper P D ε t n = if t = t₀ then v else 0 := by
    intro t ht
    have htimage := (Finset.mem_filter.mp ht).1
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp htimage
    rw [signedFamilyTerm_squarefree upper P _ hD hε hn]
    simp only [boxProfile_matches_iff label (geometricPrimeBox P D ε (ε ^ 9))
        (geometricSmallPrimes P D ε) n.primeFactors _ (boxProfile_pairwise _ _)
        (fun _ _ hij => geometricPrimeBox_disjoint P hD (pow_nonneg hε _) hij)
        (fun j => by
          simpa using (geometricSmallPrimes_disjoint (ε := ε) P hD
            (pow_nonneg hε 9) {j}))
        (fun p hp => hlabel p (hS hp))]
    change (if boxProfile label T = t₀ then _ else 0) =
      if boxProfile label T = t₀ then v else 0
    split_ifs with heq
    · rw [heq]
      simp only [t₀, boxProfile_length, v]
    · rfl
  rw [signedFamilyAggregate_apply, Finset.sum_congr rfl hterm]
  have ht₀ : t₀ ∈ ((P \ geometricSmallPrimes P D ε).powerset.image (boxProfile label)) :=
    Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩
  simp only [Finset.sum_ite_eq', signedTags, Finset.mem_filter, ht₀, true_and]
  rfl

theorem signedFamilyAggregate_squarefree_normalized (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    signedFamilyAggregate upper P D ε label n =
      normalizedSignedSet upper (fun p => geometricLower D ε (ε ^ 9) (label p))
        (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D
        (n.primeFactors \ geometricSmallPrimes P D ε) *
      signedSmallWeight upper P D ε (n.primeFactors \ geometricSmallPrimes P D ε).card
        ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id) := by
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  let S := n.primeFactors \ geometricSmallPrimes P D ε
  have hS : S ⊆ P \ geometricSmallPrimes P D ε := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hp).1,
      (Finset.mem_sdiff.mp hp).2⟩
  have hnorm := normalizedSignedSet_eq_profile_indicator upper label
    (geometricLower D ε (ε ^ 9)) (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D S
    (geometric_boxLabel_monotoneOn P S label hD1 hθ (fun p hp => hlabel p (hS hp)))
    (geometricLower_monotone hD1 hθ)
    (geometricLower_strictMono (by linarith) hε (pow_pos hε _)).injective
    (fun _ _ => geometricLower_one_le hD1 hθ _)
    (fun p hp => hhead p (hS hp))
    (fun p _ => geometricLower_monotone (ε := ε) hD1 hθ (Nat.le_succ (label p)))
  simp only [geometricLower_succ hD0] at hnorm
  rw [signedFamilyAggregate_squarefree_profile upper P label hD1 hε.le hlabel hn hsub]
  change _ = normalizedSignedSet _ _ _ _ S * _
  rw [hnorm]
  simp only [← geometricLower_succ hD0]
  split_ifs <;> simp [S]

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFZeroDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset

open scoped Classical

noncomputable def nonzeroDensityPrimes (B : Finset ℕ) (g : ℕ → ℝ) : Finset ℕ :=
  B.filter (fun p => g p ≠ 0)

theorem nonzeroDensityPrimes_subset (B : Finset ℕ) (g : ℕ → ℝ) :
    nonzeroDensityPrimes B g ⊆ B := Finset.filter_subset _ _

theorem nonzeroDensityPrimes_pos {B : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1) :
    ∀ p ∈ nonzeroDensityPrimes B g, 0 < g p ∧ g p < 1 := by
  intro p hp
  obtain ⟨hpB, hp0⟩ := Finset.mem_filter.mp hp
  exact ⟨lt_of_le_of_ne (hg p hpB).1 (Ne.symm hp0), (hg p hpB).2⟩

theorem density_product_zero_of_not_subset {B s : Finset ℕ} {g : ℕ → ℝ}
    (hs : s ⊆ B) (hn : ¬s ⊆ nonzeroDensityPrimes B g) :
    ∏ p ∈ s, g p = 0 := by
  obtain ⟨p, hp, hpn⟩ := Finset.not_subset.mp hn
  have hp0 : g p = 0 := by
    simpa only [nonzeroDensityPrimes, Finset.mem_filter, hs hp, true_and,
      not_not] using hpn
  exact Finset.prod_eq_zero hp hp0

theorem subsetDensity_delete_zero (c : Finset ℕ → ℝ) (B : Finset ℕ) (g : ℕ → ℝ) :
    (∑ s ∈ (nonzeroDensityPrimes B g).powerset, c s * ∏ p ∈ s, g p) =
      ∑ s ∈ B.powerset, c s * ∏ p ∈ s, g p := by
  apply Finset.sum_subset
    (Finset.powerset_mono.mpr (nonzeroDensityPrimes_subset B g))
  intro s hs hsn
  rw [density_product_zero_of_not_subset (Finset.mem_powerset.mp hs)
    (by simpa only [Finset.mem_powerset] using hsn), mul_zero]

theorem lowerSetDensity_delete_zero (L : ℝ) (B : Finset ℕ) (g : ℕ → ℝ) :
    lowerSetDensity L g (nonzeroDensityPrimes B g) = lowerSetDensity L g B :=
  subsetDensity_delete_zero (setWeight L) B g

theorem upperSetDensity_delete_zero (L : ℝ) (B : Finset ℕ) (g : ℕ → ℝ) :
    upperSetDensity L g (nonzeroDensityPrimes B g) = upperSetDensity L g B :=
  subsetDensity_delete_zero (upperSetWeight L) B g

theorem eulerProduct_delete_zero (B : Finset ℕ) (g : ℕ → ℝ) :
    (∏ p ∈ nonzeroDensityPrimes B g, (1 - g p)) =
      ∏ p ∈ B, (1 - g p) := by
  apply Finset.prod_subset (nonzeroDensityPrimes_subset B g)
  intro p hp hpn
  have hp0 : g p = 0 := by
    simpa only [nonzeroDensityPrimes, Finset.mem_filter, hp, true_and,
      not_not] using hpn
  simp only [hp0, sub_zero]

theorem dimensionOneProductBound_delete_zero {P : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
    (h : DimensionOneProductBound P g K) :
    DimensionOneProductBound (nonzeroDensityPrimes P g) g K := by
  intro w z hw hwz
  have heq : (nonzeroDensityPrimes P g).filter
      (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      nonzeroDensityPrimes
        (P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)) g := by
    ext p
    simp only [nonzeroDensityPrimes, Finset.mem_filter]
    tauto
  rw [heq, Finset.prod_inv_distrib, eulerProduct_delete_zero,
    ← Finset.prod_inv_distrib]
  exact h w z hw hwz

theorem dimensionOneProductBound_truncate {P : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
    (h : DimensionOneProductBound P g K) (hK : 0 ≤ K) (u : ℝ) :
    DimensionOneProductBound
      (P.filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u)) g K := by
  intro w z hw hwz
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hzlog : Real.log w ≤ Real.log z :=
    Real.log_le_log (by linarith) hwz.le
  have hfactor : 1 ≤ 1 + K / Real.log w :=
    le_add_of_nonneg_right (div_nonneg hK hwlog.le)
  by_cases hwu : w < u
  · have hwm : w < min z u := lt_min hwz hwu
    have heq : (P.filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u)).filter
        (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
        P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < min z u) := by
      ext p
      simp only [Finset.mem_filter, lt_min_iff]
      tauto
    rw [heq]
    exact (h w (min z u) hw hwm).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by linarith) (min_le_left z u)) hwlog.le)
        (zero_le_one.trans hfactor))
  · have heq : (P.filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u)).filter
        (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨⟨_, _, hpu⟩, _, hwp, _⟩ := Finset.mem_filter.mp hp |>.imp_left
        (fun ht => Finset.mem_filter.mp ht)
      exact hwu (hwp.trans_lt hpu)
    rw [heq, Finset.prod_empty]
    have hratio : 1 ≤ Real.log z / Real.log w := (one_le_div hwlog).mpr hzlog
    exact one_le_mul_of_one_le_of_one_le hratio hfactor

theorem weightDensities_delete_zero (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p ∈ B, p.Prime) {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    (∑ d ∈ ((nonzeroDensityPrimes B g).prod id).divisors,
      lowerWeight ((nonzeroDensityPrimes B g).prod id) L d * g d) =
        ∑ d ∈ (B.prod id).divisors, lowerWeight (B.prod id) L d * g d ∧
    (∑ d ∈ ((nonzeroDensityPrimes B g).prod id).divisors,
      upperWeight ((nonzeroDensityPrimes B g).prod id) L d * g d) =
        ∑ d ∈ (B.prod id).divisors, upperWeight (B.prod id) L d * g d := by
  have hT : ∀ p ∈ nonzeroDensityPrimes B g, p.Prime :=
    fun p hp => hB p (nonzeroDensityPrimes_subset B g hp)
  have hpfB : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod hB
  have hpfT : ((nonzeroDensityPrimes B g).prod id).primeFactors =
      nonzeroDensityPrimes B g := by
    simpa only [id_eq] using Nat.primeFactors_prod hT
  rw [lowerWeight_density_eq_setDensity L hg (primeProduct_squarefree _ hT),
    lowerWeight_density_eq_setDensity L hg (primeProduct_squarefree _ hB),
    upperWeight_density_eq_setDensity L hg (primeProduct_squarefree _ hT),
    upperWeight_density_eq_setDensity L hg (primeProduct_squarefree _ hB), hpfB, hpfT]
  exact ⟨lowerSetDensity_delete_zero L B g, upperSetDensity_delete_zero L B g⟩

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFRounding

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset

open scoped Classical

theorem nat_lt_real_iff_lt_ceil (n : ℕ) (L : ℝ) :
    (n : ℝ) < L ↔ (n : ℝ) < (⌈L⌉₊ : ℝ) := by
  rw [Nat.cast_lt]
  exact Nat.lt_ceil.symm

theorem integer_cubic_lt_ceil (m p : ℕ) (L : ℝ) (k : ℕ) :
    (m : ℝ) * (p : ℝ) ^ k < L ↔
      (m : ℝ) * (p : ℝ) ^ k < (⌈L⌉₊ : ℝ) := by
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    nat_lt_real_iff_lt_ceil (m * p ^ k) L

theorem lowerAdmissibleSet_ceil (L : ℝ) (s : Finset ℕ) :
    LowerAdmissibleSet (⌈L⌉₊ : ℝ) s ↔ LowerAdmissibleSet L s := by
  unfold LowerAdmissibleSet
  simp only [← integer_cubic_lt_ceil]

theorem upperAdmissibleSet_ceil (L : ℝ) (s : Finset ℕ) :
    UpperAdmissibleSet (⌈L⌉₊ : ℝ) s ↔ UpperAdmissibleSet L s := by
  unfold UpperAdmissibleSet
  simp only [← integer_cubic_lt_ceil]

theorem lowerWeight_ceil (M : ℕ) (L : ℝ) :
    lowerWeight M (⌈L⌉₊ : ℝ) = lowerWeight M L := by
  ext n
  simp only [lowerWeight_apply, lowerAdmissibleSet_ceil, ← nat_lt_real_iff_lt_ceil]

theorem upperWeight_ceil (M : ℕ) (L : ℝ) :
    upperWeight M (⌈L⌉₊ : ℝ) = upperWeight M L := by
  ext n
  simp only [upperWeight_apply, upperAdmissibleSet_ceil, ← nat_lt_real_iff_lt_ceil]

noncomputable def roundedSieveCoordinate (L u : ℝ) : ℝ :=
  Real.log (⌈L⌉₊ : ℝ) / Real.log u

theorem roundedSieveCoordinate_pos {L u : ℝ} (hL : 1 < L) (hu : 1 < u) :
    0 < roundedSieveCoordinate L u :=
  div_pos (Real.log_pos (hL.trans_le (Nat.le_ceil L))) (Real.log_pos hu)

theorem roundedSieveCoordinate_cutoff {L u : ℝ} (hL : 1 < L) (hu : 1 < u) :
    (⌈L⌉₊ : ℝ) ^ (1 / roundedSieveCoordinate L u) = u := by
  have hR : 0 < (⌈L⌉₊ : ℝ) := lt_trans zero_lt_one (hL.trans_le (Nat.le_ceil L))
  have hlog : Real.log (⌈L⌉₊ : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (hL.trans_le (Nat.le_ceil L)))
  rw [Real.rpow_def_of_pos hR]
  unfold roundedSieveCoordinate
  field_simp
  exact Real.exp_log (by linarith)

theorem small_rounded_cutoff_bounds {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 ≤ ⌈D ^ (ε ^ 2)⌉₊ ∧ ⌈D ^ (ε ^ 2)⌉₊ ≤ ⌈D ^ ε⌉₊ := by
  constructor
  · have hu : (1 : ℝ) < D ^ (ε ^ 2) :=
      Real.one_lt_rpow (by linarith) (sq_pos_of_pos hε)
    have hn : 1 < ⌈D ^ (ε ^ 2)⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
    omega
  · exact Nat.ceil_mono
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFParameters

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open Finset

open scoped Classical

theorem dimensionOneProductBound_mono {P : Finset ℕ} {g : ℕ → ℝ} {K K' : ℝ}
    (h : DimensionOneProductBound P g K) (hKK : K ≤ K') :
    DimensionOneProductBound P g K' := by
  intro w z hw hwz
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hzlog : 0 ≤ Real.log z := (Real.log_pos (by linarith)).le
  exact (h w z hw hwz).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hKK hwlog.le))
      (div_nonneg hzlog hwlog.le))

theorem exp_sqrt_max_two_le (K : ℝ) :
    Real.exp (Real.sqrt (max K 2)) ≤
      Real.exp (Real.sqrt 2) * Real.exp (Real.sqrt K) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases le_total K 2 with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg K)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg 2)

theorem log_ceil_rpow_bounds {D ε : ℝ} (hD : 2 ≤ D)
    (hlarge : Real.log 2 ≤ ε * Real.log D) :
    ε * Real.log D ≤ Real.log (⌈D ^ ε⌉₊ : ℝ) ∧
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ 2 * (ε * Real.log D) := by
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < D ^ ε := Real.rpow_pos_of_pos hD0 ε
  have hlogL : Real.log (D ^ ε) = ε * Real.log D := Real.log_rpow hD0 ε
  have hL2 : 2 ≤ D ^ ε := by
    apply (Real.log_le_log_iff (by norm_num) hL0).mp
    simpa only [hlogL] using hlarge
  have hR0 : 0 < (⌈D ^ ε⌉₊ : ℝ) := hL0.trans_le (Nat.le_ceil _)
  have hR2 : (⌈D ^ ε⌉₊ : ℝ) ≤ (D ^ ε) ^ 2 := by
    have hc := Nat.ceil_lt_add_one hL0.le
    nlinarith
  constructor
  · rw [← hlogL]
    exact Real.log_le_log hL0 (Nat.le_ceil _)
  · calc
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ Real.log ((D ^ ε) ^ 2) :=
        Real.log_le_log hR0 hR2
      _ = 2 * (ε * Real.log D) := by rw [Real.log_pow, hlogL]; norm_num

theorem small_roundedSieveCoordinate_bounds {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hlarge : Real.log 2 ≤ ε * Real.log D) :
    1 / ε ≤ roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2)) ∧
      roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2)) ≤ 2 / ε := by
  have hdlog : 0 < Real.log D := Real.log_pos (by linarith)
  have hden : 0 < ε ^ 2 * Real.log D := mul_pos (sq_pos_of_pos hε) hdlog
  obtain ⟨hlo, hup⟩ := log_ceil_rpow_bounds hD hlarge
  unfold roundedSieveCoordinate
  rw [Real.log_rpow (by linarith : 0 < D)]
  constructor
  · apply (le_div_iff₀ hden).mpr
    calc
      1 / ε * (ε ^ 2 * Real.log D) = ε * Real.log D := by field_simp
      _ ≤ Real.log (⌈D ^ ε⌉₊ : ℝ) := hlo
  · apply (div_le_iff₀ hden).mpr
    calc
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ 2 * (ε * Real.log D) := hup
      _ = 2 / ε * (ε ^ 2 * Real.log D) := by field_simp

theorem small_rounded_power_budget {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hlarge : max (Real.log 2) ((2 / ε) ^ 13) ≤ ε * Real.log D) :
    (roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) ^ 13 ≤
      Real.log (⌈D ^ ε⌉₊ : ℝ) := by
  have hlog := (le_max_left _ _).trans hlarge
  obtain ⟨hlo, hup⟩ := small_roundedSieveCoordinate_bounds hD hε hlog
  calc
    (roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) ^ 13 ≤ (2 / ε) ^ 13 :=
      pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ 1 / ε).trans hlo) hup 13
    _ ≤ ε * Real.log D := (le_max_right _ _).trans hlarge
    _ ≤ Real.log (⌈D ^ ε⌉₊ : ℝ) := (log_ceil_rpow_bounds hD hlog).1

theorem moving_envelope_le_exp_one {t s : ℝ} (hs : 0 < s) (ht : s ^ 13 ≤ t) :
    (1 + s ^ 12 / t) ^ s ≤ Real.exp 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le (pow_pos hs 13) ht
  have hdiv : s ^ 12 / t ≤ 1 / s := by
    apply (div_le_div_iff₀ ht0 hs).mpr
    simpa only [one_mul, ← pow_succ] using ht
  have hbase : 1 + s ^ 12 / t ≤ Real.exp (1 / s) :=
    (add_le_add le_rfl hdiv).trans (by
      simpa only [add_comm] using Real.add_one_le_exp (1 / s))
  calc
    (1 + s ^ 12 / t) ^ s ≤ (Real.exp (1 / s)) ^ s :=
      Real.rpow_le_rpow (by positivity) hbase hs.le
    _ = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp

theorem moving_range_of_power_budget {R s : ℝ} (hR : 0 < R) (hs : 1 ≤ s)
    (hbudget : s ^ 13 ≤ Real.log R) (hlog : Real.exp 1 ≤ Real.log R) :
    s ≤ (Real.log R) ^ (1 / 12 : ℝ) * Real.log (Real.log (27 * R)) := by
  have hs0 : 0 ≤ s := by linarith
  have hpow : s ^ 12 ≤ s ^ 13 := by
    simpa only [mul_one, ← pow_succ] using
      mul_le_mul_of_nonneg_left hs (pow_nonneg hs0 12)
  have hroot := Real.rpow_le_rpow (pow_nonneg hs0 12) (hpow.trans hbudget)
    (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← Real.rpow_natCast_mul hs0 12 (1 / 12)] at hroot
  norm_num at hroot
  have hlog27 : Real.log R ≤ Real.log (27 * R) :=
    Real.log_le_log hR (by linarith)
  have hloglog : 1 ≤ Real.log (Real.log (27 * R)) := by
    have hh := Real.log_le_log (Real.exp_pos 1) (hlog.trans hlog27)
    simpa only [Real.log_exp] using hh
  exact hroot.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hloglog
      (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hlog).le _))

theorem small_rounded_moving_range {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : max (max (Real.log 2) ((2 / ε) ^ 13)) (Real.exp 1) ≤
      ε * Real.log D) :
    let R : ℝ := (⌈D ^ ε⌉₊ : ℝ)
    let s := roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))
    8 < s ∧
      s ≤ (Real.log R) ^ (1 / 12 : ℝ) * Real.log (Real.log (27 * R)) ∧
      (1 + s ^ 12 / Real.log R) ^ s ≤ Real.exp 1 := by
  dsimp only
  have hb := (le_max_left _ _).trans hlarge
  have hl := (le_max_left _ _).trans hb
  obtain ⟨hslo, _⟩ := small_roundedSieveCoordinate_bounds hD hε hl
  have h8 : (8 : ℝ) < 1 / ε := (lt_div_iff₀ hε).mpr (by linarith)
  have hs8 := h8.trans_le hslo
  have hp := small_rounded_power_budget hD hε hb
  have hlog := ((le_max_right _ _).trans hlarge).trans
    (log_ceil_rpow_bounds hD hl).1
  refine ⟨hs8, ?_, moving_envelope_le_exp_one (by linarith) hp⟩
  exact moving_range_of_power_budget
    ((Real.rpow_pos_of_pos (by linarith : 0 < D) ε).trans_le (Nat.le_ceil _))
    (by linarith) hp hlog

theorem small_rounded_decay_bounds {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hlarge : Real.log 2 ≤ ε * Real.log D) :
    Real.exp (-roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) ≤
        Real.exp (-(1 / ε)) ∧
      (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)) := by
  constructor
  · exact Real.exp_le_exp.mpr
      (neg_le_neg (small_roundedSieveCoordinate_bounds hD hε hlarge).1)
  · exact Real.rpow_le_rpow_of_nonpos
      (mul_pos hε (Real.log_pos (by linarith)))
      (log_ceil_rpow_bounds hD hlarge).1 (by norm_num)

theorem small_rounded_error_bound (A B K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hlarge : Real.log 2 ≤ ε * Real.log D) :
    let s := roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))
    A * Real.exp (-s) +
        B * Real.exp (Real.sqrt (max K 2)) * Real.exp (-s) *
          (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
      max A (B * Real.exp (Real.sqrt 2)) *
        (Real.exp (-(1 / ε)) +
          Real.exp (Real.sqrt K - 1 / ε) *
            (ε * Real.log D) ^ (-(1 / 3 : ℝ))) := by
  dsimp only
  obtain ⟨hdec, hlog⟩ := small_rounded_decay_bounds hD hε hlarge
  have hK := exp_sqrt_max_two_le K
  have hAC : A ≤ max A (B * Real.exp (Real.sqrt 2)) := le_max_left _ _
  have hBC : B * Real.exp (Real.sqrt 2) ≤
      max A (B * Real.exp (Real.sqrt 2)) := le_max_right _ _
  have hC : 0 ≤ max A (B * Real.exp (Real.sqrt 2)) := hA.trans hAC
  have hlog0 : 0 ≤ (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_nonneg
      ((mul_pos hε (Real.log_pos (by linarith))).le.trans
        (log_ceil_rpow_bounds hD hlarge).1) _
  rw [mul_add, Real.exp_sub]
  apply add_le_add
  · exact mul_le_mul hAC hdec (Real.exp_pos _).le hC
  · calc
      B * Real.exp (Real.sqrt (max K 2)) *
          Real.exp (-roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) *
          (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
        B * (Real.exp (Real.sqrt 2) * Real.exp (Real.sqrt K)) *
          Real.exp (-(1 / ε)) * (ε * Real.log D) ^ (-(1 / 3 : ℝ)) := by
            apply mul_le_mul _ hlog hlog0
              (mul_nonneg (mul_nonneg hB (by positivity)) (Real.exp_pos _).le)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hK hB) hdec
              (Real.exp_pos _).le (mul_nonneg hB (by positivity))
      _ = (B * Real.exp (Real.sqrt 2)) *
          (Real.exp (Real.sqrt K) / Real.exp (1 / ε)) *
          (ε * Real.log D) ^ (-(1 / 3 : ℝ)) := by
            rw [Real.exp_neg]
            ring
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBC (by positivity))
        exact Real.rpow_nonneg (mul_pos hε (Real.log_pos (by linarith))).le _

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeSieve

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset

open scoped Classical

noncomputable def densityBoundingSieve (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (g : ArithmeticFunction ℝ)
    (hgm : g.IsMultiplicative) (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1) :
    BoundingSieve where
  support := ∅
  prodPrimes := (nonzeroDensityPrimes B g).prod id
  prodPrimes_squarefree := primeProduct_squarefree _
    (fun p hp => hB p (nonzeroDensityPrimes_subset B g hp))
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := g
  nu_mult := hgm
  nu_pos_of_prime := by
    intro p hp hpd
    have hpf : ((nonzeroDensityPrimes B g).prod id).primeFactors =
        nonzeroDensityPrimes B g := by
      simpa only [id_eq] using Nat.primeFactors_prod
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))
    have hmem : p ∈ nonzeroDensityPrimes B g := by
      rw [← hpf, Nat.mem_primeFactors]
      exact ⟨hp, hpd, (primeProduct_squarefree _
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))).ne_zero⟩
    exact (nonzeroDensityPrimes_pos hg p hmem).1
  nu_lt_one_of_prime := by
    intro p hp hpd
    have hpf : ((nonzeroDensityPrimes B g).prod id).primeFactors =
        nonzeroDensityPrimes B g := by
      simpa only [id_eq] using Nat.primeFactors_prod
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))
    have hmem : p ∈ nonzeroDensityPrimes B g := by
      rw [← hpf, Nat.mem_primeFactors]
      exact ⟨hp, hpd, (primeProduct_squarefree _
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))).ne_zero⟩
    exact (nonzeroDensityPrimes_pos hg p hmem).2

variable (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
  (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
  (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1)

@[simp]
theorem densityBoundingSieve_nu :
    (densityBoundingSieve B hB g hgm hg).nu = g := rfl

@[simp]
theorem densityBoundingSieve_primeFactors :
    (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors =
      nonzeroDensityPrimes B g := by
  change ((nonzeroDensityPrimes B g).prod id).primeFactors = _
  simpa only [id_eq] using Nat.primeFactors_prod
    (fun p hp => hB p (nonzeroDensityPrimes_subset B g hp))

theorem densityBoundingSieve_mem_primeFactors (p : ℕ) :
    p ∈ (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors ↔
      p ∈ B ∧ g p ≠ 0 := by
  rw [densityBoundingSieve_primeFactors]
  exact Finset.mem_filter

theorem densityBoundingSieve_prime_lt_ceil {u : ℝ}
    (hcut : ∀ p ∈ B, (p : ℝ) < u) :
    ∀ p ∈ (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors,
      p < ⌈u⌉₊ := by
  intro p hp
  exact Nat.lt_ceil.mpr
    (hcut p ((densityBoundingSieve_mem_primeFactors B hB g hgm hg p).mp hp).1)

theorem densityBoundingSieve_euler :
    (∏ p ∈ (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors,
      (1 - (densityBoundingSieve B hB g hgm hg).nu p)) =
        ∏ p ∈ B, (1 - g p) := by
  rw [densityBoundingSieve_primeFactors, densityBoundingSieve_nu,
    eulerProduct_delete_zero]

theorem densityBoundingSieve_mainSums (L : ℝ) :
    let S := densityBoundingSieve B hB g hgm hg
    S.mainSum (lowerWeight S.prodPrimes (⌈L⌉₊ : ℝ)) =
        ∑ d ∈ (B.prod id).divisors, lowerWeight (B.prod id) L d * g d ∧
    S.mainSum (upperWeight S.prodPrimes (⌈L⌉₊ : ℝ)) =
        ∑ d ∈ (B.prod id).divisors, upperWeight (B.prod id) L d * g d := by
  dsimp only
  rw [lowerWeight_ceil, upperWeight_ceil]
  exact weightDensities_delete_zero B L hB hgm

theorem densityBoundingSieve_mainSums_eq_setDensities (L : ℝ) :
    let S := densityBoundingSieve B hB g hgm hg
    S.mainSum (lowerWeight S.prodPrimes (⌈L⌉₊ : ℝ)) = lowerSetDensity L g B ∧
    S.mainSum (upperWeight S.prodPrimes (⌈L⌉₊ : ℝ)) = upperSetDensity L g B := by
  have hpf : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod hB
  have h := densityBoundingSieve_mainSums B hB g hgm hg L
  rw [lowerWeight_density_eq_setDensity L hgm (primeProduct_squarefree B hB),
    upperWeight_density_eq_setDensity L hgm (primeProduct_squarefree B hB), hpf] at h
  exact h

theorem densityBoundingSieve_dimensionOne {K : ℝ}
    (hdim : DimensionOneProductBound B g K) :
    DimensionOneProductBound
      (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors
      (densityBoundingSieve B hB g hgm hg).nu K := by
  rw [densityBoundingSieve_primeFactors, densityBoundingSieve_nu]
  exact dimensionOneProductBound_delete_zero hdim

theorem densityBoundingSieve_localProduct {K : ℝ} (hK : 0 ≤ K)
    (hdim : DimensionOneProductBound B g K) :
    let S := densityBoundingSieve B hB g hgm hg
    ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      (∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - S.nu p)⁻¹) ≤
          Real.log z / Real.log w * (1 + K / Real.log w) := by
  dsimp only
  intro w z hw hwz
  obtain rfl | hwz := hwz.eq_or_lt
  · have hE :
        (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ hp
      exact not_lt_of_ge hp.1 hp.2
    have hlog : 0 < Real.log w := Real.log_pos (by linarith)
    rw [hE, Finset.prod_empty, div_self hlog.ne', one_mul]
    exact le_add_of_nonneg_right (div_nonneg hK hlog.le)
  · have hfilter :
        (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors.filter
          (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
        (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right (fun hp =>
        and_iff_right (Nat.prime_of_mem_primeFactors hp))
    rw [← hfilter]
    exact densityBoundingSieve_dimensionOne B hB g hgm hg hdim w z hw hwz

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeCoefficients

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset

open scoped Classical

theorem lowerAdmissibleSet_iff_natCeil (L : ℝ) (s : Finset ℕ) :
    LowerAdmissibleSet L s ↔
      ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
        (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < ⌈L⌉₊ := by
  simp only [LowerAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow]

theorem setWeight_eq_natCeil_tests (L : ℝ) (s : Finset ℕ) :
    setWeight L s =
      if s.prod id < ⌈L⌉₊ ∧
          (∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
            (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < ⌈L⌉₊)
      then if Even s.card then 1 else -1
      else 0 := by
  simp only [setWeight, lowerAdmissibleSet_iff_natCeil, Nat.lt_ceil]

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end
