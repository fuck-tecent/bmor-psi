import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeExternalPartition
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.JacobiFamilyMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetProducts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Mathlib.Data.Nat.ChineseRemainder
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CommonCenterLiftBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedBulkCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantIntervalBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem smoothGiant_nonzero_in_log_cell (φ : ℝ → ℝ) (G : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (p : ℕ) (hp : 0 < p)
    (hφ : φ (Real.log p - G) ≠ 0) :
    p ∈ Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊ := by
  have hh : |Real.log p - G| < 1 := by
    by_contra h
    exact hφ (hout _ (le_of_not_gt h))
  have hh' := abs_lt.mp hh
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply Finset.mem_Ioc.mpr
  constructor
  · apply (Nat.floor_lt (Real.exp_nonneg _)).mpr
    exact (Real.lt_log_iff_exp_lt hp').mp (by linarith)
  · apply Nat.le_floor
    exact (Real.log_le_iff_le_exp hp').mp (by linarith)


theorem smoothGiant_unnormalized_interval (φ : ℝ → ℝ) (G : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (F : ℕ → ℂ) :
    (∑ p ∈ smoothGiantPrimeRange G,
      (φ (Real.log p - G) : ℂ) * F p * ((p : ℝ)⁻¹ : ℂ)) =
    complexPrimeInterval 1 0 (G - 1) (G + 1)
      (fun x => (φ (x - G) : ℂ) * F ⌊Real.exp x⌋₊) := by
  let Q := (Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊).filter Nat.Prime
  have hQP : Q ⊆ smoothGiantPrimeRange G := by
    intro p hp
    obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hprime.pos, ?_⟩, hprime⟩
    have hu : (p : ℝ) ≤ Real.exp (G + 1) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2).trans (Nat.floor_le (Real.exp_nonneg _))
    exact_mod_cast hu.trans (Nat.le_ceil (Real.exp (G + 1)))
  have hs := Finset.sum_subset (f := fun (p : ℕ) =>
    (φ (Real.log p - G) : ℂ) * F p * ((p : ℝ)⁻¹ : ℂ)) hQP (fun p hp hn => by
    have hz : φ (Real.log p - G) = 0 := by
      by_contra hz
      apply hn
      exact Finset.mem_filter.mpr ⟨smoothGiant_nonzero_in_log_cell φ G hout p
        (smoothGiantPrimeRange_prime G p hp).pos hz, smoothGiantPrimeRange_prime G p hp⟩
    simp only [hz, Complex.ofReal_zero, zero_mul])
  rw [← hs]
  dsimp only [Q]
  rw [Finset.sum_filter]
  unfold complexPrimeInterval
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : (0 : ℝ) < p := by
    exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp).1
  simp only [Nat.modEq_one, and_true, Real.exp_log hp', Nat.floor_natCast]


theorem smoothGiantPrior_interval (φ : ℝ → ℝ) (G : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (F : ℕ → ℂ) :
    (∑ p : smoothGiantPrimeRange G,
      (smoothGiantPrior (smoothGiantPrimeRange G) φ G p : ℂ) * F p) =
    (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G) : ℂ) *
      complexPrimeInterval 1 0 (G - 1) (G + 1)
        (fun x => (φ (x - G) : ℂ) * F ⌊Real.exp x⌋₊) := by
  rw [← smoothGiant_unnormalized_interval φ G hout F, Finset.mul_sum]
  have he := Finset.sum_coe_sort (smoothGiantPrimeRange G) (fun p =>
    ((Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G) : ℂ) *
      ((φ (Real.log p - G) : ℂ) * F p * ((p : ℝ)⁻¹ : ℂ))))
  rw [← he]
  apply Finset.sum_congr rfl
  intro p _
  simp only [smoothGiantPrior, Complex.ofReal_div, Complex.ofReal_mul]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantExternalAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem smoothGiantPrior_pair_interval (φ : ℝ → ℝ) (G H : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (F : ℕ → ℕ → ℂ) :
    (∑ q : smoothGiantPrimeRange H,
      (smoothGiantPrior (smoothGiantPrimeRange H) φ H q : ℂ) *
        ∑ p : smoothGiantPrimeRange G,
          (smoothGiantPrior (smoothGiantPrimeRange G) φ G p : ℂ) * F p q) =
    (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G +
      smoothGiantLogNormalizer (smoothGiantPrimeRange H) φ H) : ℂ) *
      complexPrimeInterval 1 0 (H - 1) (H + 1) (fun y =>
        complexPrimeInterval 1 0 (G - 1) (G + 1) (fun x =>
          (φ (x - G) : ℂ) * (φ (y - H) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) := by
  rw [smoothGiantPrior_interval φ H hout (fun q : ℕ =>
    ∑ p : smoothGiantPrimeRange G,
      (smoothGiantPrior (smoothGiantPrimeRange G) φ G p : ℂ) * F p q)]
  have hG (q : ℕ) := smoothGiantPrior_interval φ G hout (fun p => F p q)
  simp_rw [hG]
  have hf : (fun y => (φ (y - H) : ℂ) *
      ((Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G) : ℂ) *
        complexPrimeInterval 1 0 (G - 1) (G + 1)
          (fun x => (φ (x - G) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊))) =
    (fun y => (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G) : ℂ) *
      complexPrimeInterval 1 0 (G - 1) (G + 1)
        (fun x => (φ (x - G) : ℂ) * (φ (y - H) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) := by
    funext y
    rw [show (fun x => (φ (x - G) : ℂ) * (φ (y - H) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊) =
      (fun x => (φ (y - H) : ℂ) * ((φ (x - G) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) from
      funext (fun _ => by ring), complexPrimeInterval_const_mul]
    ring
  rw [hf, complexPrimeInterval_const_mul, Real.exp_add, Complex.ofReal_mul]
  ring

noncomputable def smoothGiantExternalAverage {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (φ : ℝ → ℝ) (G H : ℝ)
    (F : ℤ → (B → A) → ℕ → ℕ → ℂ) : ℂ :=
  ∑ s : transferFrequencyRange N, ∑ y : B → A, ((∏ i, ν i (y i) : ℝ) : ℂ) *
    ∑ q : smoothGiantPrimeRange H, (smoothGiantPrior (smoothGiantPrimeRange H) φ H q : ℂ) *
      ∑ p : smoothGiantPrimeRange G, (smoothGiantPrior (smoothGiantPrimeRange G) φ G p : ℂ) *
        F s.val y p q

theorem smoothGiantExternalAverage_eq {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (φ : ℝ → ℝ) (G H : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (F : ℤ → (B → A) → ℕ → ℕ → ℂ) :
    smoothGiantExternalAverage ν N φ G H F =
      (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G +
        smoothGiantLogNormalizer (smoothGiantPrimeRange H) φ H) : ℂ) *
      primeExternalAverage ν N (G - 1) (G + 1) (H - 1) (H + 1)
        (fun s y x z => (φ (x - G) : ℂ) * (φ (z - H) : ℂ) * F s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊) := by
  unfold smoothGiantExternalAverage primeExternalAverage
  have hp (s : ℤ) (y : B → A) := smoothGiantPrior_pair_interval φ G H hout (F s y)
  simp_rw [hp]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro y _
  ring


theorem smoothGiantExternalAverage_full_cell_bound {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (φ : ℝ → ℝ) (G H E : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (F : ℤ → (B → A) → ℕ → ℕ → ℂ)
    (h : ∀ i j : Bool, ‖primeExternalAverage ν N
      (if i then G else G - 1) ((if i then G else G - 1) + 1)
      (if j then H else H - 1) ((if j then H else H - 1) + 1)
      (fun s y x z => (φ (x - G) : ℂ) * (φ (z - H) : ℂ) *
        F s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)‖ ^ 2 ≤ E) :
    ‖smoothGiantExternalAverage ν N φ G H F‖ ^ 2 ≤
      16 * Real.exp (2 * (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G +
        smoothGiantLogNormalizer (smoothGiantPrimeRange H) φ H)) * E := by
  have hb := primeExternalAverage_full_cell_bound ν N G H E
    (fun s y x z => (φ (x - G) : ℂ) * (φ (z - H) : ℂ) *
      F s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊) h
  rw [smoothGiantExternalAverage_eq ν N φ G H hout F, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
  have he (z : ℝ) : Real.exp z ^ 2 = Real.exp (2 * z) := by
    rw [← Real.exp_nat_mul]
    congr 1
  rw [he]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeExternalLogCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem primeExternalAverage_congr_primes {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w : ℝ)
    (F H : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (h : ∀ s y (p q : ℕ), p.Prime → q.Prime →
      F s y (Real.log p) (Real.log q) = H s y (Real.log p) (Real.log q)) :
    primeExternalAverage ν N u v r w F = primeExternalAverage ν N u v r w H := by
  unfold primeExternalAverage
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg (fun z : ℂ => ((∏ i, ν i (y i) : ℝ) : ℂ) * z)
  unfold complexPrimeInterval
  apply Finset.sum_congr rfl
  intro q _
  simp only [Nat.modEq_one, and_true]
  by_cases hq : q.Prime
  · rw [ite_eq_left hq, ite_eq_left hq]
    apply congrArg (fun z : ℂ => z * ((q : ℝ)⁻¹ : ℂ))
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime
    · rw [ite_eq_left hp, ite_eq_left hp, h s.val y p q hp hq]
    · rw [ite_eq_right hp, ite_eq_right hp]
  · rw [ite_eq_right hq, ite_eq_right hq]

theorem primeExternalAverage_log_cutoff {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w G H : ℝ) (φ : ℝ → ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    primeExternalAverage ν N u v r w (fun s y x z =>
      (positiveLogCutoff φ G ⌊Real.exp x⌋₊ : ℂ) *
        (positiveLogCutoff φ H ⌊Real.exp z⌋₊ : ℂ) *
          F s y (Real.log ⌊Real.exp x⌋₊) (Real.log ⌊Real.exp z⌋₊)) =
    primeExternalAverage ν N u v r w (fun s y x z =>
      (φ (x - G) : ℂ) * (φ (z - H) : ℂ) * F s y x z) := by
  refine primeExternalAverage_congr_primes ν N u v r w _ _ ?_
  intro s y p q hp hq
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  simp only [Real.exp_log hp', Real.exp_log hq', Nat.floor_natCast,
    positiveLogCutoff, hp', hq', ite_true]


theorem smoothGiantExternalAverage_log_cutoff {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (φ : ℝ → ℝ) (G H : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    smoothGiantExternalAverage ν N φ G H
      (fun s y p q => F s y (Real.log p) (Real.log q)) =
      (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G +
        smoothGiantLogNormalizer (smoothGiantPrimeRange H) φ H) : ℂ) *
      primeExternalAverage ν N (G - 1) (G + 1) (H - 1) (H + 1) (fun s y x z =>
        (positiveLogCutoff φ G ⌊Real.exp x⌋₊ : ℂ) *
          (positiveLogCutoff φ H ⌊Real.exp z⌋₊ : ℂ) *
            F s y (Real.log ⌊Real.exp x⌋₊) (Real.log ⌊Real.exp z⌋₊)) := by
  rw [smoothGiantExternalAverage_eq ν N φ G H hout]
  apply congrArg (fun z : ℂ =>
    (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G +
      smoothGiantLogNormalizer (smoothGiantPrimeRange H) φ H) : ℂ) * z)
  refine primeExternalAverage_congr_primes ν N (G - 1) (G + 1) (H - 1) (H + 1) _ _ ?_
  intro s y p q hp hq
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  simp only [Real.exp_log hp', Real.exp_log hq', Nat.floor_natCast,
    positiveLogCutoff, hp', hq', ite_true]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeProductMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem inverse_choose_le (J k : ℕ) (hk : 1 ≤ k) (hsize : 2 * k ^ 2 ≤ J) :
    ((J.choose k : ℝ))⁻¹ ≤ 2 * (k.factorial : ℝ) / (J : ℝ) ^ k := by
  have hJ : 0 < J := by nlinarith
  have hkJ : k ≤ J := by nlinarith
  have hp : J ^ k = J * J ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hb := pow_le_descFactorial_add J hJ k
  have hloss := Nat.mul_le_mul_right (J ^ (k - 1)) hsize
  have hbound : J ^ k ≤ 2 * J.descFactorial k := by nlinarith
  have hchoose : (0 : ℝ) < J.choose k := by exact_mod_cast Nat.choose_pos hkJ
  have hJpow : (0 : ℝ) < (J : ℝ) ^ k := by positivity
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ hchoose hJpow).mpr
  have hh : (J : ℝ) ^ k ≤ 2 * ((k.factorial : ℝ) * (J.choose k : ℝ)) := by
    exact_mod_cast (show J ^ k ≤ 2 * (k.factorial * J.choose k) by
      rwa [Nat.descFactorial_eq_factorial_mul_choose] at hbound)
  nlinarith


theorem prime_product_mean_le_odd_sum (P : Finset ℕ) (k Z : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p)
    (hZ : ∀ p ∈ P, p ≤ Z) (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    (P.card.choose k : ℝ)⁻¹ * (∑ m ∈ primeSubsetProducts P k, F m) ≤
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ Finset.range (Z ^ k + 1), if Odd m then F m else 0) := by
  classical
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hmem := primeSubsetProducts_mem_range P k Z hP hodd hZ
  have hs : primeSubsetProducts P k ⊆ Finset.range (Z ^ k + 1) := by
    intro m hm
    have hh := (Finset.mem_filter.mp (hmem hm)).1
    have hh' := (Finset.mem_Icc.mp hh).2
    exact Finset.mem_range.mpr (by omega)
  have heq : (∑ m ∈ primeSubsetProducts P k, F m) =
      ∑ m ∈ primeSubsetProducts P k, if Odd m then F m else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    have ho := (Finset.mem_filter.mp (hmem hm)).2.1
    simp only [ho, ite_true]
  rw [heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg hs
  intro m hm hnot
  split <;> simp_all


theorem prime_product_family_moment_bound (hB : PublishedBonamiBound)
    {I : Type*} [Fintype I] (P S R : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hR : ∀ s ∈ S, s.primeFactors ⊆ R)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p)
    (U Z k l : ℕ) (hU : ∀ s ∈ S, s ≤ U) (hZ : ∀ p ∈ P, p ≤ Z)
    (hl : 0 < l) (hk : 1 ≤ k) (hsize : 2 * k ^ 2 ≤ P.card)
    (b : I → S → ℂ) (pick : ℕ → I) (E A : ℝ)
    (henergy : ∀ i, (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b i s‖ ^ 2) ≤ E)
    (hmass : ∀ i, (∑ s : S, ‖b i s‖) ≤ A) :
    (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, b (pick m) s * (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
      (2 * (k.factorial : ℝ) / (P.card : ℝ) ^ k) *
        ((Fintype.card I : ℝ) * (2 : ℝ) ^ (2 * l) *
          (((Z ^ k + 1 : ℕ) : ℝ) * E ^ l +
            (8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l))) := by
  classical
  have hdom := prime_product_mean_le_odd_sum P k Z hP hodd hZ
    (fun m => ‖∑ s : S, b (pick m) s * (realJacobi s.val m : ℂ)‖ ^ (2 * l))
    (fun _ => by positivity)
  have hm := complex_odd_jacobi_chosen_moment_bound hB R S hS hR U (Z ^ k + 1) l
    hU hl b pick E A henergy hmass
  have hoddnonneg : 0 ≤ ∑ m ∈ Finset.range (Z ^ k + 1),
      if Odd m then ‖∑ s : S, b (pick m) s * (realJacobi s.val m : ℂ)‖ ^ (2 * l) else 0 := by
    apply Finset.sum_nonneg
    intro m hm
    split <;> positivity
  exact hdom.trans ((mul_le_mul_of_nonneg_right (inverse_choose_le P.card k hk hsize)
    hoddnonneg).trans (mul_le_mul_of_nonneg_left hm (by positivity)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeProductNormTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem prime_product_family_norm_transfer (hB : PublishedBonamiBound)
    {I : Type*} [Fintype I] (P S R : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hR : ∀ s ∈ S, s.primeFactors ⊆ R)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p)
    (U Z k l : ℕ) (hU : ∀ s ∈ S, s ≤ U) (hZ : ∀ p ∈ P, p ≤ Z)
    (hl : 0 < l) (hk : 1 ≤ k) (hsize : 2 * k ^ 2 ≤ P.card)
    (b : I → S → ℂ) (pick : ℕ → I) (E A B δ : ℝ)
    (hE : 0 ≤ E) (hB0 : 0 ≤ B) (hδ : 0 ≤ δ)
    (henergy : ∀ i, (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b i s‖ ^ 2) ≤ E)
    (hmass : ∀ i, (∑ s : S, ‖b i s‖) ≤ A)
    (hsquare : (2 * (k.factorial : ℝ) / (P.card : ℝ) ^ k) *
      ((Fintype.card I : ℝ) * (2 : ℝ) ^ (2 * l)) * ((Z ^ k + 1 : ℕ) : ℝ) ≤ B ^ (2 * l))
    (hnonsquare : (2 * (k.factorial : ℝ) / (P.card : ℝ) ^ k) *
      ((Fintype.card I : ℝ) * (2 : ℝ) ^ (2 * l)) *
      ((8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l)) ≤ δ ^ (2 * l)) :
    (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, b (pick m) s * (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
      (B * Real.sqrt E + δ) ^ (2 * l) := by
  have hm := prime_product_family_moment_bound hB P S R hS hR hP hodd U Z k l hU hZ
    hl hk hsize b pick E A henergy hmass
  have hpow : (Real.sqrt E) ^ (2 * l) = E ^ l := by
    rw [pow_mul, Real.sq_sqrt hE]
  apply hm.trans
  calc
    _ = ((2 * (k.factorial : ℝ) / (P.card : ℝ) ^ k) *
          ((Fintype.card I : ℝ) * (2 : ℝ) ^ (2 * l)) * ((Z ^ k + 1 : ℕ) : ℝ)) * E ^ l +
        ((2 * (k.factorial : ℝ) / (P.card : ℝ) ^ k) *
          ((Fintype.card I : ℝ) * (2 : ℝ) ^ (2 * l)) *
          ((8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l))) := by ring
    _ ≤ B ^ (2 * l) * E ^ l + δ ^ (2 * l) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hsquare (pow_nonneg hE _)) hnonsquare
    _ = (B * Real.sqrt E) ^ (2 * l) + δ ^ (2 * l) := by rw [mul_pow, hpow]
    _ ≤ _ := pow_add_pow_le (mul_nonneg hB0 (Real.sqrt_nonneg E)) hδ (by omega)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeTupleTranslation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def primeTupleSet (P : Finset ℕ) {k : ℕ} (e : Fin k ↪ P) : Finset ℕ :=
  Finset.univ.image (fun i => (e i).val)

theorem primeTupleSet_subset (P : Finset ℕ) {k : ℕ} (e : Fin k ↪ P) :
    primeTupleSet P e ⊆ P := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact (e i).property

theorem primeTupleProduct_eq_set (P : Finset ℕ) {k : ℕ} (e : Fin k ↪ P) :
    primeTupleProduct P e = (primeTupleSet P e).toList.prod := by
  simp only [primeTupleProduct, primeTupleSet, Finset.prod_toList]
  rw [Finset.prod_image]
  intro i _ j _ h
  exact e.injective (Subtype.ext h)

theorem primeTupleProduct_squarefree (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {k : ℕ} (e : Fin k ↪ P) : Squarefree (primeTupleProduct P e) := by
  rw [primeTupleProduct_eq_set]
  exact primeSet_modulus_squarefree _ (fun p hp => hP p (primeTupleSet_subset P e hp))

theorem primeTupleProduct_odd (P : Finset ℕ) (hodd : ∀ p ∈ P, Odd p)
    {k : ℕ} (e : Fin k ↪ P) : Odd (primeTupleProduct P e) := by
  change Odd (∏ i, (e i).val)
  exact Finset.prod_induction _ (fun n => Odd n)
    (fun a b ha hb => ha.mul hb) (by decide) (fun i _ => hodd _ (e i).property)

theorem primeTupleProduct_one_lt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {k : ℕ} (hk : 0 < k) (e : Fin k ↪ P) : 1 < primeTupleProduct P e := by
  have hlow := primeTupleProduct_lower P 2 (fun p hp => (hP p hp).two_le) e
  exact (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2)).trans_le hlow

theorem exists_primeTuple_translation (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {k : ℕ} (e : Fin k ↪ P) (t : ℕ → ℤ) (L : ℕ) [NeZero L]
    (hcop : L.Coprime (primeTupleProduct P e)) :
    let : NeZero (primeTupleProduct P e) := ⟨(primeTupleProduct_pos P hP e).ne'⟩
    ∃ tM : ZMod (primeTupleProduct P e), ∃ h₀ : ℕ, h₀ < L ∧
      (L : ℤ) ∣ (tM.val : ℤ) + (primeTupleProduct P e : ℤ) * h₀ ∧
      ∀ i, (tM.val : ZMod (e i).val) = (t (e i).val : ZMod (e i).val) := by
  intro _
  let a (i : Fin k) := (t (e i).val : ZMod (e i).val).val
  have hn (i : Fin k) (_hi : i ∈ (Finset.univ : Finset (Fin k))) : (e i).val ≠ 0 :=
    (hP _ (e i).property).ne_zero
  have hpair : Set.Pairwise (Finset.univ : Finset (Fin k))
      (fun i j => (e i).val.Coprime (e j).val) := by
    intro i _ j _ hij
    apply (Nat.coprime_primes (hP _ (e i).property) (hP _ (e j).property)).mpr
    intro he
    exact hij (e.injective (Subtype.ext he))
  let z := Nat.chineseRemainderOfFinset a (fun i => (e i).val) Finset.univ hn hpair
  have hz : z.val < primeTupleProduct P e :=
    Nat.chineseRemainderOfFinset_lt_prod a (fun i => (e i).val) hn hpair
  let tM : ZMod (primeTupleProduct P e) := z.val
  have htM : tM.val = z.val := ZMod.val_natCast_of_lt hz
  let r : ZMod L := -(tM.val : ZMod L) * (primeTupleProduct P e : ZMod L)⁻¹
  have hu : IsUnit (primeTupleProduct P e : ZMod L) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
  refine ⟨tM, r.val, ZMod.val_lt r, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    change (tM.val : ZMod L) + (primeTupleProduct P e : ZMod L) * r = 0
    dsimp [r]
    rw [mul_comm (-(tM.val : ZMod L)), ← mul_assoc, ZMod.mul_inv_of_unit _ hu]
    ring
  · intro i
    let : NeZero (e i).val := ⟨(hP _ (e i).property).ne_zero⟩
    rw [htM]
    have hh := (ZMod.natCast_eq_natCast_iff z.val (a i) (e i).val).mpr
      (z.property i (Finset.mem_univ _))
    change (z.val : ZMod (e i).val) = ((t (e i).val : ZMod (e i).val).val : ZMod (e i).val) at hh
    simpa only [ZMod.natCast_zmod_val] using hh

theorem jacobi_primeTuple_translation (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {k : ℕ} (e : Fin k ↪ P) (t : ℕ → ℤ) (tM n : ℤ)
    (ht : ∀ i, (tM : ZMod (e i).val) = (t (e i).val : ZMod (e i).val)) :
    (jacobiSym (n - tM) (primeTupleProduct P e) : ℝ) =
      ∏ i, (jacobiSym (n - t (e i).val) (e i).val : ℝ) := by
  rw [primeTupleProduct_eq_set]
  simp only [Finset.prod_toList]
  rw [jacobi_product_right _ _ (fun p hp =>
    (hP p (primeTupleSet_subset P e hp)).ne_zero), Int.cast_prod]
  unfold primeTupleSet
  rw [Finset.prod_image (fun i _ j _ h => e.injective (Subtype.ext h))]
  apply Finset.prod_congr rfl
  intro i _
  let : NeZero (e i).val := ⟨(hP _ (e i).property).ne_zero⟩
  have hh : ((n - tM : ℤ) : ZMod (e i).val) = ((n - t (e i).val : ℤ) : ZMod (e i).val) := by
    simp only [Int.cast_sub, ht i]
  have he := congrArg (jacobiCharacter (e i).val) hh
  simpa only [jacobiCharacter_intCast] using he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeProductTranslations.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem exists_primeSet_translation (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime)
    (t : ℕ → ℤ) (L : ℕ) [NeZero L] (hcop : L.Coprime U.toList.prod) :
    ∃ τ h₀ : ℕ, τ < U.toList.prod ∧ h₀ < L ∧
      (L : ℤ) ∣ (τ : ℤ) + (U.toList.prod : ℤ) * h₀ ∧
      ∀ p ∈ U, (τ : ZMod p) = (t p : ZMod p) := by
  let a (p : ℕ) := (t p : ZMod p).val
  have hn : ∀ p ∈ U, p ≠ 0 := fun p hp => (hU p hp).ne_zero
  have hpair : Set.Pairwise U Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hU p hp) (hU q hq)).mpr hpq
  let z := Nat.chineseRemainderOfFinset a id U hn hpair
  have hz : z.val < U.toList.prod := by
    simpa only [Finset.prod_toList, id_eq] using Nat.chineseRemainderOfFinset_lt_prod a id hn hpair
  let r : ZMod L := -(z.val : ZMod L) * (U.toList.prod : ZMod L)⁻¹
  have hu : IsUnit (U.toList.prod : ZMod L) := (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
  refine ⟨z.val, r.val, hz, ZMod.val_lt r, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    change (z.val : ZMod L) + (U.toList.prod : ZMod L) * r = 0
    dsimp [r]
    rw [mul_comm (-(z.val : ZMod L)), ← mul_assoc, ZMod.mul_inv_of_unit _ hu]
    ring
  · intro p hp
    let : NeZero p := ⟨hn p hp⟩
    have hh := (ZMod.natCast_eq_natCast_iff z.val (a p) p).mpr (z.property p hp)
    simpa only [a, ZMod.natCast_zmod_val] using hh


theorem exists_primeProduct_translations (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k L : ℕ) [NeZero L] (t : ℕ → ℤ)
    (hcop : ∀ M ∈ primeSubsetProducts P k, L.Coprime M) :
    ∃ τ h₀ : ℕ → ℕ, ∀ M ∈ primeSubsetProducts P k,
      τ M < M ∧ h₀ M < L ∧ (L : ℤ) ∣ (τ M : ℤ) + (M : ℤ) * h₀ M ∧
      ∀ p ∈ M.primeFactors, (τ M : ZMod p) = (t p : ZMod p) := by
  have hex (M : ℕ) : ∃ a b : ℕ, M ∈ primeSubsetProducts P k →
      a < M ∧ b < L ∧ (L : ℤ) ∣ (a : ℤ) + (M : ℤ) * b ∧
      ∀ p ∈ M.primeFactors, (a : ZMod p) = (t p : ZMod p) := by
    by_cases hM : M ∈ primeSubsetProducts P k
    · obtain ⟨U, hU, hprod⟩ := Finset.mem_image.mp hM
      have hUP := (Finset.mem_powersetCard.mp hU).1
      have hp : ∀ p ∈ U, p.Prime := fun p hp => hP p (hUP hp)
      have hprod' : U.toList.prod = M := by simpa only [Finset.prod_toList] using hprod
      obtain ⟨a, b, ha, hb, hd, hc⟩ := exists_primeSet_translation U hp t L
        (by simpa only [hprod'] using hcop M hM)
      refine ⟨a, b, fun _ => ⟨?_, hb, ?_, ?_⟩⟩
      · simpa only [hprod'] using ha
      · simpa only [hprod'] using hd
      · have hf : M.primeFactors = U := by rw [← hprod, Nat.primeFactors_prod hp]
        simpa only [hf] using hc
    · exact ⟨0, 0, fun h => (hM h).elim⟩
  choose τ h₀ hh using hex
  exact ⟨τ, h₀, hh⟩

theorem primeTupleProduct_mem (P : Finset ℕ) {k : ℕ} (e : Fin k ↪ P) :
    primeTupleProduct P e ∈ primeSubsetProducts P k := by
  apply Finset.mem_image.mpr
  refine ⟨primeTupleSet P e, Finset.mem_powersetCard.mpr ⟨primeTupleSet_subset P e, ?_⟩, ?_⟩
  · have hc : (primeTupleSet P e).card = (Finset.univ : Finset (Fin k)).card := by
      apply Finset.card_image_iff.mpr
      intro i _ j _ he
      exact e.injective (Subtype.ext he)
    simpa only [Finset.card_univ, Fintype.card_fin] using hc
  · simpa only [Finset.prod_toList] using (primeTupleProduct_eq_set P e).symm

theorem primeTuple_member_primeFactors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {k : ℕ} (e : Fin k ↪ P) (i : Fin k) : (e i).val ∈ (primeTupleProduct P e).primeFactors := by
  rw [primeTupleProduct_eq_set, Finset.prod_toList,
    Nat.primeFactors_prod (fun p hp => hP p (primeTupleSet_subset P e hp))]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeTupleAverages.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem distinct_tuple_statistic_sum {A : Type*} [Fintype A] [DecidableEq A]
    (k : ℕ) (F : Finset A → ℝ) :
    (∑ e : Fin k ↪ A, F (tupleImage e)) =
      (k.factorial : ℝ) * ∑ U ∈ (Finset.univ : Finset A).powersetCard k, F U := by
  have hmaps (e : Fin k ↪ A) (_ : e ∈ (Finset.univ : Finset (Fin k ↪ A))) :
      tupleImage e ∈ (Finset.univ : Finset A).powersetCard k := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    have hc : (Finset.univ.image e).card = (Finset.univ : Finset (Fin k)).card :=
      Finset.card_image_iff.mpr e.injective.injOn
    simpa only [tupleImage, Finset.card_univ, Fintype.card_fin] using hc
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  calc
    _ = ∑ _e ∈ (Finset.univ : Finset (Fin k ↪ A)).filter (fun e => tupleImage e = U), F U := by
      apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
    _ = _ := by
      rw [Finset.sum_const]
      have hc : ((Finset.univ : Finset (Fin k ↪ A)).filter
          (fun e => tupleImage e = U)).card = k.factorial := by
        simpa only [Fintype.card_subtype] using
          card_tupleImage_fiber k U (Finset.mem_powersetCard.mp hU).2
      rw [hc, nsmul_eq_mul]

theorem primeTuple_statistic_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (f : ℕ → ℝ) :
    (∑ e : Fin k ↪ P, f (primeTupleProduct P e)) =
      (k.factorial : ℝ) * ∑ m ∈ primeSubsetProducts P k, f m := by
  have he (e : Fin k ↪ P) : primeTupleProduct P e = ∏ p ∈ tupleImage e, p.val := by
    rw [tupleImage, Finset.prod_image e.injective.injOn]
    rfl
  simp_rw [he]
  rw [distinct_tuple_statistic_sum k (fun U : Finset P => f (∏ p ∈ U, p.val))]
  congr 1
  let emb : P ↪ ℕ := Function.Embedding.subtype _
  have hmap : (Finset.univ : Finset P).map emb = P := by ext p; simp [emb]
  have hs := congrArg (fun R : Finset ℕ => ∑ U ∈ R.powersetCard k, f (∏ p ∈ U, p)) hmap
  simp only [Finset.powersetCard_map, Finset.sum_map] at hs
  change (∑ U ∈ (Finset.univ : Finset P).powersetCard k, f (∏ p ∈ U.map emb, p)) =
    ∑ U ∈ P.powersetCard k, f (∏ p ∈ U, p) at hs
  simp only [Finset.prod_map] at hs
  change (∑ U ∈ (Finset.univ : Finset P).powersetCard k, f (∏ p ∈ U, p.val)) =
    ∑ U ∈ P.powersetCard k, f (∏ p ∈ U, p) at hs
  rw [hs, primeSubsetProducts, Finset.sum_image]
  intro U hU V hV hprod
  exact primeSubset_product_injective P hP
    (Finset.mem_powersetCard.mp hU).1 (Finset.mem_powersetCard.mp hV).1 hprod

theorem primeTuple_uniform_mean (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (f : ℕ → ℝ) :
    (Fintype.card (Fin k ↪ P) : ℝ)⁻¹ * (∑ e : Fin k ↪ P, f (primeTupleProduct P e)) =
      (P.card.choose k : ℝ)⁻¹ * ∑ m ∈ primeSubsetProducts P k, f m := by
  rw [primeTuple_statistic_sum P hP k f, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [mul_inv_rev]
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/NaturalFixedPivotEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem uniform_constituent_natural_fixedPivot_energy (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop,
      ∀ {I : Type*} [Fintype I],
      ∀ (role : I → CopyScheduleRole) (size : I → ℕ)
        (childBound pivotBound : ℕ → ℕ)
        (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
        (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
        (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b),
      ∀ X lo upper : ℝ, ∀ M : ℕ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ naturalTransferCutoff (d * m) m n < p) →
      0 < X → 1 < X * lo → Real.exp (d * m - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      naturalTransferCutoff (d * m) m n ^ ((2 ^ (n + 1) - 1) * (n + 2)) ≤ 2 ^ h →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (∑ j : ScheduledFrequencyIndex (naturalTransferCutoff (d * m) m) n,
        ∑ q : SurvivingConstituent role size n → P,
        scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
          (fun j => primeSubsetPrior P (cells j)) q *
          ‖fullAtomTransferWeight role childBound pivotBound ranges
            (scheduleFourierLeaf role ψ X lo upper) n
            (scheduledReplacePivot role n M
              (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod))
            (scheduledFrequencyHistory (naturalTransferCutoff (d * m) m) n j)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  let C := (2 : ℝ) ^ n * d + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrate := uniform_constituent_fixedPivot_scheduled_square_rate n
    ψ C₀ K C (ε / 4) hC (by positivity) hψ
  have hrate' := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually hrate
  filter_upwards [hrate', eventual_rounded_frequency_card n d hd, eventually_ge_atTop (0 : ℝ)]
    with m hm hc hm0
  intro I instI role size childBound pivotBound ranges i hi hu X lo upper M P cells hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  let V := naturalTransferCutoff (d * m) m
  have hV : Monotone V := naturalTransferCutoff_monotone _ _ (mul_nonneg hd hm0)
  have hN : (V n : ℝ) ≤ Real.exp (C * (4 * m)) := by
    have hn := hc n le_rfl
    have hnat : (V n : ℝ) ≤ ((transferFrequencyRange (V n)).card : ℝ) := by
      rw [card_transferFrequencyRange]
      push_cast
      linarith [show (0 : ℝ) ≤ (V n : ℝ) from Nat.cast_nonneg _]
    exact hnat.trans (hn.trans (Real.exp_le_exp.mpr (by
      change C * m ≤ C * (4 * m)
      have h4 : m ≤ 4 * m := by linarith
      exact mul_le_mul_of_nonneg_left h4 hC)))
  have hv0 : (V 0 : ℝ) ≤ Real.exp (d * m + Real.sqrt (4 * m)) := rounded_bottom_frequency_bound _ _
  have hmod (t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n) :
      historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h := by
    apply (historyFrequencyModulus_le _ (V n) _ n n t).trans hsmall
    intro s hs
    exact (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp hs).2
  have hb := hm role size childBound pivotBound ranges i hi hu V (d * m) X lo upper M P cells hV hN hv0 hP hX hXlo hlo hsub hmass
    h J hmod hrange a C₁ L ha hL hcell hJ
  have he : ε / 4 * (4 * m) = ε * m := by ring
  simpa only [id_eq, he, V] using hb

theorem constituent_natural_fixedPivot_energy {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop, ∀ X lo upper : ℝ, ∀ M : ℕ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ naturalTransferCutoff (d * m) m n < p) →
      0 < X → 1 < X * lo → Real.exp (d * m - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      naturalTransferCutoff (d * m) m n ^ ((2 ^ (n + 1) - 1) * (n + 2)) ≤ 2 ^ h →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (∑ j : ScheduledFrequencyIndex (naturalTransferCutoff (d * m) m) n,
        ∑ q : SurvivingConstituent role size n → P,
        scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
          (fun j => primeSubsetPrior P (cells j)) q *
          ‖fullAtomTransferWeight role childBound pivotBound ranges
            (scheduleFourierLeaf role ψ X lo upper) n
            (scheduledReplacePivot role n M
              (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod))
            (scheduledFrequencyHistory (naturalTransferCutoff (d * m) m) n j)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [uniform_constituent_natural_fixedPivot_energy n ψ C₀ K d ε hd hε hψ]
    with m hm
  exact hm role size childBound pivotBound ranges i hi hu

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RichAnchorCell.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators

theorem PublishedProgressionInput.rich_anchor_cell
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, u < Real.log (Real.log (p : ℝ)) ∧
        Real.log (Real.log (p : ℝ)) ≤ u + 1) →
      (∀ p ∈ P, ‖F p‖ ≤ 1) → c ≤ ∑ p ∈ P, (p : ℝ)⁻¹ →
      δ * (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ * (F p).re →
      ∃ h : ℕ, Real.exp u / 2 ≤ h ∧ (h : ℝ) ≤ 3 * Real.exp u ∧
        δ * c / (32 * Real.exp u) ≤ finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h ∧
        (∑ p : P, primeCellWordPrior P h p) = 1 ∧
        δ / 2 ≤ (∑ p : P, (primeCellWordPrior P h p : ℂ) * F p).re := by
  obtain ⟨C, hC, hwords⟩ := P0.rich_shell_word_priors c δ hc hδ
  have hlarge : ∀ᶠ u : ℝ in atTop, 12 ≤ Real.exp u :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hwords, hlarge] with u hu hu12 P F hP hshell hF hmass hbias
  let T := C * Real.exp u + 128 / (δ * c) + 1
  have hδc : 0 < δ * c := mul_pos hδ hc
  have hfrac : 0 < 64 / (δ * c) := by positivity
  have hdouble : 128 / (δ * c) = 2 * (64 / (δ * c)) := by ring
  have hT : C * Real.exp u ≤ T := by dsimp [T]; rw [hdouble]; linarith
  have hTlarge : 64 / (δ * c) < T := by
    have hCexp : 0 < C * Real.exp u := mul_pos hC (Real.exp_pos _)
    dsimp [T]
    rw [hdouble]
    linarith
  have hTpos : 0 < T := hfrac.trans hTlarge
  obtain ⟨n, w, _, hcells, herr, _⟩ := hu P F hP hshell hF hmass hbias T hT
  have hw : w ≠ [] := by
    intro he
    rw [he, List.sum_nil, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_pos hTpos] at herr
    linarith
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil w hw
  obtain ⟨hm, hprob, hmean⟩ := hcells h hh
  have hmpos : 0 < finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h :=
    (by positivity : 0 < δ * c / (32 * Real.exp u)).trans_le hm
  have hfiber : (P.filter (fun p => primeLogIndex p = h)).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp [finiteCellMass, he] at hmpos
  obtain ⟨p, hp⟩ := hfiber
  obtain ⟨hpP, hph⟩ := Finset.mem_filter.mp hp
  have hind := prime_shell_index_bounds u hu12 p (hP p hpP) (hshell p hpP).1 (hshell p hpP).2
  rw [hph] at hind
  have hscale := shell_floor_scale u (by linarith)
  exact ⟨h, hscale.1.trans hind.1, hind.2.trans (by nlinarith [hscale.2]), hm, hprob, hmean⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentScheduledEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem constituent_scheduled_square_rate {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop, ∀ V : ℕ → ℕ, ∀ Δ X lo upper : ℝ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      Monotone V → (V n : ℝ) ≤ Real.exp (C * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ p ∈ P, p.Prime ∧ V n < p) →
      0 < X → 1 < X * lo → Real.exp (Δ - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      (∀ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n,
        historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h) →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (∑ d : ScheduledFrequencyIndex V n, ∑ q : SurvivingConstituent role size n → P,
        scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
          (fun j => primeSubsetPrior P (cells j)) q *
          ‖fullAtomTransferWeight role childBound pivotBound ranges
            (scheduleFourierLeaf role ψ X lo upper) n
            (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod)
            (scheduledFrequencyHistory V n d)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [scheduled_clipped_square_rate role childBound pivotBound ranges i.1 hi n hu
    ψ C₀ K C ε hC hε hψ] with m hm
  intro V Δ X lo upper P cells hV hN hV₀ hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  let S := (transferFrequencyRange (V n)).erase 0
  have hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V n := by
    intro s hs
    exact ⟨(Finset.mem_erase.mp hs).1,
      (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp hs).2⟩
  have he := scheduled_full_fourier_energy_le role childBound pivotBound ranges ψ X lo upper
    hX hXlo V hV n
    (fun q : SurvivingConstituent role size n → P =>
      scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
        (fun j => primeSubsetPrior P (cells j)) q)
    (fun q => Finset.prod_nonneg fun _ _ => primeSubsetPrior_nonneg _ _ _)
    (fun q a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod)
  apply he.trans
  apply constituent_energy_transport role size i hi n P cells hsub hmass
    (fun t base => ‖clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo upper
      S (V 0) n base t‖ ^ 2)
  intro base
  exact hm (V n) (V 0) Δ X lo upper P S hN hV₀ hS hP hX hlo
    (cells i) h J hsmall hrange a C₁ L ha hL hcell hJ base

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/UniformConstituentEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem uniform_constituent_scheduled_square_rate (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop,
    ∀ {I : Type*} [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
      (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b),
    ∀ V : ℕ → ℕ, ∀ Δ X lo upper : ℝ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      Monotone V → (V n : ℝ) ≤ Real.exp (C * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ p ∈ P, p.Prime ∧ V n < p) →
      0 < X → 1 < X * lo → Real.exp (Δ - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      (∀ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n,
        historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h) →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (∑ d : ScheduledFrequencyIndex V n, ∑ q : SurvivingConstituent role size n → P,
        scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
          (fun j => primeSubsetPrior P (cells j)) q *
          ‖fullAtomTransferWeight role childBound pivotBound ranges
            (scheduleFourierLeaf role ψ X lo upper) n
            (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod)
            (scheduledFrequencyHistory V n d)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [uniform_scheduled_clipped_square_rate n ψ C₀ K C ε hC hε hψ] with m hm
  intro I instI role size childBound pivotBound ranges i hi hu V Δ X lo upper P cells
    hV hN hV₀ hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  let S := (transferFrequencyRange (V n)).erase 0
  have hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V n := by
    intro s hs
    exact ⟨(Finset.mem_erase.mp hs).1,
      (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp hs).2⟩
  have he := scheduled_full_fourier_energy_le role childBound pivotBound ranges ψ X lo upper
    hX hXlo V hV n
    (fun q : SurvivingConstituent role size n → P =>
      scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
        (fun j => primeSubsetPrior P (cells j)) q)
    (fun q => Finset.prod_nonneg fun _ _ => primeSubsetPrior_nonneg _ _ _)
    (fun q a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod)
  apply he.trans
  apply constituent_energy_transport role size i hi n P cells hsub hmass
    (fun t base => ‖clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo upper
      S (V 0) n base t‖ ^ 2)
  intro base
  exact hm role childBound pivotBound ranges i.1 hi hu (V n) (V 0) Δ X lo upper P S hN hV₀ hS hP hX hlo
    (cells i) h J hsmall hrange a C₁ L ha hL hcell hJ base

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/NaturalConstituentEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem uniform_constituent_natural_square_rate (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop,
      ∀ {I : Type*} [Fintype I],
      ∀ (role : I → CopyScheduleRole) (size : I → ℕ)
        (childBound pivotBound : ℕ → ℕ)
        (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
        (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
        (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b),
      ∀ X lo upper : ℝ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ naturalTransferCutoff (d * m) m n < p) →
      0 < X → 1 < X * lo → Real.exp (d * m - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      naturalTransferCutoff (d * m) m n ^ ((2 ^ (n + 1) - 1) * (n + 2)) ≤ 2 ^ h →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (∑ j : ScheduledFrequencyIndex (naturalTransferCutoff (d * m) m) n,
        ∑ q : SurvivingConstituent role size n → P,
        scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
          (fun j => primeSubsetPrior P (cells j)) q *
          ‖fullAtomTransferWeight role childBound pivotBound ranges
            (scheduleFourierLeaf role ψ X lo upper) n
            (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod)
            (scheduledFrequencyHistory (naturalTransferCutoff (d * m) m) n j)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  let C := (2 : ℝ) ^ n * d + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrate := uniform_constituent_scheduled_square_rate n
    ψ C₀ K C (ε / 4) hC (by positivity) hψ
  have hrate' := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually hrate
  filter_upwards [hrate', eventual_rounded_frequency_card n d hd, eventually_ge_atTop (0 : ℝ)]
    with m hm hc hm0
  intro I instI role size childBound pivotBound ranges i hi hu X lo upper P cells hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  let V := naturalTransferCutoff (d * m) m
  have hV : Monotone V := naturalTransferCutoff_monotone _ _ (mul_nonneg hd hm0)
  have hN : (V n : ℝ) ≤ Real.exp (C * (4 * m)) := by
    have hn := hc n le_rfl
    have hnat : (V n : ℝ) ≤ ((transferFrequencyRange (V n)).card : ℝ) := by
      rw [card_transferFrequencyRange]
      push_cast
      linarith [show (0 : ℝ) ≤ (V n : ℝ) from Nat.cast_nonneg _]
    exact hnat.trans (hn.trans (Real.exp_le_exp.mpr (by
      change C * m ≤ C * (4 * m)
      have h4 : m ≤ 4 * m := by linarith
      exact mul_le_mul_of_nonneg_left h4 hC)))
  have hv0 : (V 0 : ℝ) ≤ Real.exp (d * m + Real.sqrt (4 * m)) := rounded_bottom_frequency_bound _ _
  have hmod (t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n) :
      historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h := by
    apply (historyFrequencyModulus_le _ (V n) _ n n t).trans hsmall
    intro s hs
    exact (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp hs).2
  have hb := hm role size childBound pivotBound ranges i hi hu V (d * m) X lo upper P cells hV hN hv0 hP hX hXlo hlo hsub hmass
    h J hmod hrange a C₁ L ha hL hcell hJ
  have he : ε / 4 * (4 * m) = ε * m := by ring
  simpa only [id_eq, he, V] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialCutoffProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def initialHalfCutoffWeight {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (x : Fin (b + (d + r)) → P) : ℝ :=
  initialLogSumWeight value cb (fun i => x (i.castAdd (d + r))) *
    initialLogSumWeight value cd (fun i => x ((i.castAdd r).natAdd b))

theorem initialHalfCutoffWeight_nonneg {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (x : Fin (b + (d + r)) → P) :
    0 ≤ initialHalfCutoffWeight value b d r cb cd x :=
  mul_nonneg (initialLogSumWeight_nonneg _ _ _) (initialLogSumWeight_nonneg _ _ _)

theorem initialHalfCutoffWeight_le_one {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (x : Fin (b + (d + r)) → P) :
    initialHalfCutoffWeight value b d r cb cd x ≤ 1 := by
  exact (mul_le_mul (initialLogSumWeight_le_one _ _ _) (initialLogSumWeight_le_one _ _ _)
    (initialLogSumWeight_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1)

theorem initial_half_cutoff_log_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b d r : ℕ) (μ₀ : P → ℝ) (μb : Fin b → P → ℝ)
    (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ) (G cb cd : ℝ) (center : Fin r → ℝ)
    (hG : ∀ q : P, μ₀ q ≠ 0 → |Real.log (q : ℝ) - G| ≤ 1)
    (hc : ∀ i (q : P), μc i q ≠ 0 → |Real.log (q : ℝ) - center i| ≤ 1)
    (x : Fin ((b + (d + r)) + 1) → P)
    (hprior : productPrior (Fin.cons μ₀ (Fin.append μb (Fin.append μd μc))) x ≠ 0)
    (hw : initialHalfCutoffWeight (fun q : P => (q : ℕ)) b d r cb cd (Fin.tail x) ≠ 0) :
    |Real.log (∏ i, (x i : ℝ)) - (G + cb + cd + ∑ i, center i)| ≤ r + 3 := by
  have hpriorAt (i : Fin ((b + (d + r)) + 1)) :
      (Fin.cons μ₀ (Fin.append μb (Fin.append μd μc)) : Fin ((b + (d + r)) + 1) → P → ℝ) i (x i) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprior) i (Finset.mem_univ i)
  have hgiant : |Real.log (x 0 : ℝ) - G| ≤ 1 :=
    hG _ (by simpa only [Fin.cons_zero] using hpriorAt 0)
  have hcell (i : Fin r) :
      |Real.log (Fin.tail x ((i.natAdd d).natAdd b) : ℝ) - center i| ≤ 1 := by
    apply hc
    simpa only [Fin.cons_succ, Fin.append_right, Fin.tail] using
      hpriorAt (((i.natAdd d).natAdd b).succ)
  have hcells : |(∑ i : Fin r, Real.log (Fin.tail x ((i.natAdd d).natAdd b) : ℝ)) -
      ∑ i, center i| ≤ r := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => hcell i)
  obtain ⟨hwb, hwd⟩ := mul_ne_zero_iff.mp hw
  have hb := (initialLogSumWeight_support (fun q : P => (q : ℕ)) cb _ hwb).le
  have hd := (initialLogSumWeight_support (fun q : P => (q : ℕ)) cd _ hwd).le
  rw [Real.log_prod (fun i _ => by exact_mod_cast (hP _ (x i).property).ne_zero)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_add, Fin.sum_univ_add]
  obtain ⟨hglo, hghi⟩ := abs_le.mp hgiant
  obtain ⟨hblo, hbhi⟩ := abs_le.mp hb
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hd
  obtain ⟨hclo, hchi⟩ := abs_le.mp hcells
  dsimp only [Fin.tail] at hblo hbhi hdlo hdhi hclo hchi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialDoubledCutoffProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initial_doubled_cutoff_log_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b d r : ℕ) (μ₀ : P → ℝ) (μb : Fin b → P → ℝ)
    (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ) (G cb cd : ℝ) (center : Fin r → ℝ)
    (hG : ∀ q : P, μ₀ q ≠ 0 → |Real.log (q : ℝ) - G| ≤ 1)
    (hc : ∀ i (q : P), μc i q ≠ 0 → |Real.log (q : ℝ) - center i| ≤ 1)
    (x : Fin (((b + (d + r)) + 1) + ((b + (d + r)) + 1)) → P)
    (hprior : productPrior (Fin.append
      (Fin.cons μ₀ (Fin.append μb (Fin.append μd μc)))
      (Fin.cons μ₀ (Fin.append μb (Fin.append μd μc)))) x ≠ 0)
    (hw : doubledHalfWeight (fun y : Fin ((b + (d + r)) + 1) → P =>
      (initialHalfCutoffWeight (fun q : P => (q : ℕ)) b d r cb cd (Fin.tail y) : ℂ)) x ≠ 0) :
    |Real.log (∏ i, (x i : ℝ)) - 2 * (G + cb + cd + ∑ i, center i)| ≤ 2 * (r + 3) := by
  let n := (b + (d + r)) + 1
  let xl : Fin n → P := fun i => x (i.castAdd n)
  let xr : Fin n → P := fun i => x (i.natAdd n)
  let ν : Fin n → P → ℝ := Fin.cons μ₀ (Fin.append μb (Fin.append μd μc))
  have hp : productPrior ν xl ≠ 0 ∧ productPrior ν xr ≠ 0 := by
    unfold productPrior at hprior ⊢
    rw [Fin.prod_univ_add] at hprior
    simpa only [Fin.append_left, Fin.append_right, ne_eq, mul_eq_zero, not_or] using hprior
  have hw' : (initialHalfCutoffWeight (fun q : P => (q : ℕ)) b d r cb cd (Fin.tail xl) : ℂ) ≠ 0 ∧
      (initialHalfCutoffWeight (fun q : P => (q : ℕ)) b d r cb cd (Fin.tail xr) : ℂ) ≠ 0 :=
    mul_ne_zero_iff.mp hw
  have hl := initial_half_cutoff_log_product P hP b d r μ₀ μb μd μc G cb cd center hG hc
    xl hp.1 (by exact_mod_cast hw'.1)
  have hr := initial_half_cutoff_log_product P hP b d r μ₀ μb μd μc G cb cd center hG hc
    xr hp.2 (by exact_mod_cast hw'.2)
  have hlog (y : Fin n → P) : Real.log (∏ i, (y i : ℝ)) = ∑ i, Real.log (y i : ℝ) :=
    Real.log_prod (fun i _ => by exact_mod_cast (hP _ (y i).property).ne_zero)
  rw [hlog xl] at hl
  rw [hlog xr] at hr
  rw [Real.log_prod (fun i _ => by exact_mod_cast (hP _ (x i).property).ne_zero), Fin.sum_univ_add]
  obtain ⟨hllo, hlhi⟩ := abs_le.mp hl
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp hr
  dsimp only [xl, xr] at hllo hlhi hrlo hrhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialSampledProductWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators

theorem sampled_product_window_of_log_error {I : Type*} [Fintype I]
    (v : I → ℕ) (hv : ∀ i, v i ≠ 0) (X Δ E : ℝ) (hX : 0 < X)
    (hlog : |Real.log (∏ i, (v i : ℝ)) - (Real.log X + Δ)| ≤ E) :
    X * Real.exp (Δ - E) ≤ ∏ i, (v i : ℝ) ∧
      (∏ i, (v i : ℝ)) ≤ X * Real.exp (Δ + E) := by
  have hp : 0 < ∏ i, (v i : ℝ) := Finset.prod_pos (fun i _ => by
    exact_mod_cast Nat.pos_of_ne_zero (hv i))
  obtain ⟨hl, hu⟩ := abs_le.mp hlog
  constructor
  · calc
      _ = Real.exp (Real.log X + (Δ - E)) := by rw [Real.exp_add, Real.exp_log hX]
      _ ≤ Real.exp (Real.log (∏ i, (v i : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log hp
  · calc
      _ = Real.exp (Real.log (∏ i, (v i : ℝ))) := (Real.exp_log hp).symm
      _ ≤ Real.exp (Real.log X + (Δ + E)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hX]

theorem sampled_product_poisson_cutoff {I : Type*} [Fintype I]
    (v : I → ℕ) (X H R : ℝ) (N : ℕ) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hupper : (∏ i, (v i : ℝ)) ≤ X * R) (hN : H * R ≤ N) :
    H * (∏ i, v i) ≤ N * X := by
  have hp : ((∏ i, v i : ℕ) : ℝ) = ∏ i, (v i : ℝ) := by push_cast; rfl
  rw [hp]
  calc
    _ ≤ H * (X * R) := mul_le_mul_of_nonneg_left hupper hH
    _ = (H * R) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hX


theorem initial_doubled_product_window (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b d r : ℕ) (μ₀ : P → ℝ) (μb : Fin b → P → ℝ)
    (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ) (G cb cd : ℝ) (center : Fin r → ℝ)
    (hG : ∀ q : P, μ₀ q ≠ 0 → |Real.log (q : ℝ) - G| ≤ 1)
    (hc : ∀ i (q : P), μc i q ≠ 0 → |Real.log (q : ℝ) - center i| ≤ 1)
    (X Δ E : ℝ) (hX : 0 < X)
    (htarget : |2 * (G + cb + cd + ∑ i, center i) - (Real.log X + Δ)| ≤ E)
    (x : Fin (((b + (d + r)) + 1) + ((b + (d + r)) + 1)) → P)
    (hprior : productPrior (Fin.append
      (Fin.cons μ₀ (Fin.append μb (Fin.append μd μc)))
      (Fin.cons μ₀ (Fin.append μb (Fin.append μd μc)))) x ≠ 0)
    (hw : doubledHalfWeight (fun y : Fin ((b + (d + r)) + 1) → P =>
      (initialHalfCutoffWeight (fun q : P => (q : ℕ)) b d r cb cd (Fin.tail y) : ℂ)) x ≠ 0) :
    X * Real.exp (Δ - (E + 2 * (r + 3))) ≤ ∏ i, (x i : ℝ) ∧
      (∏ i, (x i : ℝ)) ≤ X * Real.exp (Δ + (E + 2 * (r + 3))) := by
  have hlog := initial_doubled_cutoff_log_product P hP b d r μ₀ μb μd μc
    G cb cd center hG hc x hprior hw
  apply sampled_product_window_of_log_error (fun i => (x i : ℕ))
    (fun i => (hP _ (x i).property).ne_zero) X Δ (E + 2 * (r + 3)) hX
  exact (abs_sub_le _ _ _).trans (by linarith only [add_le_add hlog htarget])

end Ostmann

end OAI

end
