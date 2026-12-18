import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticUnitRoot
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PositiveQuadraticWitness.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem quadratic_progression_scale_range (T R c : ℝ) (hT : 0 ≤ T) (hc : 1 ≤ c)
    (hcupper : c ≤ Real.exp (3 * T / 25))
    (hRlo : Real.exp (10 * T) ≤ R) (hRhi : R ≤ Real.exp (14 * T)) :
    Real.exp (4 * T) ≤ Real.sqrt (R / c) ∧
      Real.sqrt (R / c) ≤ Real.exp (7 * T) := by
  have hcpos : 0 < c := by linarith
  have hRpos : 0 < R := (Real.exp_pos _).trans_le hRlo
  constructor
  · apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hcpos).mpr
    rw [← Real.exp_nat_mul]
    calc
      _ ≤ Real.exp (8 * T) * Real.exp (3 * T / 25) := by
        simp only [Nat.cast_ofNat]
        rw [show 2 * (4 * T) = 8 * T by ring]
        exact mul_le_mul_of_nonneg_left hcupper (Real.exp_nonneg (8 * T))
      _ = Real.exp (8 * T + 3 * T / 25) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (10 * T) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ R := hRlo
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]
    apply (div_le_iff₀ hcpos).mpr
    have hh := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg (14 * T))
    norm_num only [Nat.cast_ofNat] at *
    have he : 2 * (7 * T) = 14 * T := by ring
    rw [he]
    nlinarith


theorem eventual_positiveQuadraticSum_phase_witness (B : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hB : 3 ≤ B) (hΦ : ∀ x : ℝ, B ^ 2 < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (q s v : ℕ) [NeZero q] (g : ZMod q → ℂ)
      (a : ZMod q) (h₀ : ℕ) (θ R K : ℝ),
      (∀ x, ¬IsUnit x → g x = 0) → (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q →
      0 < s → 0 < v → 0 ≤ K → K ≤ T ^ (9999999 / 10000000 : ℝ) →
      ((s * v * q : ℕ) : ℝ) ≤ Real.exp (3 * T / 25) →
      Real.exp (10 * T) ≤ R → R ≤ Real.exp (14 * T) →
      Real.sqrt ((2 : ℝ) ^ q.primeFactors.card) * Real.exp (-K) <
        ‖positiveQuadraticSum g a ((h₀ : ℝ) + θ) Φ R v s‖ →
      ∃ c ∈ Finset.Icc 1 ⌈Real.exp (13 * T / 100)⌉₊, ∃ b : ℤ,
        |(c : ℝ) * θ - b| ≤ Real.exp (13 * T / 100) / R := by
  let J := 4 * quadraticVariationBudget Φ B * (B + 1)
  have hJ : 1 ≤ J := by
    have hD := quadraticVariationBudget_one_le Φ B hB
    dsimp [J]
    nlinarith
  filter_upwards [eventual_quadratic_inverse_factor B J hB hJ,
    eventually_ge_atTop (1 : ℝ)] with T hfactor hT
  intro q s v _ g a h₀ θ R K hg henergy hs hv hK hKT hcupper hRlo hRhi hlarge
  let c : ℝ := ((s * v * q : ℕ) : ℝ)
  have hc : 1 ≤ c := by
    have hp : 0 < s * v * q := Nat.mul_pos (Nat.mul_pos hs hv) (NeZero.pos q)
    dsimp [c]
    exact_mod_cast (show 1 ≤ s * v * q from hp)
  have hR : 0 < R := (Real.exp_pos _).trans_le hRlo
  have hec : c = (s : ℝ) * v * q := by dsimp [c]; push_cast; rfl
  have hyrange := quadratic_progression_scale_range T R c (by linarith) hc hcupper hRlo hRhi
  have hysq : (Real.sqrt (R / c)) ^ 2 = R / c := Real.sq_sqrt (by positivity)
  have hnum := quadratic_inverse_ranges T K B J (Real.sqrt (R / c)) R c hT hK hB hJ
    hyrange.1 hR (by linarith) hcupper hysq (hfactor K _ hKT hyrange.1 hyrange.2)
  obtain ⟨hscale, hdenom, herr⟩ := hnum
  have hY : 1 ≤ Real.sqrt (R / ((s : ℝ) * v * q)) := by
    rw [← hec]
    exact (Real.one_le_exp_iff.mpr (by linarith)).trans hyrange.1
  obtain ⟨c₀, hc₀, b, hb⟩ := positiveQuadraticSum_phase_witness g hg henergy a h₀ s v
    ⌈Real.exp (13 * T / 100)⌉₊ θ R B K Φ hs hv hR hB hK hY hΦ hlarge
    (by simpa only [J, hec] using hscale)
    (hdenom.trans (Nat.le_ceil _))
  refine ⟨c₀, hc₀, b, hb.trans ?_⟩
  simpa only [J, hec] using herr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/DivisorQuadraticWitness.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem sqrt_two_pow_card (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem small_divisor_coefficient_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (U V : Finset ℕ) (hU : U ⊆ Q) (hV : V ⊆ Q) (s : ℕ)
    (hs : s ≤ Q.toList.prod ^ 4) :
    s * V.toList.prod * U.toList.prod ≤ Q.toList.prod ^ 6 := by
  have hu := primeSet_prod_le_of_subset Q U hQ hU
  have hv := primeSet_prod_le_of_subset Q V hQ hV
  calc
    _ ≤ Q.toList.prod ^ 4 * Q.toList.prod * Q.toList.prod := Nat.mul_le_mul
      (Nat.mul_le_mul hs hv) hu
    _ = _ := by ring

theorem eventual_primeDivisorPositive_phase_witness (B : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hB : 3 ≤ B) (hΦ : ∀ x : ℝ, B ^ 2 < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (U V : Finset ℕ) (M h₀ s : ℕ) (θ R K : ℝ),
      U ⊆ Q → V ⊆ Q → 0 < s → s ≤ Q.toList.prod ^ 4 →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      0 ≤ K → K ≤ T ^ (9999999 / 10000000 : ℝ) →
      Real.exp (10 * T) ≤ R → R ≤ Real.exp (14 * T) →
      (Real.sqrt 2) ^ U.card * Real.exp (-K) <
        ‖primeDivisorPositive Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
          (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod U s‖ →
      ∃ c ∈ Finset.Icc 1 ⌈Real.exp (13 * T / 100)⌉₊, ∃ b : ℤ,
        |(c : ℝ) * θ - b| ≤ Real.exp (13 * T / 100) / R := by
  filter_upwards [eventual_positiveQuadraticSum_phase_witness B Φ hB hΦ] with T hT
  intro Q hQ D U V M h₀ s θ R K hU hV hs hsL hL hK hKT hRlo hRhi hlarge
  have hu : ∀ p ∈ U, p.Prime := fun p hp => hQ p (hU hp)
  have hv : ∀ p ∈ V, p.Prime := fun p hp => hQ p (hV hp)
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime U hu)).ne'⟩
  have hVpos : 0 < V.toList.prod := prime_list_prod_pos _ (primeSet_list_prime V hv)
  have hc : ((s * V.toList.prod * U.toList.prod : ℕ) : ℝ) ≤ Real.exp (3 * T / 25) := by
    have hh : ((s * V.toList.prod * U.toList.prod : ℕ) : ℝ) ≤ (Q.toList.prod : ℝ) ^ 6 := by
      exact_mod_cast small_divisor_coefficient_bound Q hQ U V hU hV s hsL
    apply hh.trans
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q.toList.prod : (0 : ℝ) ≤ Q.toList.prod) hL 6
    rw [← Real.exp_nat_mul] at hp
    convert hp using 1
    congr 1
    norm_num
    ring
  simp only [primeDivisorPositive, dite_eq_left hU] at hlarge
  apply hT U.toList.prod s V.toList.prod
    (densityFourier (densityCRTList U.toList (primeSet_list_prime U hu)
      (primeSet_list_coprime U hu) D).value)
    (divisorQuadraticScalar (quadraticInverseResidue M) V U) h₀ θ R K
    (densityCRTList U.toList (primeSet_list_prime U hu) (primeSet_list_coprime U hu) D).fourier_nonunit
    (densityCRTList_energy _ _ _ _) hs hVpos hK hKT hc hRlo hRhi
  simpa only [primeSet_modulus_primeFactors U hu, sqrt_two_pow_card] using hlarge

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OuterFrequencyCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem positiveQuadraticSum_zero_above_base {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R v H : ℝ) (s : ℕ) (hR : 0 < R) (hv : 1 ≤ v)
    (hs : H * R * q < s) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    positiveQuadraticSum g a θ Φ R v s = 0 := by
  unfold positiveQuadraticSum
  have hz (w : ℕ) : (if 0 < w then quadraticDensityTerm g a θ Φ R v s w else 0) = 0 := by
    split_ifs with hw
    · have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
      have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
      have hfactor : 1 ≤ v * (w : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (w : ℝ))]
      have hbase : (s : ℝ) ≤ (s : ℝ) * v * (w : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg (α := ℝ) s)]
      have harg : H < (s : ℝ) * v * (w : ℝ) ^ 2 / (R * q) := by
        apply (lt_div_iff₀ (mul_pos hR hq)).mpr
        nlinarith
      simp only [quadraticDensityTerm, hΦ _ harg, mul_zero]
    · rfl
  simp only [hz, tsum_zero, mul_zero]

theorem primeDivisorMultiples_zero_above_base (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U V : Finset ℕ) (hU : U ⊆ Q) (hV : V ⊆ Q)
    (a : ∀ W : Finset ℕ, ZMod W.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R H : ℝ) (s P N : ℕ)
    (hR : 0 < R) (hH : 0 ≤ H) (hs : 1 ≤ s)
    (hcut : H * R * Q.toList.prod ≤ N) (hP : N < P ^ 2)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    primeDivisorMultiples Q hQ D a θ Φ R V.toList.prod P U s = 0 := by
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
    (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
  have hv : 1 ≤ (V.toList.prod : ℝ) := by
    exact_mod_cast prime_list_prod_pos _ (primeSet_list_prime V (fun p hp => hQ p (hV hp)))
  have hcutU : H * R * U.toList.prod ≤ N :=
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (primeSet_prod_le_of_subset Q U hQ hU)) (mul_nonneg hH hR.le)).trans hcut
  have hbase : H * R * U.toList.prod < ((s * P ^ 2 : ℕ) : ℝ) := by
    have hn : (N : ℝ) < (P ^ 2 : ℕ) := by exact_mod_cast hP
    have hs' : P ^ 2 ≤ s * P ^ 2 := Nat.le_mul_of_pos_left _ hs
    exact hcutU.trans_lt (hn.trans_le (Nat.cast_le.mpr hs'))
  simp only [primeDivisorMultiples, primeDivisorPositive, dite_eq_left hU]
  rw [positiveQuadraticSum_zero_above_base _ _ _ Φ R V.toList.prod H (s * P ^ 2)
    hR hv hbase hΦ, mul_zero]

theorem arithmeticQuadraticCoefficient_zero_outer (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N P s h₀ : ℕ)
    (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hR : 0 < R) (hH : 0 ≤ H) (hs : 1 ≤ s)
    (hcut : H * R * Q.toList.prod ≤ N) (hP : N < P ^ 2)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ s = 0 := by
  unfold arithmeticQuadraticCoefficient fullQuadraticCoefficient divisorWeightedCoefficient
  apply Finset.sum_eq_zero
  intro V hV
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro U hU
  rw [primeDivisorMultiples_zero_above_base Q hQ D U V
    (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV) _ _ Φ R H s P N
      hR hH hs hcut hP hΦ, mul_zero]

theorem quadraticArrayStatistic_zero_outer (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N P h₀ : ℕ)
    (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (S : Finset ℕ)
    (hR : 0 < R) (hH : 0 ≤ H) (hS : ∀ s ∈ S, 1 ≤ s)
    (hcut : H * R * Q.toList.prod ≤ N) (hP : N < P ^ 2)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    quadraticArrayStatistic S M (arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ) = 0 := by
  rw [quadraticArrayStatistic_finset]
  apply Finset.sum_eq_zero
  intro s hs
  rw [arithmeticQuadraticCoefficient_zero_outer Q hQ D M N P s h₀ θ R H Φ
    hR hH (hS s hs) hcut hP hΦ, mul_zero, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OuterDivisorParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem primeProduct_divisors_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k M : ℕ) (hM : M ∈ primeSubsetProducts P k) : M.divisors.card = 2 ^ k := by
  obtain ⟨U, hU, hprod⟩ := Finset.mem_image.mp hM
  obtain ⟨hUP, hcard⟩ := Finset.mem_powersetCard.mp hU
  have hh := sum_primeSet_divisors U (fun p hp => hP p (hUP hp)) (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one] at hh
  have hn : U.toList.prod.divisors.card = 2 ^ U.card := by exact_mod_cast hh
  have hp : U.toList.prod = M := by simpa only [Finset.prod_toList] using hprod
  simpa only [hp, hcard] using hn

theorem primeProduct_divisor_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k M d : ℕ) (A : ℝ) (hmin : ∀ p ∈ P, A ≤ (p : ℝ))
    (hM : M ∈ primeSubsetProducts P k) (hd : d ∈ M.divisors.erase 1) : A ≤ d := by
  obtain ⟨hd1, hdM⟩ := Finset.mem_erase.mp hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have hM0 := (Nat.mem_divisors.mp hdM).2
  have hpM : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hpd.trans (Nat.mem_divisors.mp hdM).1, hM0⟩
  obtain ⟨U, hU, hprod⟩ := Finset.mem_image.mp hM
  have hUP := (Finset.mem_powersetCard.mp hU).1
  have hf : M.primeFactors = U := by
    rw [← hprod, Nat.primeFactors_prod (fun q hq => hP q (hUP hq))]
  have hpP := hUP (hf ▸ hpM)
  exact (hmin p hpP).trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_mem_divisors hdM) hpd))

theorem outerDivisor_upper (T : ℝ) (N d : ℕ)
    (hN : (N : ℝ) ≤ Real.exp (14 * T)) (hd : d ^ 2 ≤ N) :
    (d : ℝ) ≤ Real.exp (7 * T) := by
  have hh : (d : ℝ) ^ 2 ≤ Real.exp (14 * T) := (by exact_mod_cast hd : (d : ℝ) ^ 2 ≤ N).trans hN
  have he : Real.exp (7 * T) ^ 2 = Real.exp (14 * T) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  nlinarith [Real.exp_pos (7 * T), Nat.cast_nonneg (α := ℝ) d]

end Ostmann

end OAI

end
