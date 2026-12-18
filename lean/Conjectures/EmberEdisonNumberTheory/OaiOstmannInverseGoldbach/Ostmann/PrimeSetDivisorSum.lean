import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCommonCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedQuadraticCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetProducts

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PrimeSetQuadratic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap

theorem primeSet_list_prime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ p ∈ P.toList, p.Prime := fun p hp => hP p (Finset.mem_toList.mp hp)

theorem primeSet_list_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    P.toList.Pairwise Nat.Coprime := by
  apply List.Pairwise.imp_of_mem _ P.nodup_toList
  intro p q hp hq hpq
  exact (Nat.coprime_primes (hP p (Finset.mem_toList.mp hp))
    (hP q (Finset.mem_toList.mp hq))).mpr hpq

noncomputable def primeSetQuadraticSum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ)
    (a : ZMod P.toList.prod) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (s : ℕ) : ℂ :=
  let : NeZero P.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime P hP)).ne'⟩
  quadraticDensitySum
    (densityFourier (densityCRTList _ (primeSet_list_prime P hP) (primeSet_list_coprime P hP) S).value)
    W a θ Φ R v s

theorem support_correlation_product (P U V : Finset ℕ) (hU : U ⊆ P) (hV : V ⊆ P) :
    ((U ∪ V).toList.map (correlationPrimeBound (supportCorrelationSide U V))).prod =
      ∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then (1 : ℝ) else (Real.sqrt (p : ℝ))⁻¹ := by
  classical
  rw [← List.prod_toFinset _ (U ∪ V).nodup_toList, Finset.toList_toFinset]
  have hsub : U ∪ V ⊆ P := Finset.union_subset hU hV
  have heq : (∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then (1 : ℝ) else (Real.sqrt (p : ℝ))⁻¹) =
      ∏ p ∈ U ∪ V, if (p ∈ U ↔ p ∈ V) then (1 : ℝ) else (Real.sqrt (p : ℝ))⁻¹ := by
    apply (Finset.prod_subset hsub _).symm
    intro p hp hnot
    have hu : p ∉ U := fun hh => hnot (Finset.mem_union_left V hh)
    have hv : p ∉ V := fun hh => hnot (Finset.mem_union_right U hh)
    simp [hu, hv]
  rw [heq]
  apply Finset.prod_congr rfl
  intro p hp
  have hm := Finset.mem_union.mp hp
  unfold supportCorrelationSide correlationPrimeBound
  rcases hm with hu | hv
  · by_cases hv : p ∈ V <;> simp [hu, hv]
  · by_cases hu : p ∈ U <;> simp [hu, hv]

theorem primeSet_prod_le_of_subset (P U : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hU : U ⊆ P) : U.toList.prod ≤ P.toList.prod := by
  have he (Q : Finset ℕ) : Q.toList.prod = ∏ p ∈ Q, p := by
    simp
  rw [he, he]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hU (fun _ _ => Nat.zero_le _)
    (fun p hp _ => (hP p hp).one_lt.le)

theorem primeSet_prod_dvd_of_subset (P U : Finset ℕ) (hU : U ⊆ P) :
    U.toList.prod ∣ P.toList.prod := by
  simpa using Finset.prod_dvd_prod_of_subset U P (fun p : ℕ => p) hU

theorem primeSetQuadraticSum_eq_unit_waves (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ)
    (a : ZMod U.toList.prod) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (s : ℕ)
    (hW : ∀ w ∈ W, 0 < w) (hR : 0 < R) (hv : 0 < v) :
    let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime U hU)).ne'⟩
    primeSetQuadraticSum U hU S W a θ Φ R v s =
      normalizedDensityWaveSum
        (densityFourier (densityCRTList U.toList (primeSet_list_prime U hU) (primeSet_list_coprime U hU) S).value)
        (unitQuadraticSupport W a) (quadraticUnitScalar a) Φ
        (fun w => θ * v * (w : ℝ) ^ 2 / U.toList.prod)
        (fun w => R * U.toList.prod / (v * (w : ℝ) ^ 2)) R v s := by
  intro _
  exact quadraticDensitySum_eq_unit_waves _
    (densityCRTList U.toList (primeSet_list_prime U hU) (primeSet_list_coprime U hU) S).fourier_nonunit
    W a θ Φ R v s hW hR hv


theorem primeSet_quadratic_correlation (P U V : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hU : U ⊆ P) (hV : V ⊆ P)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W Vw : Finset ℕ)
    (a : ZMod U.toList.prod) (b : ZMod V.toList.prod) (Φ Ψ : 𝓢(ℝ, ℂ))
    (θ η R v C : ℝ) (M N : ℕ) (hR : 0 < R) (hv : 0 < v) (hC : 0 ≤ C)
    (hM : 0 < M) (hN : 0 < N) (hperiod : P.toList.prod ^ 2 ≤ N)
    (hW : ∀ w ∈ W, 0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * U.toList.prod / ((N : ℝ) * v))
    (hVw : ∀ w ∈ Vw, 0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * V.toList.prod / ((N : ℝ) * v)) :
    ‖∑ n ∈ Finset.range N,
      primeSetQuadraticSum U (fun p hp => hP p (hU hp)) S W a θ Φ R v (n + M) *
      conj (primeSetQuadraticSum V (fun p hp => hP p (hV hp)) S Vw b η Ψ R v (n + M)) /
        ((n + M : ℕ) : ℂ)‖ ≤
      C * (4 * correlationWeightBudget Φ Ψ C C) *
        ∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then 1 else (Real.sqrt (p : ℝ))⁻¹ := by
  have hUV : U ∪ V ⊆ P := Finset.union_subset hU hV
  have hpU : ∀ p ∈ U, p.Prime := fun p hp => hP p (hU hp)
  have hpV : ∀ p ∈ V, p.Prime := fun p hp => hP p (hV hp)
  have hpUV : ∀ p ∈ U ∪ V, p.Prime := fun p hp => hP p (hUV hp)
  have hb := quadratic_density_correlation_bound U.toList V.toList (U ∪ V).toList
    (primeSet_list_prime U hpU) (primeSet_list_prime V hpV) (primeSet_list_prime _ hpUV)
    (primeSet_list_coprime U hpU) (primeSet_list_coprime V hpV) (primeSet_list_coprime _ hpUV)
    (by simp) S W Vw a b Φ Ψ θ η R v C M N hR hv hC hM hN
    ((Nat.pow_le_pow_left (primeSet_prod_le_of_subset P (U ∪ V) hP hUV) 2).trans hperiod) hW hVw
  simpa only [primeSetQuadraticSum, Finset.toList_toFinset,
    support_correlation_product P U V hU hV] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/AmplificationWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def amplificationWeight (Q : Finset ℕ)
    (D : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ) : ℝ :=
  ∏ p ∈ Q, (1 + (1 / 16 : ℝ) * centeredDensity (D p) (n : ZMod p))

theorem amplificationWeight_pos (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ) :
    0 < amplificationWeight Q D n := by
  apply Finset.prod_pos
  intro p hp
  let : NeZero p := ⟨(hQ p hp).ne_zero⟩
  have hh := (abs_le.mp (centeredDensity_abs_le (D p) (n : ZMod p))).1
  linarith

theorem amplificationWeight_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ) :
    amplificationWeight Q D n ≤ (17 / 16 : ℝ) ^ Q.card := by
  unfold amplificationWeight
  calc
    _ ≤ ∏ _p ∈ Q, (17 / 16 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        let : NeZero p := ⟨(hQ p hp).ne_zero⟩
        have hh := (abs_le.mp (centeredDensity_abs_le (D p) (n : ZMod p))).1
        linarith
      · intro p hp
        let : NeZero p := ⟨(hQ p hp).ne_zero⟩
        have hh := (abs_le.mp (centeredDensity_abs_le (D p) (n : ZMod p))).2
        linarith
    _ = _ := by rw [Finset.prod_const]

theorem amplificationWeight_lower (Q : Finset ℕ)
    (D : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ)
    (hD : ∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3)
    (hn : ∀ p ∈ Q, (n : ZMod p) ∈ D p) :
    (49 / 48 : ℝ) ^ Q.card ≤ amplificationWeight Q D n := by
  rw [amplificationWeight, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
  intro p hp
  have hd := hD p hp
  rw [centeredDensity, ite_eq_left (hn p hp)]
  linarith

theorem exp_le_amplificationWeight (Q : Finset ℕ)
    (D : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ)
    (hD : ∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3)
    (hn : ∀ p ∈ Q, (n : ZMod p) ∈ D p) :
    Real.exp ((Q.card : ℝ) / 50) ≤ amplificationWeight Q D n := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 49 / 48)
  have hlog : (1 / 50 : ℝ) ≤ Real.log (49 / 48) := by norm_num at hh ⊢; linarith
  apply le_trans _ (amplificationWeight_lower Q D n hD hn)
  calc
    _ ≤ Real.exp ((Q.card : ℝ) * Real.log (49 / 48)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) Q.card]
    _ = (49 / 48 : ℝ) ^ Q.card := by
      simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 49 / 48)] using
        Real.exp_nat_mul (Real.log (49 / 48)) Q.card

noncomputable def primeDivisorDensity (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) : ZMod U.toList.prod → ℂ :=
  if hU : U ⊆ Q then
    let : NeZero U.toList.prod :=
      ⟨(prime_list_prod_pos U.toList (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
    (densityCRTList U.toList
      (primeSet_list_prime U (fun p hp => hQ p (hU hp)))
      (primeSet_list_coprime U (fun p hp => hQ p (hU hp))) D).value
  else fun _ => 0

theorem primeDivisorDensity_intCast (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) (hU : U ⊆ Q) (n : ℤ) :
    primeDivisorDensity Q hQ D U (n : ZMod U.toList.prod) =
      ∏ p ∈ U, (centeredDensity (D p) (n : ZMod p) : ℂ) := by
  rw [primeDivisorDensity, dite_eq_left hU]
  simpa using densityCRTList_intCast U.toList
    (primeSet_list_prime U (fun p hp => hQ p (hU hp)))
    (primeSet_list_coprime U (fun p hp => hQ p (hU hp))) D n


theorem amplificationWeight_expansion (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ) :
    (amplificationWeight Q D n : ℂ) =
      ∑ U ∈ Q.powerset, (1 / 16 : ℂ) ^ U.card *
        primeDivisorDensity Q hQ D U (n : ZMod U.toList.prod) := by
  unfold amplificationWeight
  push_cast
  simp_rw [add_comm (1 : ℂ)]
  rw [Finset.prod_add_one]
  apply Finset.sum_congr rfl
  intro U hU
  rw [primeDivisorDensity_intCast Q hQ D U (Finset.mem_powerset.mp hU) n,
    Finset.prod_mul_distrib, Finset.prod_const]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/AmplificationMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem primeCRTFunction_mean_one (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (F : ∀ p : ℕ, ZMod p → ℂ)
    (hF : ∀ p (h : p ∈ ps), @additiveFourier p ⟨(hp p h).ne_zero⟩ (F p) 0 = 1) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    additiveFourier (primeCRTFunction ps hp hc F) 0 = 1 := by
  induction ps with
  | nil =>
    intro _
    change @additiveFourier 1 _ (fun _ => 1) 0 = 1
    simp [additiveFourier_apply]
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hcp := List.pairwise_cons.mp hc
    let : NeZero p := ⟨(hp p List.mem_cons_self).ne_zero⟩
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp').ne'⟩
    change additiveFourier (fun x : ZMod (p * ps.prod) =>
      F p ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)) x).1 *
      primeCRTFunction ps hp' hcp.2 F
        ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)) x).2) 0 = 1
    rw [additiveFourier_crt (m := p) (n := ps.prod)]
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, mul_zero]
    rw [hF p List.mem_cons_self,
      ih hp' hcp.2 (fun q hq => hF q (List.mem_cons_of_mem p hq)), mul_one]

noncomputable def amplificationCRT (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) : ZMod Q.toList.prod → ℂ :=
  primeCRTFunction Q.toList (primeSet_list_prime Q hQ) (primeSet_list_coprime Q hQ)
    (fun p x => 1 + (1 / 16 : ℂ) * (centeredDensity (D p) x : ℂ))

theorem amplificationCRT_intCast (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ) :
    amplificationCRT Q hQ D (n : ZMod Q.toList.prod) = (amplificationWeight Q D n : ℂ) := by
  rw [amplificationCRT, primeCRTFunction_intCast, amplificationWeight]
  push_cast
  simp

theorem amplificationCRT_mean_one (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) :
    let : NeZero Q.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime Q hQ)).ne'⟩
    additiveFourier (amplificationCRT Q hQ D) 0 = 1 := by
  apply primeCRTFunction_mean_one
  intro p hp
  let : NeZero p := ⟨(primeSet_list_prime Q hQ p hp).ne_zero⟩
  have hsum : (∑ x : ZMod p, (centeredDensity (D p) x : ℂ)) = 0 := by
    rw [← Complex.ofReal_sum, centeredDensity_sum, Complex.ofReal_zero]
  rw [additiveFourier_apply]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (primeSet_list_prime Q hQ p hp).ne_zero)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PrimeDivisorEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap

noncomputable def primeDivisorQuadratic (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ → Finset ℕ)
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R v : ℝ) (U : Finset ℕ) (s : ℕ) : ℂ := by
  classical
  exact if hU : U ⊆ P then
    primeSetQuadraticSum U (fun p hp => hP p (hU hp)) S (W U) (a U) (θ U) Φ R v s
  else 0

theorem primeDivisorQuadratic_pair (P U V : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hU : U ⊆ P) (hV : V ⊆ P)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ → Finset ℕ)
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R v C : ℝ) (M N : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hC : 0 ≤ C) (hM : 0 < M) (hN : 0 < N)
    (hperiod : P.toList.prod ^ 2 ≤ N)
    (hW : ∀ Q ⊆ P, ∀ w ∈ W Q,
      0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * Q.toList.prod / ((N : ℝ) * v)) :
    ‖∑ n ∈ Finset.range N, (1 / ((n + M : ℕ) : ℝ) : ℂ) *
      (primeDivisorQuadratic P hP S W a θ Φ R v U (n + M) *
        conj (primeDivisorQuadratic P hP S W a θ Φ R v V (n + M)))‖ ≤
      C * (4 * correlationWeightBudget Φ Φ C C) *
        ∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then 1 else (Real.sqrt (p : ℝ))⁻¹ := by
  have hb := primeSet_quadratic_correlation P U V hP hU hV S (W U) (W V)
    (a U) (a V) Φ Φ (θ U) (θ V) R v C M N hR hv hC hM hN hperiod (hW U hU) (hW V hV)
  have heq : (∑ n ∈ Finset.range N, (1 / ((n + M : ℕ) : ℝ) : ℂ) *
      (primeDivisorQuadratic P hP S W a θ Φ R v U (n + M) *
        conj (primeDivisorQuadratic P hP S W a θ Φ R v V (n + M)))) =
      ∑ n ∈ Finset.range N,
        primeSetQuadraticSum U (fun p hp => hP p (hU hp)) S (W U) (a U) (θ U) Φ R v (n + M) *
        conj (primeSetQuadraticSum V (fun p hp => hP p (hV hp)) S (W V) (a V) (θ V) Φ R v (n + M)) /
          ((n + M : ℕ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [primeDivisorQuadratic, dite_eq_left hU, dite_eq_left hV,
      Complex.ofReal_natCast]
    ring
  rw [heq]
  exact hb


theorem primeDivisor_quadratic_energy (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ → Finset ℕ)
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R v C lam : ℝ) (M N : ℕ) (c : Finset ℕ → ℂ)
    (hR : 0 < R) (hv : 0 < v) (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hM : 0 < M) (hN : 0 < N) (hperiod : P.toList.prod ^ 2 ≤ N)
    (hW : ∀ Q ⊆ P, ∀ w ∈ W Q,
      0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * Q.toList.prod / ((N : ℝ) * v))
    (hc : ∀ U ∈ P.powerset, ‖c U‖ ≤ lam ^ U.card) :
    (∑ n ∈ Finset.range N, (1 / ((n + M : ℕ) : ℝ)) *
      ‖∑ U ∈ P.powerset, c U * primeDivisorQuadratic P hP S W a θ Φ R v U (n + M)‖ ^ 2) ≤
      (C * (4 * correlationWeightBudget Φ Φ C C)) *
        ∏ p ∈ P, (1 + lam ^ 2 + 2 * lam * (Real.sqrt (p : ℝ))⁻¹) := by
  refine divisor_combination_energy_bound (Finset.range N) P
    (fun n => 1 / ((n + M : ℕ) : ℝ)) c
    (fun U n => primeDivisorQuadratic P hP S W a θ Φ R v U (n + M))
    lam (C * (4 * correlationWeightBudget Φ Φ C C)) hlam ?_ hc ?_
  · unfold correlationWeightBudget
    positivity
  · intro U hU V hV
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using
      primeDivisorQuadratic_pair P U V hP (Finset.mem_powerset.mp hU)
      (Finset.mem_powerset.mp hV) S W a θ Φ R v C M N hR hv hC hM hN hperiod hW


theorem primeDivisor_low_weight_energy (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 10000 ≤ p)
    (S : ∀ p : ℕ, Finset (ZMod p)) (W : Finset ℕ → Finset ℕ)
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R v C u K : ℝ) (M N : ℕ) (c : Finset ℕ → ℂ) (F : Finset ℕ)
    (hK : (P.card : ℝ) ≤ K)
    (hR : 0 < R) (hv : 0 < v) (hC : 0 ≤ C) (hM : 0 < M) (hN : 0 < N)
    (hperiod : P.toList.prod ^ 2 ≤ N)
    (hW : ∀ Q ⊆ P, ∀ w ∈ W Q,
      0 < w ∧ (w : ℝ) ^ 2 ≤ C * R * Q.toList.prod / ((N : ℝ) * v))
    (hc : ∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card)
    (hF : F ⊆ Finset.range N)
    (hweight : ∀ n ∈ F, u ^ (n + M).primeFactors.card ≤ Real.exp (K / 200)) :
    (∑ n ∈ F, (u ^ (n + M).primeFactors.card / ((n + M : ℕ) : ℝ)) *
      ‖∑ U ∈ P.powerset, c U * primeDivisorQuadratic P hP S W a θ Φ R v U (n + M)‖ ^ 2) ≤
      (C * (4 * correlationWeightBudget Φ Φ C C)) * Real.exp (3 * K / 250) := by
  let G := fun n => ∑ U ∈ P.powerset, c U * primeDivisorQuadratic P hP S W a θ Φ R v U (n + M)
  have hbase := primeDivisor_quadratic_energy P hP S W a θ Φ R v C (1 / 16) M N c
    hR hv hC (by norm_num) hM hN hperiod hW hc
  have hB : 0 ≤ C * (4 * correlationWeightBudget Φ Φ C C) := by
    unfold correlationWeightBudget
    positivity
  calc
    _ ≤ ∑ n ∈ F, Real.exp (K / 200) *
        ((1 / ((n + M : ℕ) : ℝ)) * ‖G n‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := mul_le_mul_of_nonneg_right (hweight n hn)
        (show 0 ≤ (1 / ((n + M : ℕ) : ℝ)) * ‖G n‖ ^ 2 by positivity)
      convert hh using 1
      ring
    _ ≤ Real.exp (K / 200) *
        ∑ n ∈ Finset.range N, (1 / ((n + M : ℕ) : ℝ)) * ‖G n‖ ^ 2 := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => by positivity)
    _ ≤ Real.exp (K / 200) *
        ((C * (4 * correlationWeightBudget Φ Φ C C)) *
          ∏ p ∈ P, (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹)) :=
      mul_le_mul_of_nonneg_left hbase (Real.exp_nonneg _)
    _ = (C * (4 * correlationWeightBudget Φ Φ C C)) *
        (Real.exp (K / 200) *
          ∏ p ∈ P, (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (low_weight_euler_bound_scale P hlarge K hK) hB

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SmallPositiveQuadratic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem positiveQuadraticSum_small_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ x, ¬IsUnit x → g x = 0)
    (henergy : (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0)
    (hq : (q : ℝ) ≤ Real.sqrt (R * q / ((s : ℝ) * v))) :
    ‖positiveQuadraticSum g a θ Φ R v s‖ ≤
      SchwartzMap.seminorm ℝ 0 0 Φ * (Real.sqrt H + 1) *
        Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) := by
  let Q := Real.sqrt (R * q / ((s : ℝ) * v))
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  let W := ⌊Real.sqrt (H * R * q / ((s : ℝ) * v))⌋₊
  let weight := fun w : ℕ => realAdditivePhase (θ * v * (w : ℝ) ^ 2 / q) ^ s *
    Φ ((s : ℝ) * v * (w : ℝ) ^ 2 / (R * q))
  have hW : (W : ℝ) ≤ Real.sqrt H * Q := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans_eq
    have he : H * R * q / ((s : ℝ) * v) = H * (R * q / ((s : ℝ) * v)) := by ring
    rw [he, Real.sqrt_mul hH]
  have hw (w : ℕ) (_hw : w ∈ Finset.Ioc 0 W) :
      ‖weight w‖ ≤ SchwartzMap.seminorm ℝ 0 0 Φ := by
    simp only [weight, norm_mul, norm_pow, norm_realAdditivePhase, one_pow, one_mul]
    exact Φ.norm_le_seminorm ℝ _
  have hb := small_kernel_quadratic_sum_bound q W g hg henergy (a * (s : ZMod q)) weight
    (SchwartzMap.seminorm ℝ 0 0 Φ) (Real.sqrt H) Q (by positivity) hQ hq hW hw
  rw [positiveQuadraticSum_eq_cutoff g a θ Φ R v H s s hR hv hs le_rfl hΦ]
  have he : quadraticDensitySum g (quadraticCompactCutoff q R v H s) a θ Φ R v s =
      (Q : ℂ)⁻¹ * ∑ w ∈ Finset.Ioc 0 W, g ((a * (s : ZMod q)) * (w : ZMod q) ^ 2) * weight w := by
    unfold quadraticDensitySum
    congr 1
    apply Finset.sum_congr rfl
    intro w hw
    have hx : a * (w : ZMod q) ^ 2 * (s : ZMod q) =
        (a * (s : ZMod q)) * (w : ZMod q) ^ 2 := by ring
    simp only [quadraticDensityTerm, weight, hx]
    ring
  rw [he]
  exact hb

theorem sqrt_two_pow_succ (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (n + 1)) = Real.sqrt 2 * (Real.sqrt 2) ^ n := by
  have hp : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [hp, pow_succ, mul_comm]

theorem primeSet_modulus_primeFactors (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    U.toList.prod.primeFactors = U := by
  have he : U.toList.prod = ∏ p ∈ U, p := by simp
  rw [he, Nat.primeFactors_prod hU]

theorem primeSet_positive_small_bound (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (a : ZMod U.toList.prod)
    (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0)
    (hq : (U.toList.prod : ℝ) ≤ Real.sqrt (R * U.toList.prod / ((s : ℝ) * v))) :
    let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime U hU)).ne'⟩
    ‖positiveQuadraticSum
      (densityFourier (densityCRTList U.toList (primeSet_list_prime U hU) (primeSet_list_coprime U hU) D).value)
      a θ Φ R v s‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 Φ * (Real.sqrt H + 1) * Real.sqrt 2) * (Real.sqrt 2) ^ U.card := by
  intro _
  have hb := positiveQuadraticSum_small_bound
    (densityFourier (densityCRTList U.toList (primeSet_list_prime U hU) (primeSet_list_coprime U hU) D).value)
    (densityCRTList U.toList (primeSet_list_prime U hU) (primeSet_list_coprime U hU) D).fourier_nonunit
    (densityCRTList_energy _ _ _ _) a θ Φ R v H s hR hv hH hs hΦ hq
  rw [primeSet_modulus_primeFactors U hU, sqrt_two_pow_succ] at hb
  exact hb.trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PositiveQuadraticUniformBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem positiveQuadraticSum_uniform_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖positiveQuadraticSum g a θ Φ R v s‖ ≤
      B * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H := by
  let Q := Real.sqrt (R * q / ((s : ℝ) * v))
  let W := ⌊Real.sqrt (H * R * q / ((s : ℝ) * v))⌋₊
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg 0)
  have hΦ0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 Φ := by positivity
  have hW : (W : ℝ) ≤ Real.sqrt H * Q := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans_eq
    have he : H * R * q / ((s : ℝ) * v) = H * (R * q / ((s : ℝ) * v)) := by ring
    rw [he, Real.sqrt_mul hH]
  rw [positiveQuadraticSum_eq_cutoff g a θ Φ R v H s s hR hv hs le_rfl hΦ]
  change ‖(Q : ℂ)⁻¹ * ∑ w ∈ Finset.Ioc 0 W, quadraticDensityTerm g a θ Φ R v s w‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ]
  have hsum : ‖∑ w ∈ Finset.Ioc 0 W, quadraticDensityTerm g a θ Φ R v s w‖ ≤
      (W : ℝ) * (B * SchwartzMap.seminorm ℝ 0 0 Φ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _w ∈ Finset.Ioc 0 W, B * SchwartzMap.seminorm ℝ 0 0 Φ := by
        apply Finset.sum_le_sum
        intro w _
        simp only [quadraticDensityTerm, norm_mul, norm_pow, norm_realAdditivePhase,
          one_pow, mul_one]
        exact mul_le_mul (hg _) (Φ.norm_le_seminorm ℝ _) (norm_nonneg _) hB
      _ = _ := by simp
  calc
    _ ≤ Q⁻¹ * ((W : ℝ) * (B * SchwartzMap.seminorm ℝ 0 0 Φ)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hQ.le)
    _ ≤ Q⁻¹ * ((Real.sqrt H * Q) * (B * SchwartzMap.seminorm ℝ 0 0 Φ)) := by gcongr
    _ = _ := by field_simp

theorem positiveQuadraticSum_energy_uniform_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (hg : (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖positiveQuadraticSum g a θ Φ R v s‖ ≤
      Real.sqrt q * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H := by
  apply positiveQuadraticSum_uniform_bound g (Real.sqrt q) _ a θ Φ R v H s hR hv hH hs hΦ
  intro x
  apply Real.le_sqrt_of_sq_le
  exact (Finset.single_le_sum (fun y _ => sq_nonneg ‖g y‖) (Finset.mem_univ x)).trans hg

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PrimeSetDivisorSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem primeSet_modulus_squarefree (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Squarefree Q.toList.prod := by
  simpa using primeSubset_product_squarefree Q hQ

theorem sum_primeSet_divisors (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (f : ℕ → ℂ) :
    (∑ d ∈ Q.toList.prod.divisors, f d) = ∑ U ∈ Q.powerset, f U.toList.prod := by
  classical
  have hQpos : 0 < Q.toList.prod := prime_list_prod_pos _ (primeSet_list_prime Q hQ)
  have hQsf := primeSet_modulus_squarefree Q hQ
  symm
  apply Finset.sum_bij (fun U _ => U.toList.prod)
  · intro U hU
    exact Nat.mem_divisors.mpr ⟨primeSet_prod_dvd_of_subset Q U (Finset.mem_powerset.mp hU), hQpos.ne'⟩
  · intro U hU V hV huv
    apply primeSubset_product_injective Q hQ (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV)
    simpa using huv
  · intro d hd
    have hdQ := (Nat.mem_divisors.mp hd).1
    have hdsf : Squarefree d := hQsf.squarefree_of_dvd hdQ
    have hsub : d.primeFactors ⊆ Q := by
      intro p hp
      rw [← primeSet_modulus_primeFactors Q hQ]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdQ, hQpos.ne'⟩
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
    simpa using Nat.prod_primeFactors_of_squarefree hdsf
  · intro U _
    rfl

end Ostmann

end OAI

end
