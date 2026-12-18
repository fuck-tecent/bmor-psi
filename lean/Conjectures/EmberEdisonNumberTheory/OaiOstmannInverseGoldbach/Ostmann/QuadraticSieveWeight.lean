import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmallKernelScales
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCollision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Mathlib.RingTheory.Coprime.Lemmas
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseMellinCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.StableBiasOrientation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticEnergyExponent.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_quadratic_energy_exponent (A B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      Real.sqrt (A * Real.exp (3 * T ^ (9999999 / 10000000 : ℝ) / 250) +
        B * Real.exp (-9 * T ^ (9999999 / 10000000 : ℝ))) ≤
        Real.exp ((3 / 500 + ε) * T ^ (9999999 / 10000000 : ℝ)) := by
  have hk := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9999999 / 10000000)).eventually_ge_atTop
    ((A + B) / (2 * ε))
  filter_upwards [hk, eventually_ge_atTop (1 : ℝ)] with T hbound hT
  let K := T ^ (9999999 / 10000000 : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc : A + B ≤ Real.exp (2 * ε * K) := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hbound
    have he := Real.add_one_le_exp (2 * ε * K)
    dsimp [K]
    nlinarith
  have hd : Real.exp (-9 * K) ≤ Real.exp (3 * K / 250) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsum : A * Real.exp (3 * K / 250) + B * Real.exp (-9 * K) ≤
      Real.exp (2 * (3 / 500 + ε) * K) := by
    calc
      _ ≤ (A + B) * Real.exp (3 * K / 250) := by
        have hh := mul_le_mul_of_nonneg_left hd hB
        nlinarith only [hh]
      _ ≤ Real.exp (2 * ε * K) * Real.exp (3 * K / 250) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (Real.sqrt_le_sqrt hsum).trans_eq
  rw [← Real.exp_half]
  congr 1
  ring

theorem eventual_dyadic_positive_norm (C₀ H ε : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hε : 0 < ε) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (N : ℕ) (S : Finset ℕ) (u : ℝ),
      (∀ p ∈ P, 10000 ≤ p) → 0 < N → 2 * P.toList.prod ^ 2 ≤ N →
      (2 * N : ℝ) ≤ Real.exp (C₀ * T) → (P.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s ∈ Finset.Ioc N (2 * N)) →
      (∀ s ∈ S, P.toList.prod.Coprime s) → 2 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p))
        (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
        (R v : ℝ) (c : Finset ℕ → ℂ),
      0 < R → 0 < v → (∀ U ∈ P.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖∑ U ∈ P.powerset, c U * primeDivisorPositive P hP D a θ Φ R v U s‖ ^ 2) ≤
        Real.exp ((3 / 500 + ε) * T ^ (9999999 / 10000000 : ℝ)) := by
  have hnum := eventual_quadratic_energy_exponent
    (H * (4 * correlationWeightBudget Φ Φ H H))
    (H * (SchwartzMap.seminorm ℝ 0 0 Φ) ^ 2) ε (by positivity) hε
  filter_upwards [eventual_dyadic_positive_energy C₀, hnum] with T hT hn
  intro P hP N S u hlarge hN hsize hcut hcard hS hrange hcop hu huU D a θ R v c hR hv hc
  exact (Real.sqrt_le_sqrt (hT P hP N S u hlarge hN hsize hcut hcard hS hrange hcop hu huU
    D a θ Φ R v H c hR hv hH hΦ hc)).trans hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveFinite.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators Classical

def QuadraticSieveBound (M N : ℕ) (K : ℝ) : Prop :=
  ∀ b : ℕ → ℂ, (∑ m ∈ oddSquarefreeRange M, ‖quadraticSieveSum N b m‖ ^ 2) ≤
    K * quadraticSieveEnergy N b

 theorem oddSquarefreeRange_card_le (N : ℕ) : (oddSquarefreeRange N).card ≤ N := by
  calc
    _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp

 theorem quadraticSieveSum_trivial (N m : ℕ) (b : ℕ → ℂ) :
    ‖quadraticSieveSum N b m‖ ^ 2 ≤ (N : ℝ) * quadraticSieveEnergy N b := by
  let I := oddSquarefreeRange N
  let u : I → ℂ := fun n => (jacobiSym (n.val : ℤ) m : ℂ)
  let v : I → ℂ := fun n => b n.val
  have hh := finite_complex_cauchy_schwarz u v
  have hid : star u ⬝ᵥ v = quadraticSieveSum N b m := by
    change (∑ n : I, star ((jacobiSym (n.val : ℤ) m : ℂ)) * b n.val) = _
    calc
      _ = ∑ n ∈ I, star ((jacobiSym (n : ℤ) m : ℂ)) * b n :=
        Finset.sum_coe_sort I (fun n : ℕ => star ((jacobiSym (n : ℤ) m : ℂ)) * b n)
      _ = quadraticSieveSum N b m := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [star_intCast]
        ring
  have hu : (∑ n : I, ‖u n‖ ^ 2) ≤ N := by
    calc
      _ ≤ ∑ _n : I, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        rcases jacobiSym.trichotomy (n.val : ℤ) m with h | h | h <;> simp [u, h]
      _ = (I.card : ℝ) := by simp
      _ ≤ N := by exact_mod_cast oddSquarefreeRange_card_le N
  have hv : (∑ n : I, ‖v n‖ ^ 2) = quadraticSieveEnergy N b := by
    exact Finset.sum_coe_sort I (fun n : ℕ => ‖b n‖ ^ 2)
  rw [hid, hv] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

 theorem quadraticSieveBound_trivial (M N : ℕ) : QuadraticSieveBound M N ((M : ℝ) * N) := by
  intro b
  have hE : 0 ≤ quadraticSieveEnergy N b := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _m ∈ oddSquarefreeRange M, (N : ℝ) * quadraticSieveEnergy N b := by
      exact Finset.sum_le_sum (fun m _ => quadraticSieveSum_trivial N m b)
    _ = (oddSquarefreeRange M).card * ((N : ℝ) * quadraticSieveEnergy N b) := by simp
    _ ≤ (M : ℝ) * ((N : ℝ) * quadraticSieveEnergy N b) := by
      gcongr
      exact_mod_cast oddSquarefreeRange_card_le M
    _ = _ := by ring

 theorem quadraticTranspose_of_bound {M N : ℕ} {K : ℝ}
    (h : QuadraticSieveBound M N K) (b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticTransposeSum N b m‖ ^ 2) ≤
      2 * K * quadraticSieveEnergy N b := by
  have h1 := h b
  have h3 := h (reciprocityTwist b)
  rw [quadraticSieveEnergy_reciprocityTwist] at h3
  have ht : (∑ u ∈ oddSquarefreeRange M, ‖quadraticTransposeSum N b u‖ ^ 2) ≤
      (∑ u ∈ oddSquarefreeRange M, ‖quadraticSieveSum N b u‖ ^ 2) +
      ∑ u ∈ oddSquarefreeRange M, ‖quadraticSieveSum N (reciprocityTwist b) u‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u hu
    have huodd := (Finset.mem_filter.mp hu).2.1
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp huodd) with hu1 | hu3
    · rw [quadraticTransposeSum_one_mod_four N b u hu1]
      linarith [sq_nonneg ‖quadraticSieveSum N (reciprocityTwist b) u‖]
    · rw [quadraticTransposeSum_three_mod_four N b u hu3]
      linarith [sq_nonneg ‖quadraticSieveSum N b u‖]
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveMonotone.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem oddSquarefreeRange_mono {N R : ℕ} (h : N ≤ R) :
    oddSquarefreeRange N ⊆ oddSquarefreeRange R := by
  intro n hn
  obtain ⟨hrange, hodd, hsq⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hrange).1, (Finset.mem_Icc.mp hrange).2.trans h⟩, hodd, hsq⟩

 theorem QuadraticSieveBound.mono_constant {M N : ℕ} {K L : ℝ}
    (h : QuadraticSieveBound M N K) (hKL : K ≤ L) : QuadraticSieveBound M N L := by
  intro b
  exact (h b).trans (mul_le_mul_of_nonneg_right hKL
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

 theorem QuadraticSieveBound.mono_first {M R N : ℕ} {K : ℝ}
    (hMR : M ≤ R) (h : QuadraticSieveBound R N K) : QuadraticSieveBound M N K := by
  intro b
  apply le_trans _ (h b)
  exact Finset.sum_le_sum_of_subset_of_nonneg (oddSquarefreeRange_mono hMR)
    (fun _ _ _ => sq_nonneg _)

 theorem quadraticSieveSum_restrict {N R : ℕ} (hNR : N ≤ R) (b : ℕ → ℂ) (m : ℕ) :
    quadraticSieveSum R (fun n => if n ∈ oddSquarefreeRange N then b n else 0) m =
      quadraticSieveSum N b m := by
  have hs := Finset.sum_subset (oddSquarefreeRange_mono hNR)
    (f := fun n => (if n ∈ oddSquarefreeRange N then b n else 0) * (jacobiSym (n : ℤ) m : ℂ))
    (by intro n _ hn; simp [hn])
  simpa only [Finset.sum_ite_mem, ite_mul, zero_mul, Finset.inter_self, quadraticSieveSum] using hs.symm

 theorem quadraticSieveEnergy_restrict {N R : ℕ} (hNR : N ≤ R) (b : ℕ → ℂ) :
    quadraticSieveEnergy R (fun n => if n ∈ oddSquarefreeRange N then b n else 0) =
      quadraticSieveEnergy N b := by
  have hs := Finset.sum_subset (oddSquarefreeRange_mono hNR)
    (f := fun n => ‖(if n ∈ oddSquarefreeRange N then b n else 0)‖ ^ 2)
    (by intro n _ hn; simp [hn])
  simpa only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_mem, Finset.inter_self, quadraticSieveEnergy] using hs.symm

 theorem QuadraticSieveBound.mono_second {M N R : ℕ} {K : ℝ}
    (hNR : N ≤ R) (h : QuadraticSieveBound M R K) : QuadraticSieveBound M N K := by
  intro b
  have hh := h (fun n => if n ∈ oddSquarefreeRange N then b n else 0)
  simpa only [quadraticSieveSum_restrict hNR, quadraticSieveEnergy_restrict hNR] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveDivisibility.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem mem_oddSquarefreeRange_mul {s r N : ℕ} (hs : Squarefree s) (ho : Odd s) :
    s * r ∈ oddSquarefreeRange N ↔
      r ∈ oddSquarefreeRange (N / s) ∧ s.Coprime r := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
  constructor
  · intro h
    obtain ⟨hrange, hodd, hsq⟩ := Finset.mem_filter.mp h
    obtain ⟨hcop, _, hrsq⟩ := Nat.squarefree_mul_iff.mp hsq
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hrsq.ne_zero,
      (Nat.le_div_iff_mul_le hs0).mpr ?_⟩, hodd.of_dvd_nat (dvd_mul_left r s), hrsq⟩, hcop⟩
    simpa only [Nat.mul_comm] using (Finset.mem_Icc.mp hrange).2
  · rintro ⟨hr, hcop⟩
    obtain ⟨hrange, hodd, hsq⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hs0 (Finset.mem_Icc.mp hrange).1, ?_⟩,
      ho.mul hodd, (Nat.squarefree_mul hcop).mpr ⟨hs, hsq⟩⟩
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hs0).mp (Finset.mem_Icc.mp hrange).2

 theorem sum_oddSquarefree_multiples {R : Type*} [AddCommMonoid R]
    (s N : ℕ) (hs : Squarefree s) (ho : Odd s) (f : ℕ → R) :
    (∑ n ∈ (oddSquarefreeRange N).filter (fun n => s ∣ n), f n) =
      ∑ r ∈ (oddSquarefreeRange (N / s)).filter (fun r => s.Coprime r), f (s * r) := by
  symm
  apply Finset.sum_bij (fun r _ => s * r)
  · intro r hr
    exact Finset.mem_filter.mpr
      ⟨(mem_oddSquarefreeRange_mul hs ho).mpr (Finset.mem_filter.mp hr), dvd_mul_right s r⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) hab
  · intro n hn
    obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
    have he : s * (n / s) = n := Nat.mul_div_cancel' hd
    refine ⟨n / s, ?_, he⟩
    apply Finset.mem_filter.mpr
    exact (mem_oddSquarefreeRange_mul hs ho).mp (he.symm ▸ hn)
  · intro _ _
    rfl

noncomputable def quadraticDivisibilityCoeff (s : ℕ) (b : ℕ → ℂ) (r : ℕ) : ℂ :=
  if s.Coprime r then b (s * r) else 0

 theorem quadraticTransposeSum_divisibility (s N : ℕ) (hs : Squarefree s) (ho : Odd s)
    (b : ℕ → ℂ) (m : ℤ) :
    quadraticTransposeSum N (fun n => if s ∣ n then b n else 0) m =
      (jacobiSym m s : ℂ) * quadraticTransposeSum (N / s) (quadraticDivisibilityCoeff s b) m := by
  unfold quadraticTransposeSum
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, sum_oddSquarefree_multiples s N hs ho]
  simp only [quadraticDivisibilityCoeff, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2.ne_zero
  rw [jacobiSym.mul_right' m hs.ne_zero hr0]
  push_cast
  ring

 theorem quadraticSieveEnergy_divisibility (s N : ℕ) (hs : Squarefree s) (ho : Odd s)
    (b : ℕ → ℂ) :
    quadraticSieveEnergy (N / s) (quadraticDivisibilityCoeff s b) =
      quadraticSieveEnergy N (fun n => if s ∣ n then b n else 0) := by
  unfold quadraticSieveEnergy quadraticDivisibilityCoeff
  simp only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ← Finset.sum_filter]
  exact (sum_oddSquarefree_multiples s N hs ho (fun n => ‖b n‖ ^ 2)).symm

 theorem quadratic_divisibility_energy {s M N : ℕ} {K : ℝ}
    (hs : Squarefree s) (ho : Odd s) (h : QuadraticSieveBound M (N / s) K)
    (b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M,
      ‖quadraticTransposeSum N (fun n => if s ∣ n then b n else 0) m‖ ^ 2) ≤
      2 * K * quadraticSieveEnergy N (fun n => if s ∣ n then b n else 0) := by
  have hb := quadraticTranspose_of_bound h (quadraticDivisibilityCoeff s b)
  rw [quadraticSieveEnergy_divisibility s N hs ho] at hb
  apply le_trans _ hb
  apply Finset.sum_le_sum
  intro m _
  rw [quadraticTransposeSum_divisibility s N hs ho, norm_mul, mul_pow]
  rcases jacobiSym.trichotomy (m : ℤ) s with hm | hm | hm <;> simp [hm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPairPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

 theorem principal_character_intCast {d : ℕ} (m : ℤ) :
    (1 : DirichletCharacter ℂ d) (m : ZMod d) =
      if m.gcd d = 1 then 1 else 0 := by
  have hu : IsUnit (m : ZMod d) ↔ m.gcd d = 1 := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
  split_ifs with hm
  · exact MulChar.one_apply (hu.mpr hm)
  · exact (1 : DirichletCharacter ℂ d).map_nonunit (fun h => hm (hu.mp h))

 theorem jacobi_pair_complex {n₁ n₂ : ℕ} (h₁ : Squarefree n₁)
    (h₂ : Squarefree n₂) [NeZero (quadraticPairKernel n₁ n₂)] (m : ℤ) :
    (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) =
      (1 : DirichletCharacter ℂ (n₁.gcd n₂)) (m : ZMod (n₁.gcd n₂)) *
      jacobiComplex (quadraticPairKernel n₁ n₂) (m : ZMod (quadraticPairKernel n₁ n₂)) := by
  rw [principal_character_intCast, jacobiComplex_intCast, ← Int.cast_mul,
    jacobi_pair_kernel h₁ h₂]
  split_ifs <;> simp

 theorem quadratic_pair_poisson {n₁ n₂ : ℕ} (h₁ : Squarefree n₁)
    (h₂ : Squarefree n₂) (ho₁ : Odd n₁) (ho₂ : Odd n₂)
    [NeZero (n₁.gcd n₂)] [NeZero (quadraticPairKernel n₁ n₂)]
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    (∑' m : ℤ, (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) * ψ ((m : ℝ) / X)) =
      (X : ℂ) / quadraticPairKernel n₁ n₂ *
      gaussSum (jacobiComplex (quadraticPairKernel n₁ n₂)) ZMod.stdAddChar *
      ∑' h : ℤ, 𝓕 ψ ((h : ℝ) * X / (n₁.gcd n₂ * quadraticPairKernel n₁ n₂ : ℕ)) *
        additiveFourier (1 : DirichletCharacter ℂ (n₁.gcd n₂))
          (-((quadraticPairKernel n₁ n₂ : ZMod (n₁.gcd n₂))⁻¹ * (h : ZMod (n₁.gcd n₂)))) *
        jacobiComplex (quadraticPairKernel n₁ n₂) (n₁.gcd n₂ : ZMod (quadraticPairKernel n₁ n₂)) *
        jacobiComplex (quadraticPairKernel n₁ n₂) (h : ZMod (quadraticPairKernel n₁ n₂)) := by
  simp_rw [jacobi_pair_complex h₁ h₂]
  have hp := scaled_quadratic_character_poisson
    (quadraticPairKernel_coprime_gcd h₁ h₂)
    (1 : DirichletCharacter ℂ (n₁.gcd n₂))
    (jacobiComplex (quadraticPairKernel n₁ n₂))
    (jacobiComplex_squarefree_primitive _ (quadraticPairKernel_squarefree h₁ h₂)
      (quadraticPairKernel_odd ho₁ ho₂))
    (jacobiComplex_isQuadratic _) 0 ψ X hX
  simpa only [sub_zero, zero_mul, AddChar.map_zero_eq_one, mul_one] using hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCoprimeMask.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_moebius_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using h

 theorem coprime_mask_moebius (q n : ℕ) (hq : q ≠ 0) :
    (if n.Coprime q then (1 : ℤ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ n then ArithmeticFunction.moebius d else 0 := by
  have hg : n.gcd q ≠ 0 := Nat.gcd_ne_zero_right hq
  have hf : q.divisors.filter (fun d => d ∣ n) = (n.gcd q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩
      exact ⟨Nat.dvd_gcd hdn hdq, hg⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨hd.trans (Nat.gcd_dvd_right n q), hq⟩,
        hd.trans (Nat.gcd_dvd_left n q)⟩
  rw [← Finset.sum_filter, hf, quadratic_moebius_divisor_sum]

 theorem principal_character_moebius {q : ℕ} [NeZero q] (n : ℤ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      ∑ d ∈ q.divisors, if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (coprime_mask_moebius q n.natAbs (NeZero.ne q))
  have hp : (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      if n.natAbs.Coprime q then 1 else 0 := by
    rw [principal_character_intCast]
    rfl
  simpa only [hp, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_sum, Int.natCast_dvd] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCoprimePoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

 theorem quadratic_scaled_poisson (ψ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    (∑' n : ℤ, ψ ((n : ℝ) / X)) = (X : ℂ) * ∑' n : ℤ, 𝓕 ψ ((n : ℝ) * X) := by
  have hp := (positiveDilate ψ X⁻¹ (inv_pos.mpr hX)).tsum_eq_tsum_fourier 0
  simpa [positiveDilate_apply, positiveDilate_fourier, inv_mul_eq_div,
    tsum_mul_left] using hp

 theorem quadratic_tsum_multiples {d : ℕ} (hd : d ≠ 0) (f : ℤ → ℂ) :
    (∑' n : ℤ, if (d : ℤ) ∣ n then f n else 0) = ∑' n : ℤ, f (d * n) := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  have hi : Function.Injective (fun n : ℤ => (d : ℤ) * n) := mul_right_injective₀ hd'
  have hs : Function.support (fun n : ℤ => if (d : ℤ) ∣ n then f n else 0) ⊆
      Set.range (fun n : ℤ => (d : ℤ) * n) := by
    intro n hn
    by_cases h : (d : ℤ) ∣ n
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, hk.symm⟩
    · simp [h] at hn
  simpa only [dvd_mul_right, ite_true] using (hi.tsum_eq hs).symm

 theorem quadratic_scaled_summable (ψ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℤ => ‖ψ ((n : ℝ) / X)‖) := by
  simpa only [positiveDilate_apply, inv_mul_eq_div] using
    schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))

 theorem quadratic_coprime_poisson {q : ℕ} [NeZero q]
    (ψ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    (∑' n : ℤ, (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
        ∑' n : ℤ, 𝓕 ψ ((n : ℝ) * X / d) := by
  have hs (d : ℕ) : Summable (fun n : ℤ => (ArithmeticFunction.moebius d : ℂ) *
      (if (d : ℤ) ∣ n then ψ ((n : ℝ) / X) else 0)) := by
    apply Summable.of_norm_bounded
      ((quadratic_scaled_summable ψ hX).mul_left ‖(ArithmeticFunction.moebius d : ℂ)‖)
    intro n
    split_ifs
    · simp only [norm_mul, le_refl]
    · simp only [mul_zero, norm_zero]
      positivity
  calc
    _ = ∑' n : ℤ, ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (if (d : ℤ) ∣ n then ψ ((n : ℝ) / X) else 0) := by
      apply tsum_congr
      intro n
      rw [principal_character_moebius, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑' n : ℤ, if (d : ℤ) ∣ n then ψ ((n : ℝ) / X) else 0 := by
      rw [Summable.tsum_finsetSum (fun d _ => hs d)]
      simp only [tsum_mul_left]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
      rw [quadratic_tsum_multiples hd0]
      have he : (fun n : ℤ => ψ (((d * n : ℤ) : ℝ) / X)) =
          fun n : ℤ => ψ ((n : ℝ) / (X / d)) := by
        funext n
        congr 1
        push_cast
        field_simp
      rw [he, quadratic_scaled_poisson ψ (div_pos hX hdR)]
      simp only [mul_div_assoc, mul_assoc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticTotientMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_totient_moebius (q : ℕ) (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / d) = (q.totient : ℝ) / q := by
  have hsum (n : ℕ) (_hn : 0 < n) :
      (∑ d ∈ n.divisors, (d.totient : ℝ)) = (n : ℝ) := by
    exact_mod_cast Nat.sum_totient n
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)).mp hsum
    q (Nat.pos_of_ne_zero hq)
  have hm' := (Nat.sum_divisorsAntidiagonal (n := q)
    (fun d e => (ArithmeticFunction.moebius d : ℝ) * (e : ℝ))).symm.trans hm
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  apply (mul_right_cancel₀ hqR)
  rw [div_mul_cancel₀ _ hqR, Finset.sum_mul]
  calc
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)
        (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne' : (d : ℝ) ≠ 0)]
      ring
    _ = _ := hm'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCoprimeMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

noncomputable def quadraticCoprimeRemainder (q : ℕ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) : ℂ :=
  ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
    ∑' n : ℤ, if n = 0 then 0 else 𝓕 ψ ((n : ℝ) * X / d)

 theorem quadratic_coprime_main {q : ℕ} [NeZero q]
    (ψ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    (∑' n : ℤ, (1 : DirichletCharacter ℂ q) (n : ZMod q) * ψ ((n : ℝ) / X)) =
      ((X : ℂ) * q.totient / q) * 𝓕 ψ 0 + quadraticCoprimeRemainder q ψ X := by
  have hs (d : ℕ) (hd : d ∈ q.divisors) :
      (∑' n : ℤ, 𝓕 ψ ((n : ℝ) * X / d)) = 𝓕 ψ 0 +
        ∑' n : ℤ, if n = 0 then 0 else 𝓕 ψ ((n : ℝ) * X / d) := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hnorm := quadratic_scaled_summable (𝓕 ψ) (div_pos hdR hX)
    have hsum : Summable (fun n : ℤ => 𝓕 ψ ((n : ℝ) * X / d)) := by
      apply Summable.of_norm
      simpa only [div_div_eq_mul_div] using hnorm
    simpa only [Int.cast_zero, zero_mul, zero_div] using hsum.tsum_eq_add_tsum_ite 0
  have hcoef : (∑ d ∈ q.divisors,
      (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ)) = (X : ℂ) * q.totient / q := by
    have ht := congrArg (fun x : ℝ => (x : ℂ)) (quadratic_totient_moebius q (NeZero.ne q))
    simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_intCast,
      Complex.ofReal_natCast] at ht
    calc
      _ = (X : ℂ) * ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) / d := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        push_cast
        ring
      _ = _ := by rw [ht]; ring
  rw [quadratic_coprime_poisson ψ hX]
  calc
    _ = ∑ d ∈ q.divisors,
        ((ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) * 𝓕 ψ 0 +
        (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
          ∑' n : ℤ, if n = 0 then 0 else 𝓕 ψ ((n : ℝ) * X / d)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hs d hd, mul_add]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcoef]
      rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelCoordinateIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem rawKernel_pairing_add {p : ℕ} [NeZero p]
    (k f₁ f₂ g₁ g₂ : ZMod p → ℂ) :
    (∑ x, conj (f₁ x + f₂ x) * rawAdditiveKernelAction k (fun x => g₁ x + g₂ x) x) =
      (∑ x, conj (f₁ x) * rawAdditiveKernelAction k g₁ x) +
      (∑ x, conj (f₁ x) * rawAdditiveKernelAction k g₂ x) +
      (∑ x, conj (f₂ x) * rawAdditiveKernelAction k g₁ x) +
      (∑ x, conj (f₂ x) * rawAdditiveKernelAction k g₂ x) := by
  rw [rawAdditiveKernelAction_add_input]
  simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem centeredSupportProjection_pairing_range {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (f g : ZMod p → ℂ) :
    (∑ x, conj (centeredSupportProjection S f x) * centeredSupportProjection S g x) =
      ∑ x, conj (centeredSupportProjection S f x) * g x := by
  rw [centeredSupportProjection_pairing, centeredSupportProjection_idempotent]


theorem kernel_centered_coordinate_identity {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (k : ZMod p → ℂ)
    (hk : ∀ c, conj ((p : ℂ) * additiveFourier k c) = (p : ℂ) * additiveFourier k c)
    (a b : ZMod p) (ha : a ∈ S) (hb : b ∈ Finset.univ \ S) :
    k (a - b) = residueKernelScalar S k +
      (∑ x, conj (residueKernelSide (Finset.univ \ S) S k x) *
        centeredSupportProjection (Finset.univ \ S) (residuePointVector b) x) +
      (∑ x, conj (centeredSupportProjection S (residuePointVector a) x) *
        residueKernelSide S (Finset.univ \ S) k x) +
      (∑ x, conj (centeredSupportProjection S (residuePointVector a) x) *
        residueKernelLower S (Finset.univ \ S) k
          (centeredSupportProjection (Finset.univ \ S) (residuePointVector b)) x) := by
  let T := Finset.univ \ S
  let A := centeredSupportProjection S (residuePointVector a)
  let B := centeredSupportProjection T (residuePointVector b)
  have harg := congrArg₂ (fun f g : ZMod p → ℂ =>
    ∑ x, conj (f x) * rawAdditiveKernelAction k g x)
    (residuePointVector_decomposition S a ha)
    (residuePointVector_decomposition T b hb)
  have hexpand := rawKernel_pairing_add k (uniformResidueVector S) A (uniformResidueVector T) B
  rw [residuePointVector_kernel] at harg
  have hrow := residueKernel_row_pairing S T k hk B
  have hB : centeredSupportProjection T B = B := centeredSupportProjection_idempotent T _
  rw [hB] at hrow
  have hcol := centeredSupportProjection_pairing_range S (residuePointVector a)
    (rawAdditiveKernelAction k (uniformResidueVector T))
  have hlower := centeredSupportProjection_pairing_range S (residuePointVector a)
    (rawAdditiveKernelAction k B)
  have hlow : residueKernelLower S T k B = centeredSupportProjection S (rawAdditiveKernelAction k B) := by
    unfold residueKernelLower
    rw [hB]
  change k (a - b) = _
  change k (a - b) =
    (∑ x, conj (uniformResidueVector S x) * rawAdditiveKernelAction k (uniformResidueVector T) x) +
      (∑ x, conj (residueKernelSide T S k x) * B x) +
      (∑ x, conj (A x) * centeredSupportProjection S (rawAdditiveKernelAction k (uniformResidueVector T)) x) +
      (∑ x, conj (A x) * residueKernelLower S T k B x)
  rw [hlow, hcol, hlower, ← hrow]
  exact harg.trans hexpand

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem quadratic_divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hek : 1 < ε * k := by
    have hh := (div_lt_iff₀ hε).mp hk
    simpa only [mul_comm] using hh
  have hk0 : k ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, mul_zero] at hek
    linarith
  obtain ⟨D, hD, hb⟩ := exists_divisors_power_bound k
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨D, by positivity, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hnp : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hnb : (n : ℝ) ≤ (n : ℝ) ^ (ε * k) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hek.le
  have hDp : (D : ℝ) ≤ (D : ℝ) ^ k := le_self_pow₀ hD1 hk0
  have hh : (n.divisors.card : ℝ) ^ k ≤ ((D : ℝ) * (n : ℝ) ^ ε) ^ k := by
    calc
      _ ≤ (D : ℝ) * n := by exact_mod_cast hb n hn
      _ ≤ (D : ℝ) ^ k * (n : ℝ) ^ (ε * k) :=
        mul_le_mul hDp hnb (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, Real.rpow_mul hnp.le, Real.rpow_natCast]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk0).mp hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPhaseContinuity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem realAdditivePhase_sub_norm_le (x y : ℝ) :
    ‖realAdditivePhase x - realAdditivePhase y‖ ≤ 2 * Real.pi * |x - y| := by
  have heq : (realAdditivePhase (x - y) - 1) * realAdditivePhase y =
      realAdditivePhase x - realAdditivePhase y := by
    rw [sub_mul, one_mul, ← realAdditivePhase_add, sub_add_cancel]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  rw [mul_comm Complex.I] at hh
  calc
    _ = ‖(realAdditivePhase (x - y) - 1) * realAdditivePhase y‖ := by rw [heq]
    _ = ‖realAdditivePhase (x - y) - 1‖ := by rw [norm_mul, norm_realAdditivePhase, mul_one]
    _ ≤ |2 * Real.pi * (x - y)| := hh
    _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

theorem quadraticDensityTerm_phase_sub_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B)
    (a : ZMod q) (θ θ' : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s w : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖quadraticDensityTerm g a θ Φ R v s w - quadraticDensityTerm g a θ' Φ R v s w‖ ≤
      B * SchwartzMap.seminorm ℝ 0 0 Φ * (2 * Real.pi * H * R * |θ - θ'|) := by
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg 0)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let z : ℝ := (s : ℝ) * v * (w : ℝ) ^ 2 / (R * q)
  by_cases hz : H < z
  · have hzero : Φ ((s : ℝ) * v * (w : ℝ) ^ 2 / (R * q)) = 0 := hΦ z hz
    simp only [quadraticDensityTerm, hzero, mul_zero, sub_self, norm_zero]
    positivity
  have hzH : z ≤ H := le_of_not_gt hz
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have heq (t : ℝ) : realAdditivePhase (t * v * (w : ℝ) ^ 2 / q) ^ s =
      realAdditivePhase (t * (R * z)) := by
    rw [← realAdditivePhase_nat_mul]
    congr 1
    dsimp [z]
    field_simp
  have hphase : ‖realAdditivePhase (θ * (R * z)) - realAdditivePhase (θ' * (R * z))‖ ≤
      2 * Real.pi * H * R * |θ - θ'| := by
    apply (realAdditivePhase_sub_norm_le _ _).trans
    have hdiff : θ * (R * z) - θ' * (R * z) = (θ - θ') * (R * z) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hR.le hz0)]
    have hh := mul_le_mul_of_nonneg_left hzH
      (show 0 ≤ 2 * Real.pi * R * |θ - θ'| by positivity)
    convert hh using 1 <;> ring
  have hdiff : quadraticDensityTerm g a θ Φ R v s w - quadraticDensityTerm g a θ' Φ R v s w =
      g (a * (w : ZMod q) ^ 2 * (s : ZMod q)) *
        (realAdditivePhase (θ * (R * z)) - realAdditivePhase (θ' * (R * z))) * Φ z := by
    simp only [quadraticDensityTerm, heq]
    ring
  rw [hdiff, norm_mul, norm_mul]
  have hh := mul_le_mul (mul_le_mul (hg (a * (w : ZMod q) ^ 2 * (s : ZMod q))) hphase (norm_nonneg _) hB)
    (Φ.norm_le_seminorm ℝ z) (norm_nonneg _) (by positivity)
  exact hh.trans_eq (by ring)

theorem positiveQuadraticSum_phase_sub_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B)
    (a : ZMod q) (θ θ' : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R v H : ℝ) (s : ℕ)
    (hR : 0 < R) (hv : 0 < v) (hH : 0 ≤ H) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖positiveQuadraticSum g a θ Φ R v s - positiveQuadraticSum g a θ' Φ R v s‖ ≤
      B * SchwartzMap.seminorm ℝ 0 0 Φ * (2 * Real.pi * H * R * |θ - θ'|) * Real.sqrt H := by
  let Q := Real.sqrt (R * q / ((s : ℝ) * v))
  let W := ⌊Real.sqrt (H * R * q / ((s : ℝ) * v))⌋₊
  let C := B * SchwartzMap.seminorm ℝ 0 0 Φ * (2 * Real.pi * H * R * |θ - θ'|)
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg 0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : (W : ℝ) ≤ Real.sqrt H * Q := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans_eq
    have he : H * R * q / ((s : ℝ) * v) = H * (R * q / ((s : ℝ) * v)) := by ring
    rw [he, Real.sqrt_mul hH]
  rw [positiveQuadraticSum_eq_cutoff g a θ Φ R v H s s hR hv hs le_rfl hΦ,
    positiveQuadraticSum_eq_cutoff g a θ' Φ R v H s s hR hv hs le_rfl hΦ]
  change ‖(Q : ℂ)⁻¹ * (∑ w ∈ Finset.Ioc 0 W, quadraticDensityTerm g a θ Φ R v s w) -
    (Q : ℂ)⁻¹ * (∑ w ∈ Finset.Ioc 0 W, quadraticDensityTerm g a θ' Φ R v s w)‖ ≤ _
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hQ]
  have hsum : ‖∑ w ∈ Finset.Ioc 0 W,
      (quadraticDensityTerm g a θ Φ R v s w - quadraticDensityTerm g a θ' Φ R v s w)‖ ≤
      (W : ℝ) * C := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _w ∈ Finset.Ioc 0 W, C := Finset.sum_le_sum (fun w _ =>
        quadraticDensityTerm_phase_sub_bound g B hg a θ θ' Φ R v H s w hR hv hH hΦ)
      _ = _ := by simp
  calc
    _ ≤ Q⁻¹ * ((W : ℝ) * C) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hQ.le)
    _ ≤ Q⁻¹ * ((Real.sqrt H * Q) * C) := by gcongr
    _ = _ := by dsimp [C]; field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticScaleContinuity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem inv_sub_abs_le_of_one_le (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x⁻¹ - y⁻¹| ≤ |x - y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have he : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)

theorem sqrt_sub_abs_le_of_one_le (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hsx : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by simpa using hx)
  have hsy : 1 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by simpa using hy)
  have he : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    nlinarith only [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  have hn := congrArg abs he
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x + Real.sqrt y)] at hn
  calc
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = _ := hn

theorem inv_sqrt_sub_abs_le_of_one_le (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x - y| := by
  have hsx : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by simpa using hx)
  have hsy : 1 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by simpa using hy)
  exact (inv_sub_abs_le_of_one_le _ _ hsx hsy).trans (sqrt_sub_abs_le_of_one_le x y hx hy)

theorem quadratic_normalizer_factor (q s : ℕ) (R v : ℝ) (hR : 0 ≤ R) :
    (Real.sqrt (R * q / ((s : ℝ) * v)))⁻¹ =
      Real.sqrt ((s : ℝ) * v / q) * (Real.sqrt R)⁻¹ := by
  have he : R * q / ((s : ℝ) * v) = R * ((q : ℝ) / ((s : ℝ) * v)) := by ring
  rw [he, Real.sqrt_mul hR, mul_inv, ← Real.sqrt_inv ((q : ℝ) / ((s : ℝ) * v)),
    inv_div, mul_comm]

theorem quadraticDensityTerm_scale_sub_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B)
    (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R R' v : ℝ) (s w W : ℕ)
    (hR : 1 ≤ R) (hR' : 1 ≤ R') (hv : 0 ≤ v) (hw : w ≤ W) :
    ‖quadraticDensityTerm g a θ Φ R v s w - quadraticDensityTerm g a θ Φ R' v s w‖ ≤
      B * SchwartzMap.seminorm ℝ 0 1 Φ * ((s : ℝ) * v / q) * W ^ 2 * |R - R'| := by
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg 0)
  have ha : 0 ≤ (s : ℝ) * v / q := by positivity
  have hd : |(s : ℝ) * v * (w : ℝ) ^ 2 / (R * q) -
      (s : ℝ) * v * (w : ℝ) ^ 2 / (R' * q)| ≤
      ((s : ℝ) * v / q) * W ^ 2 * |R - R'| := by
    have he : (s : ℝ) * v * (w : ℝ) ^ 2 / (R * q) -
        (s : ℝ) * v * (w : ℝ) ^ 2 / (R' * q) =
        (((s : ℝ) * v / q) * w ^ 2) * (R⁻¹ - R'⁻¹) := by ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((s : ℝ) * v / q) * w ^ 2)]
    have hw' : (w : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := by gcongr
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw' ha)
      (inv_sub_abs_le_of_one_le R R' hR hR') (abs_nonneg _) (by positivity)
  have he : quadraticDensityTerm g a θ Φ R v s w - quadraticDensityTerm g a θ Φ R' v s w =
      (g (a * (w : ZMod q) ^ 2 * (s : ZMod q)) * realAdditivePhase (θ * v * (w : ℝ) ^ 2 / q) ^ s) *
        (Φ ((s : ℝ) * v * (w : ℝ) ^ 2 / (R * q)) - Φ ((s : ℝ) * v * (w : ℝ) ^ 2 / (R' * q))) := by
    simp only [quadraticDensityTerm]
    ring
  rw [he, norm_mul, norm_mul, norm_pow, norm_realAdditivePhase, one_pow, mul_one]
  have hs := (schwartz_norm_sub_le Φ _ _).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hh := mul_le_mul (hg (a * (w : ZMod q) ^ 2 * (s : ZMod q))) hs (norm_nonneg _) hB
  exact hh.trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticResidueTests.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def quadraticResidueTest (p : ℕ) (t : ℤ) (r : ℕ) : ℝ :=
  (jacobiSym ((r : ℤ) - t) p : ℝ)

theorem quadraticResidueTest_abs_le (p : ℕ) (t : ℤ) (r : ℕ) :
    |quadraticResidueTest p t r| ≤ 1 := by
  rcases jacobiSym.trichotomy ((r : ℤ) - t) p with h | h | h <;>
    simp [quadraticResidueTest, h]

theorem quadraticResidueTest_eq_character (p : ℕ) [NeZero p] (t : ℤ) (r : ℕ) :
    quadraticResidueTest p t r = jacobiCharacter p ((r : ZMod p) - (t : ZMod p)) := by
  rw [quadraticResidueTest, ← jacobiCharacter_intCast]
  simp only [Int.cast_sub, Int.cast_natCast]

theorem quadraticResidueTest_sum_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : ℤ) :
    ∑ r ∈ Finset.range p, quadraticResidueTest p t r = 0 := by
  have heq : (∑ r ∈ Finset.range p, quadraticResidueTest p t r) =
      ∑ a : ZMod p, jacobiCharacter p a := by
    apply Finset.sum_bij (fun (r : ℕ) _ => (r : ZMod p) - (t : ZMod p))
    · intro r hr
      exact Finset.mem_univ _
    · intro r hr s hs he
      have hm := (ZMod.natCast_eq_natCast_iff' r s p).mp (sub_left_injective he)
      simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hr),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hs)] using hm
    · intro a _
      refine ⟨(a + (t : ZMod p)).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
    · intro r hr
      exact quadraticResidueTest_eq_character p t r
  rw [heq]
  exact MulChar.sum_eq_zero_of_ne_one (jacobiCharacter_prime_ne_one p hp2)

theorem quadraticResidueTest_complement_sum_zero (A : Set ℕ) (N p : ℕ)
    [Fact p.Prime] (hp2 : p ≠ 2) (t : ℤ) :
    (∑ r ∈ tailSupport A N p, quadraticResidueTest p t r) +
      (∑ r ∈ Finset.range p \ tailSupport A N p, quadraticResidueTest p t r) = 0 := by
  rw [add_comm, Finset.sum_sdiff (tailSupport_subset A N p)]
  exact quadraticResidueTest_sum_zero p hp2 t

theorem quadraticResidueTest_mod (p : ℕ) [NeZero p] (t : ℤ) (a : ℕ) :
    quadraticResidueTest p t (a % p) = (jacobiSym ((a : ℤ) - t) p : ℝ) := by
  rw [quadraticResidueTest_eq_character, ZMod.natCast_mod,
    ← Int.cast_natCast a, ← Int.cast_sub, jacobiCharacter_intCast]

theorem quadraticResidueTest_negative (p : ℕ) [NeZero p] (t : ℤ) (a : ℕ) :
    quadraticResidueTest p t (negativeResidue p a) = (jacobiSym (-(a : ℤ) - t) p : ℝ) := by
  rw [quadraticResidueTest_eq_character]
  change jacobiCharacter p (((-(a : ZMod p)).val : ZMod p) - (t : ZMod p)) = _
  rw [ZMod.natCast_zmod_val]
  simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast] using
    jacobiCharacter_intCast p (-(a : ℤ) - t)

theorem quadratic_positive_projection (A₀ S : Finset ℕ) (p : ℕ) [NeZero p] (t : ℤ)
    (hS : ∀ a ∈ A₀, a % p ∈ S) :
    (∑ r ∈ S, residueMass A₀ (fun _ => 1 / (A₀.card : ℝ)) p r * quadraticResidueTest p t r) =
      (∑ a ∈ A₀, (jacobiSym ((a : ℤ) - t) p : ℝ)) / A₀.card := by
  change (∑ r ∈ S, fiberMass A₀ (fun _ => 1 / (A₀.card : ℝ)) (fun a => a % p) r *
    quadraticResidueTest p t r) = _
  rw [sum_fiberMass_mul A₀ S _ _ _ hS]
  simp only [quadraticResidueTest_mod]
  rw [← Finset.mul_sum]
  ring

theorem quadratic_negative_projection (B₀ S : Finset ℕ) (p : ℕ) [NeZero p] (t : ℤ)
    (hS : ∀ b ∈ B₀, negativeResidue p b ∈ S) :
    (∑ r ∈ S, fiberMass B₀ (fun _ => 1 / (B₀.card : ℝ)) (negativeResidue p) r * quadraticResidueTest p t r) =
      (∑ b ∈ B₀, (jacobiSym (-(b : ℤ) - t) p : ℝ)) / B₀.card := by
  rw [sum_fiberMass_mul B₀ S _ _ _ hS]
  simp only [quadraticResidueTest_negative]
  rw [← Finset.mul_sum]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBiasSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem residueTestMean_abs_le_one (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ r ∈ S, |f r| ≤ 1) : |residueTestMean S f| ≤ 1 := by
  by_cases hs : S.Nonempty
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
    rw [residueTestMean, abs_div, abs_of_pos hc]
    apply (div_le_one hc).mpr
    calc
      |∑ r ∈ S, f r| ≤ ∑ r ∈ S, |f r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ S, (1 : ℝ) := Finset.sum_le_sum hf
      _ = _ := by simp
  · simp [residueTestMean, Finset.not_nonempty_iff_eq_empty.mp hs]

theorem weighted_bias_threshold (P : Finset ℕ) (w b : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ p ∈ P, 0 ≤ w p) (hb : ∀ p ∈ P, b p ≤ 1) :
    (∑ p ∈ P, w p * b p) - δ * (∑ p ∈ P, w p) ≤
      ∑ p ∈ P.filter (fun p => δ ≤ b p), w p := by
  have hp (p : ℕ) (hp : p ∈ P) :
      w p * b p ≤ δ * w p + if δ ≤ b p then w p else 0 := by
    split_ifs with h
    · nlinarith [mul_le_mul_of_nonneg_left (hb p hp) (hw p hp), mul_nonneg hδ (hw p hp)]
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (hw p hp)
      linarith
  have hh := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hh
  linarith only [hh]

noncomputable def biasedPrimeBand (A : Set ℕ) (N : ℕ) (T δ : ℝ) (t : ℕ → ℤ) : Finset ℕ :=
  (logPrimeBand T).filter fun p => δ ≤ |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))|

theorem biasedPrimeBand_weight (A : Set ℕ) (N : ℕ) (T δ C : ℝ) (t : ℕ → ℤ)
    (hT : 1 ≤ T) (hC : Real.log 2 + 2 * C ≤ T) (hM : MertensEstimate C)
    (hδ : 0 ≤ δ)
    (hbias : δ * T ≤ ∑ p ∈ logPrimeBand T, (Real.log (p : ℝ) / p) *
      |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))|) :
    δ * T / 2 ≤ ∑ p ∈ biasedPrimeBand A N T (δ / 4) t, Real.log (p : ℝ) / p := by
  have htotal : (∑ p ∈ logPrimeBand T, Real.log (p : ℝ) / p) ≤ 2 * T := by
    linarith [(logPrimeBand_weight_bounds T C hT hM).2]
  have hw (p : ℕ) (hp : p ∈ logPrimeBand T) : 0 ≤ Real.log (p : ℝ) / p :=
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  have hh := weighted_bias_threshold (logPrimeBand T) (fun p => Real.log (p : ℝ) / p)
    (fun p => |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))|)
    (δ / 4) (by positivity) hw
    (fun p _ => residueTestMean_abs_le_one _ _ (fun r _ => quadraticResidueTest_abs_le p (t p) r))
  change _ ≤ ∑ p ∈ biasedPrimeBand A N T (δ / 4) t, Real.log (p : ℝ) / p at hh
  nlinarith only [hh, hbias, mul_nonneg hδ (sub_nonneg.mpr htotal)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap BigOperators

noncomputable def quadraticSieveBump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def quadraticSieveWeight : 𝓢(ℝ, ℂ) :=
  (quadraticSieveBump.hasCompactSupport.comp_left
    (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp quadraticSieveBump.contDiff)

theorem quadraticSieveWeight_apply (x : ℝ) :
    quadraticSieveWeight x = (quadraticSieveBump x : ℂ) := rfl

theorem quadraticSieveBump_nonneg (x : ℝ) : 0 ≤ quadraticSieveBump x :=
  quadraticSieveBump.nonneg

theorem quadraticSieveBump_le_one (x : ℝ) : quadraticSieveBump x ≤ 1 :=
  quadraticSieveBump.le_one

theorem quadraticSieveWeight_eq_one {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    quadraticSieveWeight x = 1 := by
  have hh : quadraticSieveBump x = 1 := quadraticSieveBump.one_of_mem_closedBall (by
    change |x - 3 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2])
  rw [quadraticSieveWeight_apply, hh, Complex.ofReal_one]

theorem quadraticSieveBump_eq_zero {x : ℝ} (hx : x ≤ 1 / 2 ∨ 5 / 2 ≤ x) :
    quadraticSieveBump x = 0 := by
  apply quadraticSieveBump.zero_of_le_dist
  change 1 ≤ |x - 3 / 2|
  rcases hx with hx | hx
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

theorem quadraticSieveWeight_eq_zero {x : ℝ} (hx : x ≤ 1 / 2 ∨ 5 / 2 ≤ x) :
    quadraticSieveWeight x = 0 := by
  rw [quadraticSieveWeight_apply, quadraticSieveBump_eq_zero hx, Complex.ofReal_zero]

theorem quadraticSieveWeight_zero : quadraticSieveWeight 0 = 0 :=
  quadraticSieveWeight_eq_zero (Or.inl (by norm_num))

theorem quadraticSieveWeight_norm_le_one (x : ℝ) : ‖quadraticSieveWeight x‖ ≤ 1 := by
  rw [quadraticSieveWeight_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (quadraticSieveBump_nonneg x)]
  exact quadraticSieveBump_le_one x

end Ostmann

end OAI

end
