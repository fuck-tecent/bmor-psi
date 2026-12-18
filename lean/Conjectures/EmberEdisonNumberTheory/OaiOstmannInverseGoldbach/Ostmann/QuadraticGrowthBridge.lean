import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticTwoScaleCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelEnvelope
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSignedFrequencyBijection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRowNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSchwartzTail
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularMultiplierNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallMomentError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDivisorDyadicPartition

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMatrixCostEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_first_matrix_cost {M N B u v Y : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hB : 0 < B)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hY : 0 ≤ Y) :
    (M / N * Real.sqrt (u * v) *
      min 1 (N / (Real.sqrt M * Real.sqrt B * (u * v)))) *
      (Real.sqrt (Y + N / u) * Real.sqrt (Y + N / v)) ≤
        4 * (M + Real.sqrt M / Real.sqrt B * Y) := by
  let S := M / N * Real.sqrt (u * v) *
    min 1 (N / (Real.sqrt M * Real.sqrt B * (u * v)))
  let Z := Y + Real.sqrt (Y * N) + N / Real.sqrt (u * v)
  have hP : 1 ≤ u * v := one_le_mul_of_one_le_of_one_le hu hv
  have hP₀ : 0 < u * v := zero_lt_one.trans_le hP
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcost : Real.sqrt (Y + N / u) * Real.sqrt (Y + N / v) ≤ 2 * Z := by
    apply (quadratic_two_scale_sqrt_cost hY hN.le hu hv).trans
    dsimp [Z]
    nlinarith [Real.sqrt_nonneg (Y * N), div_nonneg hN.le (Real.sqrt_nonneg (u * v))]
  have he := quadratic_comparison_envelope hM hN hB hP hY
  change S * Z ≤ 2 * (M + Real.sqrt M / Real.sqrt B * Y) at he
  change S * (Real.sqrt (Y + N / u) * Real.sqrt (Y + N / v)) ≤ _
  calc
    _ ≤ S * (2 * Z) := mul_le_mul_of_nonneg_left hcost hS
    _ = 2 * (S * Z) := by ring
    _ ≤ 2 * (2 * (M + Real.sqrt M / Real.sqrt B * Y)) :=
      mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

theorem quadratic_second_matrix_cost {M N B u v Y D : ℝ}
    (hM : 0 < M) (hN : 0 ≤ N) (hB : 0 < B)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hcut : Real.sqrt M / (Real.sqrt B * (u * v)) ≤ D) :
    (Real.sqrt M / (Real.sqrt B * Real.sqrt (u * v))) *
      (Real.sqrt (Y + N / u) * Real.sqrt (Y + N / v)) ≤
        4 * (Real.sqrt M / Real.sqrt B * Y + D * N) := by
  let S := Real.sqrt M / (Real.sqrt B * Real.sqrt (u * v))
  let Z := Y + Real.sqrt (Y * N) + N / Real.sqrt (u * v)
  have hP : 1 ≤ u * v := one_le_mul_of_one_le_of_one_le hu hv
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcost : Real.sqrt (Y + N / u) * Real.sqrt (Y + N / v) ≤ 2 * Z := by
    apply (quadratic_two_scale_sqrt_cost hY hN hu hv).trans
    dsimp [Z]
    nlinarith [Real.sqrt_nonneg (Y * N), div_nonneg hN (Real.sqrt_nonneg (u * v))]
  have he := quadratic_small_kernel_envelope hM hN hB hP hY hD hcut
  change S * Z ≤ 2 * (Real.sqrt M / Real.sqrt B * Y + D * N) at he
  change S * (Real.sqrt (Y + N / u) * Real.sqrt (Y + N / v)) ≤ _
  calc
    _ ≤ S * (2 * Z) := mul_le_mul_of_nonneg_left hcost hS
    _ = 2 * (S * Z) := by ring
    _ ≤ 2 * (2 * (Real.sqrt M / Real.sqrt B * Y + D * N)) :=
      mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSignedInfiniteSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

abbrev QuadraticOddKernel := {b : ℕ+ // Odd (b : ℕ) ∧ Squarefree (b : ℕ)}
abbrev QuadraticFrequencyIndex := ({1, -1, 2, -2} : Finset ℤ) × (QuadraticOddKernel × ℕ+)

def quadraticFrequencyValue (z : QuadraticFrequencyIndex) : ℤ :=
  (z.1 : ℤ) * (z.2.2 : ℕ) ^ 2 * (z.2.1.val : ℕ)

theorem quadraticFrequencyValue_injective : Function.Injective quadraticFrequencyValue := by
  intro z w h
  obtain ⟨ha, hc, hb⟩ := quadratic_signed_coordinates_injective z.1.property w.1.property
    z.2.2.property w.2.2.property z.2.1.property.1 w.2.1.property.1
    z.2.1.property.2 w.2.1.property.2 h
  apply Prod.ext (Subtype.ext ha)
  apply Prod.ext
  · exact Subtype.ext (Subtype.ext hb)
  · exact Subtype.ext hc

theorem quadraticFrequencyValue_range :
    Set.range quadraticFrequencyValue = {h : ℤ | h ≠ 0} := by
  ext h
  constructor
  · rintro ⟨z, rfl⟩
    have ha : (z.1 : ℤ) ≠ 0 := by
      have hm := z.1.property
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm <;> rw [hm] <;> norm_num
    have hc : ((z.2.2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast z.2.2.property.ne'
    have hb : ((z.2.1.val : ℕ) : ℤ) ≠ 0 := by exact_mod_cast z.2.1.val.property.ne'
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hc)) hb
  · intro hh
    obtain ⟨a, ha, c, hc, b, hb, he⟩ := quadratic_signed_frequency_coordinates hh (le_refl h.natAbs)
    have hc₀ : 0 < c := (Finset.mem_Icc.mp hc).1
    obtain ⟨hr, hbo, hbs⟩ := Finset.mem_filter.mp hb
    have hb₀ : 0 < b := (Finset.mem_Icc.mp hr).1
    refine ⟨(⟨a, ha⟩, (⟨⟨b, hb₀⟩, hbo, hbs⟩, ⟨c, hc₀⟩)), ?_⟩
    exact he.symm

theorem quadratic_signed_tsum (F : ℤ → ℂ) (hzero : F 0 = 0) :
    (∑' h : ℤ, F h) = ∑' z : QuadraticFrequencyIndex, F (quadraticFrequencyValue z) := by
  symm
  apply quadraticFrequencyValue_injective.tsum_eq
  intro h hh
  rw [quadraticFrequencyValue_range]
  intro hz
  exact hh (hz ▸ hzero)

theorem quadratic_signed_summable (F : ℤ → ℂ) (hF : Summable F) :
    Summable (fun z : QuadraticFrequencyIndex => F (quadraticFrequencyValue z)) :=
  hF.comp_injective quadraticFrequencyValue_injective

theorem quadratic_signed_tsum_iterated (F : ℤ → ℂ) (hzero : F 0 = 0) (hF : Summable F) :
    (∑' h : ℤ, F h) =
      ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∑' b : QuadraticOddKernel, ∑' c : ℕ+,
        F (a * (c : ℕ) ^ 2 * (b.val : ℕ)) := by
  rw [quadratic_signed_tsum F hzero]
  have hs := quadratic_signed_summable F hF
  rw [hs.tsum_prod]
  have he (a : ({1, -1, 2, -2} : Finset ℤ)) :
      (∑' bc : QuadraticOddKernel × ℕ+, F (quadraticFrequencyValue (a, bc))) =
        ∑' b : QuadraticOddKernel, ∑' c : ℕ+,
          F ((a : ℤ) * (c : ℕ) ^ 2 * (b.val : ℕ)) :=
    (hs.prod_factor a).tsum_prod
  simp_rw [he]
  exact Finset.tsum_subtype ({1, -1, 2, -2} : Finset ℤ)
    (fun a : ℤ => ∑' b : QuadraticOddKernel, ∑' c : ℕ+,
      F (a * (c : ℕ) ^ 2 * (b.val : ℕ)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstSignedTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

theorem quadratic_jacobi_frequency_summable (ψ : 𝓢(ℝ, ℂ)) {Y : ℝ} (hY : 0 < Y)
    (e q : ℕ) :
    Summable (fun h : ℤ => (jacobiSym ((e : ℤ) * h) q : ℂ) * ψ ((h : ℝ) * Y)) := by
  have hs := quadratic_scaled_summable ψ (inv_pos.mpr hY)
  simp only [div_inv_eq_mul] at hs
  apply Summable.of_norm_bounded hs
  intro h
  have hJ : ‖(jacobiSym ((e : ℤ) * h) q : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy ((e : ℤ) * h) q with he | he | he <;> rw [he] <;> norm_num
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans_eq (one_mul _)

theorem quadratic_first_signed_transform {q e : ℕ} (hq : 1 < q) (he : 0 < e)
    {M : ℝ} (hM : 0 < M) (ψ : 𝓢(ℝ, ℂ)) :
    (∑' h : ℤ, (jacobiSym ((e : ℤ) * h) q : ℂ) *
      𝓕 ψ ((h : ℝ) * M / ((e : ℝ) * q))) =
    ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∑' b : QuadraticOddKernel, ∑' c : ℕ+,
      (jacobiSym ((e : ℤ) * (a * (c : ℕ) ^ 2 * (b.val : ℕ))) q : ℂ) *
        𝓕 ψ (((a * (c : ℕ) ^ 2 * (b.val : ℕ) : ℤ) : ℝ) * M / ((e : ℝ) * q)) := by
  apply quadratic_signed_tsum_iterated
  · simp only [mul_zero, Int.cast_zero, zero_mul, zero_div, jacobiSym.zero_left hq]
  · have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have heR : (0 : ℝ) < e := by exact_mod_cast he
    simpa only [mul_div_assoc] using quadratic_jacobi_frequency_summable (𝓕 ψ)
      (div_pos hM (mul_pos heR hqR)) e q

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSignedKernelTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadratic_kernel_le_frequency (z : QuadraticFrequencyIndex) :
    (z.2.1.val : ℕ) ≤ (quadraticFrequencyValue z).natAbs := by
  have ha : (z.1 : ℤ) ≠ 0 := by
    have h := z.1.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> rw [h] <;> norm_num
  unfold quadraticFrequencyValue
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  calc
    _ ≤ (z.2.2 : ℕ) ^ 2 * (z.2.1.val : ℕ) :=
      Nat.le_mul_of_pos_left _ (pow_pos z.2.2.property 2)
    _ ≤ (z.1 : ℤ).natAbs * ((z.2.2 : ℕ) ^ 2 * (z.2.1.val : ℕ)) :=
      Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ha)
    _ = _ := by ring

theorem quadratic_signed_kernel_tail_bound (F : ℤ → ℂ)
    (hF : Summable (fun h => ‖F h‖)) (K : ℕ) :
    ‖∑' z : QuadraticFrequencyIndex,
      if K < (z.2.1.val : ℕ) then F (quadraticFrequencyValue z) else 0‖ ≤
      ∑' h : ℤ, if K < h.natAbs then ‖F h‖ else 0 := by
  let G : ℤ → ℝ := fun h => if K < h.natAbs then ‖F h‖ else 0
  have hG : Summable G := by
    apply Summable.of_nonneg_of_le (fun _ => by dsimp [G]; split_ifs <;> positivity) _ hF
    intro h
    dsimp [G]
    split_ifs <;> simp
  have hGi := hG.comp_injective quadraticFrequencyValue_injective
  have hp (z : QuadraticFrequencyIndex) :
      ‖if K < (z.2.1.val : ℕ) then F (quadraticFrequencyValue z) else 0‖ ≤
        G (quadraticFrequencyValue z) := by
    by_cases hz : K < (z.2.1.val : ℕ)
    · have hi := hz.trans_le (quadratic_kernel_le_frequency z)
      simp only [hz, G, hi, ite_true]
      exact le_rfl
    · simp only [hz, ite_false, norm_zero]
      dsimp [G]
      split_ifs <;> positivity
  have hpi : Summable (fun z : QuadraticFrequencyIndex =>
      ‖if K < (z.2.1.val : ℕ) then F (quadraticFrequencyValue z) else 0‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hGi
  apply (norm_tsum_le_tsum_norm hpi).trans
  apply (hpi.tsum_le_tsum hp hGi).trans_eq
  apply quadraticFrequencyValue_injective.tsum_eq
  intro h hh
  rw [quadraticFrequencyValue_range]
  intro hz
  apply hh
  simp only [G, hz, Int.natAbs_zero, not_lt_zero, ite_false]

theorem quadratic_schwartz_kernel_tail (ψ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ), 0 < Y → ∀ e q K : ℕ,
      ‖∑' z : QuadraticFrequencyIndex,
        if K < (z.2.1.val : ℕ) then
          (jacobiSym ((e : ℤ) * quadraticFrequencyValue z) q : ℂ) *
            ψ ((quadraticFrequencyValue z : ℤ) * Y) else 0‖ ≤
        C / (Y ^ (A + 2) * ((K : ℝ) + 1) ^ A) := by
  obtain ⟨C, hC, hc⟩ := quadratic_schwartz_frequency_tail ψ A
  refine ⟨C, hC, ?_⟩
  intro Y hY e q K
  let F : ℤ → ℂ := fun h => (jacobiSym ((e : ℤ) * h) q : ℂ) * ψ ((h : ℝ) * Y)
  have hbase : Summable (fun h : ℤ => ‖ψ ((h : ℝ) * Y)‖) := by
    simpa only [div_inv_eq_mul] using quadratic_scaled_summable ψ (inv_pos.mpr hY)
  have hbound (h : ℤ) : ‖F h‖ ≤ ‖ψ ((h : ℝ) * Y)‖ := by
    have hJ : ‖(jacobiSym ((e : ℤ) * h) q : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy ((e : ℤ) * h) q with hh | hh | hh <;> rw [hh] <;> norm_num
    change ‖(jacobiSym ((e : ℤ) * h) q : ℂ) * ψ ((h : ℝ) * Y)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans_eq (one_mul _)
  have hFn : Summable (fun h => ‖F h‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hbase
  have htail : Summable (fun h : ℤ => if K < h.natAbs then ‖ψ ((h : ℝ) * Y)‖ else 0) := by
    apply Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) _ hbase
    intro h
    split_ifs <;> simp
  have hFtail : Summable (fun h : ℤ => if K < h.natAbs then ‖F h‖ else 0) := by
    apply Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) _ hFn
    intro h
    split_ifs <;> simp
  apply (quadratic_signed_kernel_tail_bound F hFn K).trans
  apply le_trans _ (hc Y hY K)
  apply hFtail.tsum_le_tsum _ htail
  intro h
  split_ifs
  · exact hbound h
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterPopulationContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem eventual_center_divisor_budget (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ L J : ℝ, L ≤ 2 * T ^ 2 →
      Real.exp (3 * T / 5) ≤ J → 4 * L ≤ (c / 4) * J * T := by
  have hp := ((isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 3 / 5 by norm_num)).const_mul_left
    (32 / c)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with T hpoly hT L J hL hJ
  have heq : Real.exp ((3 / 5 : ℝ) * T) = Real.exp (3 * T / 5) := by congr 1; ring
  rw [heq] at hpoly
  have habs : |(32 / c) * T| ≤ Real.exp (3 * T / 5) := by
    simpa only [Real.norm_eq_abs, pow_one, abs_of_pos (Real.exp_pos _), one_mul,
      mul_div_assoc] using hpoly
  have hpoly' : 32 * T / c ≤ Real.exp (3 * T / 5) := by
    calc
      _ = (32 / c) * T := by ring
      _ ≤ |(32 / c) * T| := le_abs_self _
      _ ≤ _ := habs
  have hh : 32 * T ≤ c * J := by
    have hq := (div_le_iff₀ hc).mp (hpoly'.trans hJ)
    simpa only [mul_comm] using hq
  have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ T by linarith)
  nlinarith

theorem common_center_biased_populations_impossible (P₀ : PublishedProgressionInput)
    (H : PublishedRealZeroInput P₀) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop) (C : ℝ) (hM : MertensLowerBound C)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
      ∀ᶠ T : ℝ in atTop, ∀ (L J : ℝ) (P : Finset ℕ) (k Z M m : ℕ)
        (h : ℤ) (ε δ : ℕ → ℝ) (t : ℕ → ℤ) (S U : Finset ℤ),
        T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 → L₀ ≤ L →
        2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
        0 < J → Real.exp T ≤ Cpop * T * J →
        J * Real.exp (-T / (k - 1 : ℕ)) ≤ P.card →
        Real.exp (3 * T / 5) ≤ P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
        1 ≤ Z → 1 ≤ M → M ≤ Z ^ k → ((Z : ℝ) ^ k) ≤ Real.exp (2 * L) →
        ∀ hP : ∀ p ∈ P, p.Prime,
        (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
        (∀ p ∈ P, ε p = 1 ∨ ε p = -1) → (∀ p ∈ P, δ p = 1 ∨ δ p = -1) →
        (∀ p ∈ P, T ≤ Real.log (p : ℝ)) → (∀ p ∈ P, m < p) →
        (∀ (p : ℕ) (hp : p ∈ P), let _ : Fact p.Prime := ⟨hP p hp⟩
          (t p : ZMod p) = (h : ZMod p) / (m : ZMod p)) →
        0 < m → (m : ℝ) ≤ Real.exp (η * L) → h.natAbs.Coprime m →
        (∀ x ∈ S, |(m : ℤ) * x - h| ≤ M) → (∀ x ∈ U, |(m : ℤ) * x - h| ≤ M) →
        (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ x ∈ S, orientedQuadraticValue ε t x p) →
        (∀ p ∈ P, (U.card : ℝ) * c ≤ ∑ x ∈ U, orientedQuadraticValue δ t x p) →
        (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ U, ∀ y ∈ U, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ S, ∀ y ∈ U, (x - y).natAbs.Prime ∧
          kernelSplitCutoff η L < (x - y).natAbs) →
        a * Real.exp (L / 2) / L ^ 6 ≤ S.card →
        a * Real.exp (L / 2) / L ^ 6 ≤ U.card → False := by
  obtain ⟨η, L₀, hη, hηU, hL₀, hno⟩ := biased_affine_populations_impossible P₀ H hSiegel
    sieve Cpop hCpop C hM (a * c / 2) (c / 2) (by positivity) (by positivity)
  refine ⟨η, L₀, hη, hηU, hL₀, ?_⟩
  filter_upwards [hno, eventual_center_divisor_budget c hc] with T hnoT hbudget
  intro L J P k Z M m h ε δ t S U hTL hLU hL hk hkU hJ hpop hcenter hsize hZU hZ hM1 hMZ hZL
    hP hodd hPZ hε hδ hlogp hmp ht hm hmU hred hboundS hboundU hmeanS hmeanU
    hspanS hspanU hcross hsizeS hsizeU
  have hcard : 0 < P.card := by exact_mod_cast (Real.exp_pos _).trans_le hsize
  obtain ⟨S', hSS, hScard, hSbias⟩ := commonCenter_biased_population P hP S ε t m h c hc.le
    hm hcard hε hmp ht hmeanS
  obtain ⟨U', hUU, hUcard, hUbias⟩ := commonCenter_biased_population P hP U δ t m h c hc.le
    hm hcard hδ hmp ht hmeanU
  have hSsize : (a * c / 2) * Real.exp (L / 2) / L ^ 6 ≤ S'.card := by
    have hh := mul_le_mul_of_nonneg_right hsizeS (show 0 ≤ c / 2 by positivity)
    calc
      _ = (a * Real.exp (L / 2) / L ^ 6) * (c / 2) := by ring
      _ ≤ (S.card : ℝ) * (c / 2) := hh
      _ = (S.card : ℝ) * c / 2 := by ring
      _ ≤ _ := hScard
  have hUsize : (a * c / 2) * Real.exp (L / 2) / L ^ 6 ≤ U'.card := by
    have hh := mul_le_mul_of_nonneg_right hsizeU (show 0 ≤ c / 2 by positivity)
    calc
      _ = (a * Real.exp (L / 2) / L ^ 6) * (c / 2) := by ring
      _ ≤ (U.card : ℝ) * (c / 2) := hh
      _ = (U.card : ℝ) * c / 2 := by ring
      _ ≤ _ := hUcard
  apply hnoT L J P k Z M m h (commonCenterOrientation ε m) (commonCenterOrientation δ m)
    S' U' hTL hL hk hkU hJ hpop hcenter hsize hZU hZ hM1 hMZ hZL hP hodd hPZ
    (fun p hp => commonCenterOrientation_norm ε m p (hε p hp))
    (fun p hp => commonCenterOrientation_norm δ m p (hδ p hp)) hlogp
    (by convert hbudget L P.card hLU hsize using 1; ring)
    hm hmU hred (fun x hx => hboundS x (hSS hx)) (fun x hx => hboundU x (hUU hx))
    hSbias hUbias (fun x hx y hy => hspanS x (hSS hx) y (hSS hy))
    (fun x hx y hy => hspanU x (hUU hx) y (hUU hy))
    (fun x hx y hy => hcross x (hSS hx) y (hUU hy)) hSsize hUsize

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOddKernelCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadraticOddKernel_val_injective :
    Function.Injective (fun b : QuadraticOddKernel => (b.val : ℕ)) := by
  intro b c h
  exact Subtype.ext (Subtype.ext h)

theorem quadratic_odd_kernel_cutoff (K : ℕ) (F : ℕ → ℂ) :
    (∑' b : QuadraticOddKernel, if (b.val : ℕ) ≤ K then F b.val else 0) =
      ∑ b ∈ oddSquarefreeRange K, F b := by
  let G : ℕ → ℂ := fun n => if n ∈ oddSquarefreeRange K then F n else 0
  have he : (∑' b : QuadraticOddKernel, G b.val) = ∑' n : ℕ, G n := by
    apply quadraticOddKernel_val_injective.tsum_eq
    intro n hn
    have hnS : n ∈ oddSquarefreeRange K := by
      by_contra hs
      exact hn (by simp only [G, hs, ite_false])
    obtain ⟨hr, ho, hsf⟩ := Finset.mem_filter.mp hnS
    exact ⟨⟨⟨n, (Finset.mem_Icc.mp hr).1⟩, ho, hsf⟩, rfl⟩
  calc
    _ = ∑' b : QuadraticOddKernel, G b.val := by
      apply tsum_congr
      intro b
      have hm : (b.val : ℕ) ∈ oddSquarefreeRange K ↔ (b.val : ℕ) ≤ K := by
        simp only [oddSquarefreeRange, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun h => h.1.2, fun h => ⟨⟨b.val.property, h⟩, b.property⟩⟩
      simp only [G, hm]
    _ = ∑' n : ℕ, G n := he
    _ = _ := by
      rw [tsum_eq_sum (s := oddSquarefreeRange K) (by
        intro n hn
        simp only [G, hn, ite_false])]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [G, hn, ite_true]

theorem quadratic_odd_kernel_split (K : ℕ) (F : ℕ → ℂ)
    (hF : Summable (fun b : QuadraticOddKernel => F b.val)) :
    (∑' b : QuadraticOddKernel, F b.val) =
      (∑ b ∈ oddSquarefreeRange K, F b) +
        ∑' b : QuadraticOddKernel, if K < (b.val : ℕ) then F b.val else 0 := by
  have hlow : Summable (fun b : QuadraticOddKernel =>
      if (b.val : ℕ) ≤ K then F b.val else 0) := by
    apply Summable.of_norm_bounded hF.norm
    intro b
    split_ifs <;> simp
  have hhigh : Summable (fun b : QuadraticOddKernel =>
      if K < (b.val : ℕ) then F b.val else 0) := by
    apply Summable.of_norm_bounded hF.norm
    intro b
    split_ifs <;> simp
  rw [← quadratic_odd_kernel_cutoff K F, ← hlow.tsum_add hhigh]
  apply tsum_congr
  intro b
  by_cases hb : (b.val : ℕ) ≤ K
  · simp only [hb, not_lt.mpr hb, ite_true, ite_false, add_zero]
  · simp only [hb, lt_of_not_ge hb, ite_true, ite_false, zero_add]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSignedFiniteCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_signed_low_sum (F : ℤ → ℂ) (hF : Summable (fun h => ‖F h‖)) (K : ℕ) :
    (∑' z : QuadraticFrequencyIndex,
      if (z.2.1.val : ℕ) ≤ K then F (quadraticFrequencyValue z) else 0) =
    ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∑ b ∈ oddSquarefreeRange K,
      ∑' c : ℕ+, F (a * (c : ℕ) ^ 2 * b) := by
  have hindex := hF.comp_injective quadraticFrequencyValue_injective
  have hlow : Summable (fun z : QuadraticFrequencyIndex =>
      if (z.2.1.val : ℕ) ≤ K then F (quadraticFrequencyValue z) else 0) := by
    apply Summable.of_norm_bounded hindex
    intro z
    split_ifs <;> simp
  rw [hlow.tsum_prod]
  have ha (a : ({1, -1, 2, -2} : Finset ℤ)) :
      (∑' bc : QuadraticOddKernel × ℕ+,
        if (bc.1.val : ℕ) ≤ K then F (quadraticFrequencyValue (a, bc)) else 0) =
        ∑ b ∈ oddSquarefreeRange K, ∑' c : ℕ+, F ((a : ℤ) * (c : ℕ) ^ 2 * b) := by
    rw [(hlow.prod_factor a).tsum_prod]
    have hb (b : QuadraticOddKernel) :
        (∑' c : ℕ+, if (b.val : ℕ) ≤ K then F (quadraticFrequencyValue (a, (b, c))) else 0) =
        if (b.val : ℕ) ≤ K then (∑' c : ℕ+, F ((a : ℤ) * (c : ℕ) ^ 2 * (b.val : ℕ))) else 0 := by
      by_cases h : (b.val : ℕ) ≤ K
      · simp only [h, ite_true, quadraticFrequencyValue]
      · simp only [h, ite_false, tsum_zero]
    simp_rw [hb]
    exact quadratic_odd_kernel_cutoff K (fun b => ∑' c : ℕ+, F ((a : ℤ) * (c : ℕ) ^ 2 * b))
  simp_rw [ha]
  exact Finset.tsum_subtype ({1, -1, 2, -2} : Finset ℤ)
    (fun a : ℤ => ∑ b ∈ oddSquarefreeRange K, ∑' c : ℕ+, F (a * (c : ℕ) ^ 2 * b))

theorem quadratic_signed_finite_cutoff (F : ℤ → ℂ) (hzero : F 0 = 0)
    (hF : Summable (fun h => ‖F h‖)) (K : ℕ) :
    (∑' h : ℤ, F h) =
      (∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∑ b ∈ oddSquarefreeRange K,
        ∑' c : ℕ+, F (a * (c : ℕ) ^ 2 * b)) +
      ∑' z : QuadraticFrequencyIndex,
        if K < (z.2.1.val : ℕ) then F (quadraticFrequencyValue z) else 0 := by
  have hindex := hF.comp_injective quadraticFrequencyValue_injective
  have hlow : Summable (fun z : QuadraticFrequencyIndex =>
      if (z.2.1.val : ℕ) ≤ K then F (quadraticFrequencyValue z) else 0) := by
    apply Summable.of_norm_bounded hindex
    intro z
    split_ifs <;> simp
  have hhigh : Summable (fun z : QuadraticFrequencyIndex =>
      if K < (z.2.1.val : ℕ) then F (quadraticFrequencyValue z) else 0) := by
    apply Summable.of_norm_bounded hindex
    intro z
    split_ifs <;> simp
  rw [quadratic_signed_tsum F hzero, ← quadratic_signed_low_sum F hF K,
    ← hlow.tsum_add hhigh]
  apply tsum_congr
  intro z
  by_cases h : (z.2.1.val : ℕ) ≤ K
  · simp only [h, not_lt.mpr h, ite_true, ite_false, add_zero]
  · simp only [h, lt_of_not_ge h, ite_false, ite_true, zero_add]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstCoprimeTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

theorem quadratic_first_square_term {q e : ℕ} (hq : 0 < q)
    {M : ℝ} (hM : 0 < M) (ψ : 𝓢(ℝ, ℂ)) (a : ℤ) (b : ℕ) :
    (∑' c : ℕ+, (jacobiSym ((e : ℤ) * (a * (c : ℕ) ^ 2 * b)) q : ℂ) *
      𝓕 ψ (((a * (c : ℕ) ^ 2 * b : ℤ) : ℝ) * M / ((e : ℝ) * q))) =
    ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
      ∑' c : ℕ+, (1 : DirichletCharacter ℂ q) (c : ZMod q) *
        𝓕 ψ ((a : ℝ) * b * (c : ℝ) ^ 2 / ((e : ℝ) * q / M)) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  have harg : (((a * (c : ℕ) ^ 2 * b : ℤ) : ℝ) * M / ((e : ℝ) * q)) =
      (a : ℝ) * b * (c : ℝ) ^ 2 / ((e : ℝ) * q / M) := by
    push_cast
    field_simp
  rw [harg]
  have hj := quadratic_frequency_character ((e : ℤ) * a) (c : ℕ) b
    hq.ne'
  have heq : (e : ℤ) * (a * (c : ℕ) ^ 2 * b) =
      ((e : ℤ) * a) * (c : ℕ) ^ 2 * b := by ring
  rw [heq, hj, quadratic_principal_nat, jacobiSym.mul_left, Int.cast_mul]
  by_cases hc : (c : ℕ).Coprime q
  · rw [ite_eq_left hc, ite_eq_left hc]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]
    ring

theorem quadratic_first_signed_coprime {q e : ℕ} (hq : 1 < q) (he : 0 < e)
    {M : ℝ} (hM : 0 < M) (ψ : 𝓢(ℝ, ℂ)) :
    (∑' h : ℤ, (jacobiSym ((e : ℤ) * h) q : ℂ) *
      𝓕 ψ ((h : ℝ) * M / ((e : ℝ) * q))) =
    ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∑' b : QuadraticOddKernel,
      ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym (b.val : ℕ) q : ℂ)) *
        ∑' c : ℕ+, (1 : DirichletCharacter ℂ q) (c : ZMod q) *
          𝓕 ψ ((a : ℝ) * (b.val : ℕ) * (c : ℝ) ^ 2 / ((e : ℝ) * q / M)) := by
  rw [quadratic_first_signed_transform hq he hM ψ]
  apply Finset.sum_congr rfl
  intro a _
  apply tsum_congr
  intro b
  exact quadratic_first_square_term (by omega) hM ψ a b.val

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstFrequencyCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticFirstFiniteFrequency (ψ : 𝓢(ℝ, ℂ))
    (M : ℝ) (e q K : ℕ) : ℂ :=
  ∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∑ b ∈ oddSquarefreeRange K,
    ((jacobiSym ((e : ℤ) * a) q : ℂ) * (jacobiSym b q : ℂ)) *
      ∑' c : ℕ+, (1 : DirichletCharacter ℂ q) (c : ZMod q) *
        𝓕 ψ ((a : ℝ) * b * (c : ℝ) ^ 2 / ((e : ℝ) * q / M))

theorem quadratic_first_frequency_cutoff (ψ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 0 < M → ∀ e q K : ℕ, 0 < e → 1 < q →
      ‖(∑' h : ℤ, (jacobiSym ((e : ℤ) * h) q : ℂ) *
        𝓕 ψ ((h : ℝ) * M / ((e : ℝ) * q))) -
          quadraticFirstFiniteFrequency ψ M e q K‖ ≤
        C / ((M / ((e : ℝ) * q)) ^ (A + 2) * ((K : ℝ) + 1) ^ A) := by
  obtain ⟨C, hC, hc⟩ := quadratic_schwartz_kernel_tail (𝓕 ψ) A
  refine ⟨C, hC, ?_⟩
  intro M hM e q K he hq
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let Y := M / ((e : ℝ) * q)
  have hY : 0 < Y := div_pos hM (mul_pos heR hqR)
  let F : ℤ → ℂ := fun h => (jacobiSym ((e : ℤ) * h) q : ℂ) * 𝓕 ψ ((h : ℝ) * Y)
  have hF : Summable (fun h => ‖F h‖) :=
    (quadratic_jacobi_frequency_summable (𝓕 ψ) hY e q).norm
  have hzero : F 0 = 0 := by
    simp only [F, mul_zero, jacobiSym.zero_left hq, Int.cast_zero, zero_mul]
  have hfinite : (∑ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∑ b ∈ oddSquarefreeRange K,
      ∑' c : ℕ+, F (a * (c : ℕ) ^ 2 * b)) = quadraticFirstFiniteFrequency ψ M e q K := by
    unfold quadraticFirstFiniteFrequency
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [F, Y]
    simp only [← mul_div_assoc]
    exact quadratic_first_square_term (by omega) hM ψ a b
  have hs := quadratic_signed_finite_cutoff F hzero hF K
  rw [hfinite] at hs
  simp only [mul_div_assoc]
  change ‖(∑' h : ℤ, F h) - quadraticFirstFiniteFrequency ψ M e q K‖ ≤ _
  rw [hs, add_sub_cancel_left]
  exact hc Y hY e q K

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPrimeIncidence.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_prime_incidence {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {n B : ℕ} (hn : 0 < n) (hnB : n ≤ B) :
    (P.filter (fun p => p ∣ n)).card ≤ Nat.log 2 B := by
  let Q := P.filter (fun p => p ∣ n)
  have hsub : Q ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2, Nat.ne_of_gt hn⟩
  have hd : (∏ p ∈ Q, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset Q n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ Q.card ≤ n := by
    calc
      _ = ∏ _p ∈ Q, 2 := by simp
      _ ≤ ∏ p ∈ Q, p := Finset.prod_le_prod (fun p hp => (hP p (Finset.mem_filter.mp hp).1).two_le)
      _ ≤ n := Nat.le_of_dvd hn hd
  exact Nat.le_log_of_pow_le (by norm_num) (hpow.trans hnB)

theorem quadratic_prime_restricted_energy {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (N : ℕ) (v : ℕ → ℂ) :
    (∑ p ∈ P, quadraticSieveEnergy N (fun n => if p ∣ n then v n else 0)) ≤
      (Nat.log 2 N : ℝ) * quadraticSieveEnergy N v := by
  unfold quadraticSieveEnergy
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hcount := quadratic_prime_incidence hP hi.1 hi.2
  simp only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (sq_nonneg _)

theorem quadratic_prime_bad_rows {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {B : ℕ} (hS : ∀ m ∈ S, 0 < m ∧ m ≤ B) (N : ℕ) (v : ℕ → ℂ) :
    (∑ p ∈ P, ∑ m ∈ S.filter (fun m => p ∣ m), ‖quadraticTransposeSum N v m‖ ^ 2) ≤
      (Nat.log 2 B : ℝ) * quadraticRowEnergy S N v := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold quadraticRowEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hcount := quadratic_prime_incidence hP (hS m hm).1 (hS m hm).2
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPrimeTwist.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticPrimeTwist (p : ℕ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  v n * (jacobiSym (p : ℤ) n : ℂ)

theorem quadraticPrimeTwist_energy (p N : ℕ) (v : ℕ → ℂ) :
    quadraticSieveEnergy N (quadraticPrimeTwist p v) ≤ quadraticSieveEnergy N v := by
  apply Finset.sum_le_sum
  intro n _
  rcases jacobiSym.trichotomy (p : ℤ) n with h | h | h <;> simp [quadraticPrimeTwist, h]

theorem quadratic_prime_twist_identity {p : ℕ} (hp : p.Prime) (N : ℕ)
    (v : ℕ → ℂ) (m : ℤ) :
    quadraticTransposeSum N v m =
      quadraticTransposeSum N (quadraticPrimeTwist p v) ((p : ℤ) * m) +
        quadraticTransposeSum N (fun n => if p ∣ n then v n else 0) m := by
  unfold quadraticTransposeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ := (Finset.mem_filter.mp hn).2.2.ne_zero
  unfold quadraticPrimeTwist
  rw [jacobiSym.mul_left, Int.cast_mul]
  by_cases hd : p ∣ n
  · have hc : ¬ p.Coprime n := by simpa only [hp.coprime_iff_not_dvd, not_not] using hd
    have hj : jacobiSym (p : ℤ) n = 0 := (jacobiSym.eq_zero_iff).mpr ⟨hn₀, by exact hc⟩
    simp [hd, hj]
  · have hc : p.Coprime n := hp.coprime_iff_not_dvd.mpr hd
    have hj : (jacobiSym (p : ℤ) n : ℂ) ^ 2 = 1 := by exact_mod_cast jacobiSym.sq_one (by exact hc)
    simp only [ite_eq_right hd, zero_mul, add_zero]
    calc
      _ = v n * (jacobiSym m n : ℂ) * (1 : ℂ) := by ring
      _ = v n * (jacobiSym m n : ℂ) * (jacobiSym (p : ℤ) n : ℂ) ^ 2 := by rw [hj]
      _ = _ := by ring

theorem quadratic_prime_twist_point_bound {p : ℕ} (hp : p.Prime) (N : ℕ)
    (v : ℕ → ℂ) (m : ℕ) :
    ‖quadraticTransposeSum N v m‖ ^ 2 ≤
      2 * ‖quadraticTransposeSum N (quadraticPrimeTwist p v) (p * m : ℕ)‖ ^ 2 +
        2 * ‖quadraticTransposeSum N (fun n => if p ∣ n then v n else 0) m‖ ^ 2 := by
  rw [quadratic_prime_twist_identity hp N v m]
  have hh := norm_add_le
    (quadraticTransposeSum N (quadraticPrimeTwist p v) ((p : ℤ) * m))
    (quadraticTransposeSum N (fun n => if p ∣ n then v n else 0) m)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  push_cast
  nlinarith [sq_nonneg (‖quadraticTransposeSum N (quadraticPrimeTwist p v) ((p : ℤ) * m)‖ -
    ‖quadraticTransposeSum N (fun n => if p ∣ n then v n else 0) m‖)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPrimeDilation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_prime_dilation {P S T : Finset ℕ} {N R : ℕ} {U : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hP₀ : 0 < P.card)
    (hS : ∀ m ∈ S, 0 < m ∧ m ≤ R)
    (hmap : ∀ p ∈ P, ∀ m ∈ S, ¬p ∣ m → p * m ∈ T)
    (hcount : 2 * (2 * Nat.log 2 N + Nat.log 2 R) ≤ P.card)
    (hU : 0 ≤ U) (hT : QuadraticRowBound T N U) :
    QuadraticRowBound S N (4 * U) := by
  let A := quadraticRowNorm S N
  let L : ℝ := 2 * (Nat.log 2 N : ℝ) + Nat.log 2 R
  let Q : ℝ := P.card
  have hA : 0 ≤ A := quadraticRowNorm_nonneg S N
  have hAb : QuadraticRowBound S N A := quadraticRowNorm_bound S N
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hP₀
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLQ : 2 * L ≤ Q := by dsimp [L, Q]; exact_mod_cast hcount
  have hgood (p : ℕ) (hp : p ∈ P) (v : ℕ → ℂ) :
      (∑ m ∈ S.filter (fun m => ¬p ∣ m), ‖quadraticTransposeSum N v m‖ ^ 2) ≤
        2 * U * quadraticSieveEnergy N v +
          2 * A * quadraticSieveEnergy N (fun n => if p ∣ n then v n else 0) := by
    have hfirst : (∑ m ∈ S.filter (fun m => ¬p ∣ m),
        ‖quadraticTransposeSum N (quadraticPrimeTwist p v) (p * m : ℕ)‖ ^ 2) ≤
        quadraticRowEnergy T N (quadraticPrimeTwist p v) := by
      apply Finset.sum_le_sum_of_injOn (fun m => p * m)
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left (hP p hp).pos hab
      · intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        exact hmap p hp m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
      · intro m _
        rfl
      · intro m _ _
        exact sq_nonneg _
    have hsecond : (∑ m ∈ S.filter (fun m => ¬p ∣ m),
        ‖quadraticTransposeSum N (fun n => if p ∣ n then v n else 0) m‖ ^ 2) ≤
        quadraticRowEnergy S N (fun n => if p ∣ n then v n else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have ht := (hT (quadraticPrimeTwist p v)).trans
      (mul_le_mul_of_nonneg_left (quadraticPrimeTwist_energy p N v) hU)
    calc
      _ ≤ ∑ m ∈ S.filter (fun m => ¬p ∣ m),
          (2 * ‖quadraticTransposeSum N (quadraticPrimeTwist p v) (p * m : ℕ)‖ ^ 2 +
            2 * ‖quadraticTransposeSum N (fun n => if p ∣ n then v n else 0) m‖ ^ 2) :=
        Finset.sum_le_sum (fun m _ => quadratic_prime_twist_point_bound (hP p hp) N v m)
      _ = 2 * (∑ m ∈ S.filter (fun m => ¬p ∣ m),
          ‖quadraticTransposeSum N (quadraticPrimeTwist p v) (p * m : ℕ)‖ ^ 2) +
          2 * (∑ m ∈ S.filter (fun m => ¬p ∣ m),
            ‖quadraticTransposeSum N (fun n => if p ∣ n then v n else 0) m‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        have h₁ := hfirst.trans ht
        have h₂ := hsecond.trans (hAb (fun n => if p ∣ n then v n else 0))
        linarith
  have hall (v : ℕ → ℂ) : Q * quadraticRowEnergy S N v ≤
      (2 * Q * U + L * A) * quadraticSieveEnergy N v := by
    have hsplit : Q * quadraticRowEnergy S N v =
        (∑ p ∈ P, ∑ m ∈ S.filter (fun m => ¬p ∣ m), ‖quadraticTransposeSum N v m‖ ^ 2) +
        ∑ p ∈ P, ∑ m ∈ S.filter (fun m => p ∣ m), ‖quadraticTransposeSum N v m‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hs (p : ℕ) : (∑ m ∈ S.filter (fun m => ¬p ∣ m), ‖quadraticTransposeSum N v m‖ ^ 2) +
          (∑ m ∈ S.filter (fun m => p ∣ m), ‖quadraticTransposeSum N v m‖ ^ 2) =
          quadraticRowEnergy S N v := by
        simpa only [not_not, quadraticRowEnergy] using Finset.sum_filter_add_sum_filter_not S
          (fun m => ¬p ∣ m) (fun m => ‖quadraticTransposeSum N v m‖ ^ 2)
      simp_rw [hs]
      simp only [Q, Finset.sum_const, nsmul_eq_mul]
    have hg := Finset.sum_le_sum (fun p hp => hgood p hp v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hg
    rw [← Finset.mul_sum] at hg
    have he := mul_le_mul_of_nonneg_left (quadratic_prime_restricted_energy hP N v)
      (show 0 ≤ 2 * A by positivity)
    have hb := (quadratic_prime_bad_rows hP hS N v).trans
      (mul_le_mul_of_nonneg_left (hAb v) (Nat.cast_nonneg _))
    rw [hsplit]
    dsimp [Q, L]
    nlinarith only [hg, he, hb]
  let W := (2 * Q * U + L * A) / Q
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWb : QuadraticRowBound S N W := by
    intro v
    apply (mul_le_mul_iff_left₀ hQ).mp
    have hh := hall v
    convert hh using 1 <;> (try dsimp only [W]) <;> field_simp
  have hupper := (le_div_iff₀ hQ).mp (quadraticRowNorm_le hW hWb)
  have hhalf := mul_le_mul_of_nonneg_right hLQ hA
  have hprod : Q * A ≤ Q * (4 * U) := by nlinarith only [hupper, hhalf]
  have hfinal : A ≤ 4 * U := by nlinarith only [hprod, hQ]
  exact hAb.mono_constant hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFullRows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_full_rows_of_dyadic {p ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {M N : ℕ} (hM : 0 < M)
    (h : ∀ R : ℕ, 0 < R → QuadraticRowBound
      ((oddSquarefreeRange (2 * R)).filter (R ≤ ·)) N
      (C * ((R : ℝ) * N) ^ ε * ((R : ℝ) + (N : ℝ) ^ p))) :
    QuadraticRowBound (oddSquarefreeRange M) N
      ((Nat.log 2 M + 1 : ℕ) * C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + (N : ℝ) ^ p)) := by
  intro v
  have hE : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold quadraticRowEnergy
  rw [← quadratic_dyadic_divisors_sum M]
  calc
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 M + 1),
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + (N : ℝ) ^ p) * quadraticSieveEnergy N v := by
      apply Finset.sum_le_sum
      intro j hj
      have hR : 0 < 2 ^ j := by positivity
      have hRM : 2 ^ j ≤ M := (Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (by have := Finset.mem_range.mp hj; omega)).trans (Nat.pow_log_le_self 2 (by omega))
      have hsub : quadraticDyadicDivisors M j ⊆
          (oddSquarefreeRange (2 * 2 ^ j)).filter (2 ^ j ≤ ·) := by
        intro m hm
        exact Finset.mem_filter.mpr
          ⟨quadraticDyadicDivisors_subset_double M j hm, (quadraticDyadicDivisors_bounds hm).1⟩
      apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      apply (h (2 ^ j) hR v).trans
      apply mul_le_mul_of_nonneg_right _ hE
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hC
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hRM) (Nat.cast_nonneg N)) hε
      · exact add_le_add (by exact_mod_cast hRM) le_rfl
      · positivity
      · positivity
    _ = _ := by simp; ring

theorem quadratic_sieve_of_row_bound {M N : ℕ} {T : ℝ}
    (h : QuadraticRowBound (oddSquarefreeRange M) N T) : QuadraticSieveBound M N (2 * T) := by
  intro v
  have hv := h v
  have hw := h (reciprocityTwist v)
  rw [quadraticSieveEnergy_reciprocityTwist] at hw
  have htw : reciprocityTwist (reciprocityTwist v) = v := by
    funext n
    simp only [reciprocityTwist]
    split_ifs <;> simp
  have hs : (∑ m ∈ oddSquarefreeRange M, ‖quadraticSieveSum N v m‖ ^ 2) ≤
      quadraticRowEnergy (oddSquarefreeRange M) N v +
        quadraticRowEnergy (oddSquarefreeRange M) N (reciprocityTwist v) := by
    unfold quadraticRowEnergy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    have ho := (Finset.mem_filter.mp hm).2.1
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h1 | h3
    · rw [quadraticTransposeSum_one_mod_four N v m h1]
      linarith [sq_nonneg ‖quadraticTransposeSum N (reciprocityTwist v) m‖]
    · rw [quadraticTransposeSum_three_mod_four N (reciprocityTwist v) m h3, htw]
      linarith [sq_nonneg ‖quadraticTransposeSum N v m‖]
  nlinarith only [hs, hv, hw]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGrowthBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_growth_of_dyadic (p : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      QuadraticRowBound ((oddSquarefreeRange (2 * M)).filter (M ≤ ·)) N
        (C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + (N : ℝ) ^ p))) :
    QuadraticSieveGrowth p := by
  intro ε hε
  obtain ⟨C, hC, hc⟩ := h (ε / 2) (by positivity)
  let A := 1 + ((ε / 2) * Real.log 2)⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * C * A, by positivity, ?_⟩
  intro M N hM hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hXp : 0 < (M : ℝ) * N := mul_pos hMR hNR
  have hMX : (M : ℝ) ≤ (M : ℝ) * N := le_mul_of_one_le_right hMR.le (by exact_mod_cast hN)
  have hl : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ A * ((M : ℝ) * N) ^ (ε / 2) := by
    apply (quadratic_dyadic_count_bound (ε / 2) (by positivity) M hM).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hMR.le hMX (by positivity)) hA.le
  have hfull := quadratic_full_rows_of_dyadic (by positivity : (0 : ℝ) ≤ ε / 2)
    hC.le (by omega : 0 < M) (fun R hR => hc R N hR hN)
  apply (quadratic_sieve_of_row_bound hfull).mono_constant
  have he : ((M : ℝ) * N) ^ ε =
      ((M : ℝ) * N) ^ (ε / 2) * ((M : ℝ) * N) ^ (ε / 2) := by
    rw [← Real.rpow_add hXp]
    congr 1
    ring
  calc
    _ ≤ 2 * ((A * ((M : ℝ) * N) ^ (ε / 2)) * C *
        ((M : ℝ) * N) ^ (ε / 2) * ((M : ℝ) + (N : ℝ) ^ p)) := by gcongr
    _ = _ := by rw [he]; ring

end Ostmann

end OAI

end
