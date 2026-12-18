import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailSieveParameters
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailSparsePairSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseNumericalContradiction

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseSubsetParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem primeProduct_le_exp_sum_log {ι : Type*} (T : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ T, 0 < p i) :
    ((∏ i ∈ T, p i : ℕ) : ℝ) = Real.exp (∑ i ∈ T, Real.log (p i)) := by
  rw [Nat.cast_prod, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  exact (Real.exp_log (by exact_mod_cast hp i hi)).symm

theorem eventual_sparse_subset_parameters (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (p : Fin n → ℕ),
      (∀ i, p i ∈ logLogPrimeBand L) →
      ∀ T : Finset (Fin n), (T.card : ℝ) ≤ c * L →
      (∏ i ∈ T, p i) ≤ ⌊Real.exp (Real.exp L / 2)⌋₊ ∧
      (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16 := by
  have hsmall := eventual_small_subset_reciprocal (1 / 20) c (by norm_num) hc
  have hgrowth := ((isLittleO_pow_exp_pos_mul_atTop 1
    (show (0 : ℝ) < 1 / 10 by norm_num)).const_mul_left c).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall, hgrowth, eventually_ge_atTop (1 : ℝ)] with L hsmall hgrowth hL
  intro n p hp T hT
  have hLp : 0 < L := by linarith
  have hlin : c * L ≤ (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hLp.le),
      abs_of_pos (Real.exp_pos _)] using hgrowth
  have hsum : (∑ i ∈ T, Real.log (p i)) ≤ Real.exp L / 2 := by
    calc
      _ ≤ (T.card : ℝ) * Real.exp ((9 / 10 : ℝ) * L) := by
        have hh := Finset.sum_le_sum (s := T) (fun i _ => (logLogPrimeBand_mem (hp i)).2.2)
        simpa only [Finset.sum_const, nsmul_eq_mul] using hh
      _ ≤ (c * L) * Real.exp ((9 / 10 : ℝ) * L) :=
        mul_le_mul_of_nonneg_right hT (Real.exp_nonneg _)
      _ ≤ ((1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L)) *
          Real.exp ((9 / 10 : ℝ) * L) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        rw [show (1 / 10 : ℝ) * L + (9 / 10 : ℝ) * L = L by ring]
        ring
  refine ⟨Nat.le_floor ?_, ?_⟩
  · rw [primeProduct_le_exp_sum_log T p (fun i _ => (logLogPrimeBand_mem (hp i)).1.pos)]
    exact Real.exp_le_exp.mpr hsum
  · apply hsmall (T.image p)
    · have hcard : ((T.image p).card : ℝ) ≤ T.card := by
        exact_mod_cast Finset.card_image_le (s := T) (f := p)
      exact hcard.trans hT
    · intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      have hprime := (logLogPrimeBand_mem (hp i)).1
      refine ⟨hprime.pos, ?_⟩
      have he := Real.add_one_le_exp ((1 / 20 : ℝ) * L)
      linarith [(logLogPrimeBand_mem (hp i)).2.1]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTailSieveContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem sparse_tail_sieve_contradiction (ls : PublishedAdditiveLargeSieve)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (N lo X Q : ℕ)
    (hdis : ∀ q, q.Prime → Disjoint (tailResidues A N q) (negTailResidues B N q))
    (hcut : N + Q ≤ lo) (hQ : 1 ≤ Q)
    (hAt : (positiveSummandTail A lo X).Nonempty)
    (hBt : (negativeSummandTail B lo X).Nonempty)
    {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (hpQ : ∀ i, p i ≤ Q)
    (hp100 : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N (p i)))
    (hhi : ∀ i, residueDensity (tailDensityMask A N (p i)) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b,
      ‖normalizedResidueTransform (tailDensityMask A N (p i)) b‖ ≤ ε ^ 2)
    (L : ℝ) (hL : 1 ≤ L) (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (hHlow : (17 / 25) * L ≤ ∑ i, (p i : ℝ)⁻¹)
    (K : ℕ) (hK : 1000 * L ≤ K)
    (hprod : ∀ T : Finset (Fin n), T.card ≤ 2 * K → (∏ i ∈ T, p i) ≤ Q)
    (hsmall : ∀ T : Finset (Fin n), T.card ≤ 2 * K →
      (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16)
    (hP : (∑ q ∈ Nat.primesLE Q,
      |Real.log (((Finset.range q \ tailSupport A N q).card : ℝ) /
        (tailSupport A N q).card)| / q) ≤ L ^ (3 / 4 : ℝ) / 16)
    (c : ℝ) (hcpos : 0 < c)
    (hcover : c * (∏ i, sparseKernelUnitFactor (p i)
        (((largeTransformSpectrum (normalizedResidueTransform (tailDensityMask A N (p i)))).card : ℝ) / p i)) * X ≤
      Real.log X * ∑ a ∈ summandTail A lo X, ∑ b ∈ summandTail B lo X,
        sparseSubsetWeight p (fun i => tailDensityMask A N (p i)) K
          (fun i => ((a + b : ℕ) : ZMod (p i))))
    (hlogX : Real.log (X : ℝ) = Real.exp L) (hX : 0 < (X : ℝ))
    (hQsize : (X : ℝ) / 4 ≤ (Q : ℝ) ^ 2)
    (hDsize : ((X : ℝ) + 1) + (Q : ℝ) ^ 2 ≤ 3 * X)
    (hmargin : 18432 * Real.exp (L - (8 / 5) * ((17 / 25) * L) +
      2 * L ^ (3 / 4 : ℝ)) < c) : False := by
  have hb := enumerated_tail_sieve_energy_budgets ls hA hB N lo X Q hdis hcut hQ
    hAt hBt p hc hpQ (2 * K) hprod hsmall (L ^ (3 / 4 : ℝ))
    (Real.rpow_pos_of_pos (by linarith) _) hP
  let S := fun i => tailDensityMask A N (p i)
  have hS (i : Fin n) : (S i).Nonempty := tailDensityMask_nonempty hA N _ (Fact.out : (p i).Prime).pos
  have hSp (i : Fin n) : (S i).card < p i :=
    tailDensityMask_card_lt hB N _ (Fact.out : (p i).Prime).pos (hdis _ Fact.out)
  have hcover' := summandTail_sparse_coverage p S K A B lo X _ (Real.exp L) hlogX hcover
  have hfinal := sparse_pair_coverage_size_bound p S hS hSp hp100 hlo hhi ε hε hεsmall hL1
    L hL hH K hK (positiveSummandTail A lo X) (negativeSummandTail B lo X) hAt hBt
    (fun x i => (x : ZMod (p i))) (fun x i => (x : ZMod (p i)))
    (fun x hx i => positiveSummandTail_mem_mask A N lo X _ (Fact.out : (p i).Prime).pos
      (by have := hpQ i; omega) hx)
    (fun x hx i => negativeSummandTail_mem_mask_complement N lo X _ (Fact.out : (p i).Prime).pos
      (hdis _ Fact.out) (by have := hpQ i; omega) hx)
    ((Q : ℝ) / 16 * Real.exp (-(L ^ (3 / 4 : ℝ))))
    (((X : ℝ) + 1) + (Q : ℝ) ^ 2) c X (Real.exp L)
    (by positivity) (by positivity) hcpos.le hX.le (Real.exp_nonneg _) ?_ ?_ hcover'
  · apply sparse_sieve_numerical_impossible c _ X Q (((X : ℝ) + 1) + (Q : ℝ) ^ 2)
      (∑ i, (p i : ℝ)⁻¹) L hcpos ?_ hX (by positivity) hQsize hDsize hHlow hmargin hfinal
    exact (sparse_finite_contraction p S hS hSp hp100 hlo hhi ε hε hεsmall hL1 L hL hH K hK).1
  · simpa only [positiveSummandTail_card, S] using hb.1
  · simpa only [negativeSummandTail_card, S] using hb.2

end Ostmann

end OAI

end
