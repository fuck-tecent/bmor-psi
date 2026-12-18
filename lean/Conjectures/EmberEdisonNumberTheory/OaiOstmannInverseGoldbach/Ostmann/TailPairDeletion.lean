import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailCharacterRotation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FewKernelContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstantModeBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth
import Mathlib.Data.Int.Interval
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSizeFiniteInequality

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BiasedAffineContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem biased_affine_populations_impossible (P₀ : PublishedProgressionInput)
    (H : PublishedRealZeroInput P₀) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop) (C : ℝ) (hM : MertensLowerBound C)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
      ∀ᶠ T : ℝ in atTop, ∀ (L J : ℝ) (P : Finset ℕ) (k Z M m : ℕ)
        (h : ℤ) (eS eT : ℕ → ℂ) (S U : Finset ℤ),
        T ^ (3 / 2 : ℝ) ≤ L → L₀ ≤ L → 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
        0 < J → Real.exp T ≤ Cpop * T * J →
        J * Real.exp (-T / (k - 1 : ℕ)) ≤ P.card →
        Real.exp (3 * T / 5) ≤ P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
        1 ≤ Z → 1 ≤ M → M ≤ Z ^ k → ((Z : ℝ) ^ k) ≤ Real.exp (2 * L) →
        (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
        (∀ p ∈ P, ‖eS p‖ ≤ 1) → (∀ p ∈ P, ‖eT p‖ ≤ 1) →
        (∀ p ∈ P, T ≤ Real.log (p : ℝ)) → 4 * L ≤ (c / 2) * P.card * T →
        0 < m → (m : ℝ) ≤ Real.exp (η * L) → h.natAbs.Coprime m →
        (∀ x ∈ S, |(m : ℤ) * x - h| ≤ M) →
        (∀ x ∈ U, |(m : ℤ) * x - h| ≤ M) →
        (∀ x ∈ S, c ≤ ‖quadraticPrimeMean P eS ((m : ℤ) * x - h)‖) →
        (∀ x ∈ U, c ≤ ‖quadraticPrimeMean P eT ((m : ℤ) * x - h)‖) →
        (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ U, ∀ y ∈ U, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ S, ∀ y ∈ U, (x - y).natAbs.Prime ∧
          kernelSplitCutoff η L < (x - y).natAbs) →
        a * Real.exp (L / 2) / L ^ 6 ≤ S.card →
        a * Real.exp (L / 2) / L ^ 6 ≤ U.card → False := by
  obtain ⟨η, L₀, hη, hηU, hL₀, hno⟩ := few_kernel_populations_impossible P₀ H hSiegel C hM a ha
  refine ⟨η, L₀, hη, hηU, hL₀, ?_⟩
  filter_upwards [eventual_affine_kernel_count sieve Cpop hCpop (η / 100) c (by positivity) hc] with T hcount
  intro L J P k Z M m h eS eT S U hTL hL hk hkU hJ hpop hcenter hsize hZU hZ hM1 hMZ hZL
    hP hodd hPZ heS heT hlogp hdiv hm hmU hred hboundS hboundU hbiasS hbiasU
    hspanS hspanU hcross hsizeS hsizeU
  obtain ⟨f, r, hfcard, hf⟩ := hcount L J P k Z M m h eS S hTL hk hkU hJ hpop hcenter
    hsize hZU hZ hM1 hMZ hZL hP hodd hPZ heS hlogp hdiv hboundS hbiasS
  obtain ⟨g, s, hgcard, hg⟩ := hcount L J P k Z M m h eT U hTL hk hkU hJ hpop hcenter
    hsize hZU hZ hM1 hMZ hZL hP hodd hPZ heT hlogp hdiv hboundU hbiasU
  exact hno L hL S U f g r s m h hm hmU hred hfcard hgcard
    (fun x hx => ⟨(hf x hx).1, (hf x hx).2.2.1, (hf x hx).2.2.2.1⟩)
    (fun x hx => ⟨(hg x hx).1, (hg x hx).2.2.1, (hg x hx).2.2.2.1⟩)
    hspanS hspanU hcross hsizeS hsizeU

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalLocalScaleBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_original_local_scales :
    ∀ᶠ V : ℝ in atTop, ∀ L : ℝ,
      V ^ (8 / 5 : ℝ) / 2 ≤ L → L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ) →
      V ^ (3 / 2 : ℝ) ≤ L ∧ L ≤ 2 * V ^ 2 ∧ 13 * V ≤ L ∧
      V ^ (3 / 5 : ℝ) / 2 ≤ (originalMomentOrder L V : ℝ) ∧
      (originalMomentOrder L V : ℝ) ≤ 2 * V ^ (3 / 5 : ℝ) ∧
      (originalMomentOrder L V : ℝ) * Real.log 2 ≤ V ∧
      1 ≤ originalHolderOrder V ∧
      V ^ (1 / 1000000 : ℝ) / 2 ≤ (originalHolderOrder V : ℝ) ∧
      (originalHolderOrder V : ℝ) ≤ V ^ (1 / 1000000 : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).eventually_ge_atTop 60,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000000 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℝ)] with V h10 h25 h35 hμ hV L hLlo hLhi
  have hVp : 0 < V := by linarith
  have hsize := originalMomentOrder_size L V hVp hLlo hLhi h35
  have hholder := originalHolderOrder_bounds V hVp.le hμ
  have hpow32 : V ^ (8 / 5 : ℝ) = V ^ (3 / 2 : ℝ) * V ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hVp]; congr 1; norm_num
  have hpow1 : V ^ (8 / 5 : ℝ) = V * V ^ (3 / 5 : ℝ) := by
    rw [show (8 / 5 : ℝ) = 1 + 3 / 5 by norm_num, Real.rpow_add hVp, Real.rpow_one]
  have hpow2 : V ^ (8 / 5 : ℝ) ≤ V ^ 2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hV (show (8 / 5 : ℝ) ≤ 2 by norm_num)
  have hpowlog : V = V ^ (3 / 5 : ℝ) * V ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add hVp, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
  have h32 : V ^ (3 / 2 : ℝ) ≤ L := by
    have hm := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg hVp.le (3 / 2 : ℝ))
    rw [← hpow32] at hm
    linarith
  have h13 : 13 * V ≤ L := by
    have hm := mul_le_mul_of_nonneg_left h35 hVp.le
    rw [← hpow1] at hm
    linarith
  have hlog : (originalMomentOrder L V : ℝ) * Real.log 2 ≤ V := by
    have hlog2 : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
    have hm := mul_le_mul_of_nonneg_left h25 (Real.rpow_nonneg hVp.le (3 / 5 : ℝ))
    rw [← hpowlog] at hm
    have hk := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (originalMomentOrder L V))
    nlinarith only [hm, hk, hsize.2]
  exact ⟨h32, by nlinarith, h13, hsize.1, hsize.2, hlog, hholder.1, hholder.2.1, hholder.2.2⟩

theorem eventual_originalMomentOrder_population (C : ℝ) (hC : 0 < C) :
    ∀ᶠ V : ℝ in atTop, ∀ (L : ℝ) (J : ℕ),
      V ^ (8 / 5 : ℝ) / 2 ≤ L → L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ) →
      Real.exp V ≤ C * V * J → 2 * (originalMomentOrder L V) ^ 2 ≤ J := by
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop 3 (show (0 : ℝ) < 1 by norm_num)).const_mul_left
    (8 * C)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hpoly, eventual_original_local_scales, eventually_ge_atTop (1 : ℝ)]
    with V hpoly hsc hV L J hLlo hLhi hpop
  have hnum : 8 * C * V ^ 3 ≤ Real.exp V := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (8 * C) * V ^ 3),
      one_mul, abs_of_pos (Real.exp_pos _)] using hpoly
  have hJ : 8 * V ^ 2 ≤ (J : ℝ) := by
    have hp := hnum.trans hpop
    have hCV : 0 < C * V := mul_pos hC (by linarith)
    apply (mul_le_mul_iff_left₀ hCV).mp
    nlinarith only [hp]
  have hk := (hsc L hLlo hLhi).2.2.2.2.1
  have hpow : V ^ (3 / 5 : ℝ) ≤ V := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hV (show (3 / 5 : ℝ) ≤ 1 by norm_num)
  have hkV : (originalMomentOrder L V : ℝ) ≤ 2 * V := by linarith
  have hk0 : (0 : ℝ) ≤ originalMomentOrder L V := Nat.cast_nonneg _
  have hh : 2 * (originalMomentOrder L V : ℝ) ^ 2 ≤ (J : ℝ) := by nlinarith
  exact_mod_cast hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SupportedAlphabetSum.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem finite_sum_embedding_support {A B M : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid M] (e : B ↪ A) (f : A → M)
    (hf : ∀ a, a ∉ Set.range e → f a = 0) :
    (∑ a, f a) = ∑ b, f (e b) := by
  rw [← Finset.sum_image e.injective.injOn]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro a _ ha
  apply hf a
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using ha

theorem productPrior_alphabet_sum {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (e : B ↪ A) (μ : I → A → ℝ) (F : (I → A) → ℂ)
    (hμ : ∀ i a, μ i a ≠ 0 → a ∈ Set.range e) :
    (∑ x : I → A, ((∏ i, μ i (x i) : ℝ) : ℂ) * F x) =
      ∑ y : I → B, ((∏ i, μ i (e (y i)) : ℝ) : ℂ) * F (e ∘ y) := by
  let E : (I → B) ↪ (I → A) :=
    ⟨fun y => e ∘ y, fun x y h => funext fun i => e.injective (congrFun h i)⟩
  apply finite_sum_embedding_support E
  intro x hx
  have hp : (∏ i, μ i (x i)) = 0 := by
    by_contra hn
    have hi (i) : x i ∈ Set.range e := hμ i _ ((Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i))
    apply hx
    refine ⟨fun i => Classical.choose (hi i), ?_⟩
    funext i
    exact Classical.choose_spec (hi i)
  simp only [hp, Complex.ofReal_zero, zero_mul]

theorem movingSamplesPrior_alphabet_sum {A B : Type*} [Fintype A] [Fintype B]
    (e : B ↪ A) (μ : ℕ → A → ℝ) (n : ℕ) (F : MovingSampleSlots A n → ℂ)
    (hμ : ∀ j a, j < n → μ j a ≠ 0 → a ∈ Set.range e) :
    (∑ x : MovingSampleSlots A n, (movingSamplesPrior μ x : ℂ) * F x) =
      ∑ y : MovingSampleSlots B n,
        (movingSamplesPrior (fun j b => μ j (e b)) y : ℂ) * F (y.map e) := by
  rw [movingSamplesPrior_reindex, movingSamplesPrior_reindex]
  rw [productPrior_alphabet_sum e (fun i => μ (movingSampleTier i))
    (fun x => F ((movingSampleCoordinates A n).symm x))
    (fun i a ha => hμ _ a (movingSampleTier_lt i) ha)]
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  apply (movingSampleCoordinates A n).injective
  funext i
  simp only [Equiv.apply_symm_apply, movingSampleCoordinates_map]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WholeShellMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem whole_shell_mass_lower {C : ℝ} (hM : MertensEstimate C)
    (u v : ℝ) (hu : 1 ≤ u) (herror : 2 * (Real.log 2 + 2 * C) ≤ u)
    (huv : 2 * u ≤ v) :
    (1 / 4 : ℝ) ≤ ∑ p ∈ primeLogCellSet 1 0 u v, (p : ℝ)⁻¹ := by
  have hband := (logPrimeBand_weight_bounds u C hu hM).1
  have hsub : logPrimeBand u ⊆ primeLogCellSet 1 0 u v := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := logPrimeBand_mem hp
    exact mem_primeLogCellSet_iff.mpr ⟨hprime, by simp only [Nat.modEq_one],
      hlo, hhi.trans huv⟩
  have hweight : (∑ p ∈ logPrimeBand u, Real.log (p : ℝ) / p) ≤
      (2 * u) * ∑ p ∈ logPrimeBand u, (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hhi := (logPrimeBand_mem hp).2.2
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ (p : ℝ)⁻¹)
  have hmass : (1 / 4 : ℝ) ≤ ∑ p ∈ logPrimeBand u, (p : ℝ)⁻¹ := by
    nlinarith
  exact hmass.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WholeShellLinearMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem logPrimeBand_mass_quarter {C : ℝ} (hM : MertensEstimate C)
    (u : ℝ) (hu : 1 ≤ u) (he : 2 * (Real.log 2 + 2 * C) ≤ u) :
    (1 / 4 : ℝ) ≤ ∑ p ∈ logPrimeBand u, (p : ℝ)⁻¹ := by
  have hw := (logPrimeBand_weight_bounds u C hu hM).1
  have hb : (∑ p ∈ logPrimeBand u, Real.log (p : ℝ) / p) ≤
      (2 * u) * ∑ p ∈ logPrimeBand u, (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (logPrimeBand_mem hp).2.2 (by positivity : 0 ≤ (p : ℝ)⁻¹)
  nlinarith

theorem whole_shell_geometric_mass {C : ℝ} (hM : MertensEstimate C)
    (u v : ℝ) (hu : 1 ≤ u) (he : 2 * (Real.log 2 + 2 * C) ≤ u)
    (N : ℕ) (hN : (2 : ℝ) ^ N * u ≤ v) :
    (N : ℝ) / 4 ≤ ∑ p ∈ primeLogCellSet 1 0 u v, (p : ℝ)⁻¹ := by
  let B := fun i : Fin N => logPrimeBand ((2 : ℝ) ^ i.val * u)
  have hpow (i : ℕ) : u ≤ (2 : ℝ) ^ i * u :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hband (i : Fin N) : (1 / 4 : ℝ) ≤ ∑ p ∈ B i, (p : ℝ)⁻¹ :=
    logPrimeBand_mass_quarter hM _ (hu.trans (hpow _)) (he.trans (hpow _))
  have hdisj (i j : Fin N) (hij : i.val < j.val) : Disjoint (B i) (B j) := by
    apply Finset.disjoint_left.mpr
    intro p hi hj
    have hip := (logPrimeBand_mem hi).2.2
    have hjp := (logPrimeBand_mem hj).2.1
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hij)) (by linarith : 0 ≤ u)
    rw [pow_succ] at hp
    nlinarith
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) B := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
    · exact hdisj i j h
    · exact (hdisj j i h).symm
  have hsub : (Finset.univ.biUnion B) ⊆ primeLogCellSet 1 0 u v := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hprime, hlo, hhi⟩ := logPrimeBand_mem hi
    apply mem_primeLogCellSet_iff.mpr
    refine ⟨hprime, by simp only [Nat.modEq_one], (hpow i.val).trans_lt hlo, ?_⟩
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt i.isLt)) (by linarith : 0 ≤ u)
    rw [pow_succ] at hp
    exact hhi.trans ((by nlinarith : 2 * ((2 : ℝ) ^ i.val * u) ≤ (2 : ℝ) ^ N * u).trans hN)
  calc
    (N : ℝ) / 4 = ∑ _i : Fin N, (1 / 4 : ℝ) := by simp; ring
    _ ≤ ∑ i : Fin N, ∑ p ∈ B i, (p : ℝ)⁻¹ := Finset.sum_le_sum (fun i _ => hband i)
    _ = ∑ p ∈ Finset.univ.biUnion B, (p : ℝ)⁻¹ := (Finset.sum_biUnion hpair).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem whole_shell_linear_mass {C : ℝ} (hM : MertensEstimate C) :
    ∀ᶠ L : ℝ in atTop, L / 8000 ≤
      ∑ p ∈ primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)), (p : ℝ)⁻¹ := by
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 1000))).eventually
      (eventually_ge_atTop (2 * (Real.log 2 + 2 * C)))
  filter_upwards [ht, eventually_ge_atTop (2000 : ℝ)] with L hlarge hL
  let N : ℕ := ⌊L / 1000⌋₊
  have hL0 : 0 ≤ L := by linarith
  have hNu : (N : ℝ) ≤ L / 1000 := Nat.floor_le (by positivity)
  have hNl : L / 1000 - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hp : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hN : (2 : ℝ) ^ N * Real.exp ((4 / 1000 : ℝ) * L) ≤
      Real.exp ((6 / 1000 : ℝ) * L) := by
    rw [hp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg N (α := ℝ))
    nlinarith
  have hmass := whole_shell_geometric_mass hM
    (Real.exp ((4 / 1000 : ℝ) * L)) (Real.exp ((6 / 1000 : ℝ) * L))
    (Real.one_le_exp (by positivity)) hlarge N hN
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WholeShellRetainedLinearMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem whole_shell_retained_linear_mass {C : ℝ} (hM : MertensEstimate C)
    (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp (K * L) →
      L / 16000 ≤ ∑ p ∈ primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D, (p : ℝ)⁻¹ := by
  filter_upwards [whole_shell_linear_mass hM,
    arithmetic_exponent_absorption 0 (4 / 1000) 0 K 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (16000 : ℝ)] with L hmass hrate hL
  intro D hD
  let S := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
    (Real.exp ((6 / 1000 : ℝ) * L))
  have hL0 : 0 ≤ L := by linarith
  have hlo : ∀ p ∈ S, Real.exp (Real.exp ((4 / 1000 : ℝ) * L)) ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hp, _, hlo, _⟩ := mem_primeLogCellSet_iff.mp hp
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp hlo).le
  have hdel : (∑ p ∈ S ∩ D, (p : ℝ)⁻¹) ≤ 1 := by
    apply (bulk_deleted_reciprocal_mass_le S D _ hlo).trans
    apply (mul_le_mul_of_nonneg_right hD (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply (Real.exp_le_exp.mpr (show K * L + -Real.exp ((4 / 1000 : ℝ) * L) ≤ 0 from ?_)).trans_eq
    · exact Real.exp_zero
    · simp only [zero_mul, Real.exp_zero, mul_one, one_mul, pow_one] at hrate
      nlinarith [mul_nonneg hK hL0]
  have hs := Finset.sum_inter_add_sum_sdiff S D (fun p : ℕ => (p : ℝ)⁻¹)
  change L / 16000 ≤ ∑ p ∈ S \ D, (p : ℝ)⁻¹
  change L / 8000 ≤ ∑ p ∈ S, (p : ℝ)⁻¹ at hmass
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialCellRoundingBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

theorem initial_cell_rounding_budget (k : ℕ) (R D L : ℝ)
    (hk : 2 ≤ k) (hR : 0 ≤ R) (hL : 1 ≤ L) (hD : D ≤ R * L)
    (hlarge : 14 * (64 * R + 3) ≤ (k : ℝ) ^ 3)
    (hscale : 4 ≤ (k : ℝ) ^ 4 * L) :
    (6 + 4 * k) * (64 * D + 1) + 2 * ((3 + 2 * k : ℕ) + 3) ≤
      (spectatorBulkCount k L : ℝ) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by linarith
  have hcoef : (6 + 4 * (k : ℝ)) * (64 * R + 3) ≤ (k : ℝ) ^ 4 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hlarge hk0
    nlinarith only [hh, hk2, hR]
  have herr : (6 + 4 * k) * (64 * D + 1) + 2 * ((3 + 2 * k : ℕ) + 3) ≤
      (6 + 4 * (k : ℝ)) * (64 * R + 3) * L := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ 64 * (6 + 4 * (k : ℝ)) by positivity),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ 18 + 12 * (k : ℝ) by positivity), hk0]
  apply herr.trans
  calc
    _ ≤ (k : ℝ) ^ 4 / 2 * L := mul_le_mul_of_nonneg_right hcoef hL0
    _ = (k : ℝ) ^ 4 * L / 2 := by ring
    _ ≤ _ := spectatorBulkCount_half k L hscale

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialProductWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def selectedInitialLogCenter (G Y cb cd : ℝ) (top : ℕ)
    (centers : List ℕ) : ℝ :=
  2 * (G + cb + cd + 3 * top + 2 * (centers.map (fun j : ℕ => (j : ℝ))).sum) - Y

theorem selected_initial_center_bounds
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G cb cd Bs BD Bz : ℝ}
    {D : Finset ℕ} {centers : List ℕ} (k : ℕ)
    (htop : SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top)
    (hcenters : List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
      centers (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L))) :
    let Δ := spectatorBaseGap Bs ((k : ℝ) ^ 4) (spectatorBulkCount k L)
    Δ ≤ selectedInitialLogCenter G Y cb cd top centers ∧
      selectedInitialLogCenter G Y cb cd top centers ≤
        Δ + (6 + 4 * k) * (64 * tailDefectBudget a C Y + 1) := by
  intro Δ
  have herror := selected_initial_total_error k htop hcenters
  have hsum := selected_compensation_centers_sum_bounds hcenters
  have htotal := moving_protected_and_compensation_total k BD Bz L Y G cd Δ
  have ht := htop.1
  change (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6 ≤
    (top : ℝ) at ht
  change 2 * G + 2 * cd + movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) +
    (movingCompensationTargets (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
      (movingCompensationGaps k BD Bz L)).sum = Y + Δ at htotal
  constructor
  · dsimp only [selectedInitialLogCenter]
    linarith only [ht, hsum.1, htotal]
  · have hh := (abs_le.mp herror).2
    dsimp only [selectedInitialLogCenter]
    linarith only [hh]

theorem selectedInitialCellCenter_sum (top : ℕ) (centers : List ℕ) :
    (∑ i : Fin (initialSmallCellList top centers).length,
      ((initialSmallCellList top centers).get i : ℝ)) =
        3 * top + 2 * (centers.map (fun j : ℕ => (j : ℝ))).sum := by
  rw [← List.sum_ofFn]
  have he : (List.ofFn (fun i : Fin (initialSmallCellList top centers).length =>
      ((initialSmallCellList top centers).get i : ℝ))) =
      (initialSmallCellList top centers).map (fun j : ℕ => (j : ℝ)) := by
    change List.ofFn ((fun j : ℕ => (j : ℝ)) ∘ (initialSmallCellList top centers).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he]
  exact initialSmallCellList_sum top centers


theorem selected_initial_product_window
    {A B : Set ℕ} {N endpoint top : ℕ} {a C L Y G cb cd target : ℝ}
    {D : Finset ℕ} {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y endpoint D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y endpoint D (w / 4) j) centers targets)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (b d : ℕ)
    (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) :
    let cells := initialSmallCellList top centers
    let μc := fun i : Fin cells.length => primeSubsetPrior P
      (selectedTailCellPrimes A B N Y endpoint D (cells.get i))
    let ν := Fin.cons (smoothGiantPrior P logCellProfile G)
      (Fin.append μb (Fin.append μd μc))
    let Δ := selectedInitialLogCenter G Y cb cd top centers
    ∀ x : Fin (((b + (d + cells.length)) + 1) + ((b + (d + cells.length)) + 1)) → P,
      productPrior (Fin.append ν ν) x ≠ 0 →
      doubledHalfWeight (fun y : Fin ((b + (d + cells.length)) + 1) → P =>
        (initialHalfCutoffWeight (fun q : P => (q : ℕ)) b d cells.length cb cd (Fin.tail y) : ℂ)) x ≠ 0 →
      Real.exp Y * Real.exp (Δ - 2 * (cells.length + 3)) ≤ ∏ i, (x i : ℝ) ∧
        (∏ i, (x i : ℝ)) ≤ Real.exp Y * Real.exp (Δ + 2 * (cells.length + 3)) := by
  intro cells μc ν Δ x hprior hw
  have hgiant (p : P) (hp : smoothGiantPrior P logCellProfile G p ≠ 0) :
      |Real.log (p : ℝ) - G| ≤ 1 := by
    have hh := smoothGiantPrior_active_bounds P hP logCellProfile G logCellProfile_zero_outside p hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hP p p.property).pos
    have hlo := (Real.lt_log_iff_exp_lt hp0).mpr hh.1
    have hhi := (Real.log_lt_iff_lt_exp hp0).mpr hh.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcell (i : Fin cells.length) (p : P) (hp : μc i p ≠ 0) :
      |Real.log (p : ℝ) - (cells.get i : ℝ)| ≤ 1 := by
    have hmem := primeSubsetPrior_support P _ p hp
    obtain ⟨t, ht⟩ := initial_selected_cells_valid htop hcenters _ (List.get_mem cells i)
    obtain ⟨_, _, _, _, _, _, hsupport⟩ := ht
    have hs := hsupport p hmem
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hs.1.pos
    have hlo := (Real.lt_log_iff_exp_lt hp0).mpr hs.2.1
    have hhi := (Real.log_le_iff_le_exp hp0).mpr hs.2.2.1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htarget : |2 * (G + cb + cd + ∑ i : Fin cells.length, (cells.get i : ℝ)) -
      (Real.log (Real.exp Y) + Δ)| ≤ 0 := by
    rw [Real.log_exp]
    change |2 * (G + cb + cd + ∑ i : Fin (initialSmallCellList top centers).length,
      ((initialSmallCellList top centers).get i : ℝ)) -
        (Y + selectedInitialLogCenter G Y cb cd top centers)| ≤ 0
    rw [selectedInitialCellCenter_sum]
    simp only [selectedInitialLogCenter]
    ring_nf
    simp
  simpa only [zero_add] using initial_doubled_product_window P hP b d cells.length
    (smoothGiantPrior P logCellProfile G) μb μd μc G cb cd (fun i => (cells.get i : ℝ))
    hgiant hcell (Real.exp Y) Δ 0 (Real.exp_pos _) htarget x hprior hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialWindowRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

theorem selected_initial_window_rate
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G cb cd Bs BD Bz R : ℝ}
    {D : Finset ℕ} {centers : List ℕ} (k : ℕ) (hk : 2 ≤ k)
    (hL : 1 ≤ L) (hR : 0 ≤ R) (hD : tailDefectBudget a C Y ≤ R * L)
    (hlarge : 14 * (64 * R + 3) ≤ (k : ℝ) ^ 3)
    (hscale : 4 ≤ (k : ℝ) ^ 4 * L)
    (htop : SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top)
    (hcenters : List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
      centers (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L))) (hlen : centers.length = k) :
    let m := spectatorBulkCount k L
    let Δ := selectedInitialLogCenter G Y cb cd top centers
    let W : ℝ := 2 * ((initialSmallCellList top centers).length + 3)
    (Bs - 1 + 8 * Real.log ((k : ℝ) ^ 4)) * m ≤ Δ - W ∧
      Δ + W ≤ (Bs + 1 + 8 * Real.log ((k : ℝ) ^ 4)) * m := by
  intro m Δ W
  have hbound := selected_initial_center_bounds k htop hcenters
  have hround := initial_cell_rounding_budget k R (tailDefectBudget a C Y) L
    hk hR hL hD hlarge hscale
  have hW : W = 2 * (((3 + 2 * k : ℕ) : ℝ) + 3) := by
    dsimp only [W]
    rw [initialSmallCellList_length, hlen]
  rw [← hW] at hround
  dsimp only [spectatorBaseGap] at hbound
  constructor <;> dsimp only [Δ, m] at * <;> linarith only [hbound.1, hbound.2, hround]

theorem selected_initial_normalizer_rate (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : 0 < L) (hscale : 4 ≤ (k : ℝ) ^ 4 * L)
    (top : ℕ) (centers : List ℕ) (hlen : centers.length = k) :
    let m := spectatorBulkCount k L
    let C := initialHalfNormalizer (m / 2) (m / 2)
      (initialSmallCellList top centers).length (1 / 320000) L (91 / 100)
    (∏ i, Fin.append C C i) * L ^ (2 * m) ≤
      Real.exp ((4 - 2 * Real.log (1 / 320000)) * m) := by
  intro m C
  have heven : m / 2 + m / 2 = m := by
    obtain ⟨t, ht⟩ := spectatorBulkCount_even k L
    dsimp only [m]
    omega
  have hcell := initial_cell_normalizer_budget k hk L (91 / 100) hL.le (by norm_num) hscale
  have hlen' : (initialSmallCellList top centers).length = 3 + 2 * k := by
    rw [initialSmallCellList_length, hlen]
  have hh := initial_mixed_normalizer_bound (m / 2) (m / 2)
    (initialSmallCellList top centers).length (1 / 320000) L (91 / 100)
    (by norm_num) hL (by simpa only [hlen', heven] using hcell)
  simpa only [heven] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/IntegerIntervalCoordinates.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def integerIntervalIndices (A : Finset ℤ) (J : ℤ) (M : ℕ) : Finset (Fin M) :=
  Finset.univ.filter (fun i => J + (i.val : ℤ) ∈ A)

def integerIntervalPoint (J : ℤ) {M : ℕ} (i : Fin M) : ℤ := J + (i.val : ℤ)

 theorem integerIntervalPoint_injective (J : ℤ) (M : ℕ) :
    Function.Injective (integerIntervalPoint J (M := M)) := by
  intro i j h
  apply Fin.ext
  dsimp [integerIntervalPoint] at h
  omega

 theorem integerIntervalIndices_image (A : Finset ℤ) (J : ℤ) (M : ℕ)
    (hA : ∀ a ∈ A, J ≤ a ∧ a < J + M) :
    (integerIntervalIndices A J M).image (integerIntervalPoint J) = A := by
  ext a
  constructor
  · rintro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  · intro ha
    obtain ⟨hlo, hhi⟩ := hA a ha
    have hsub : 0 ≤ a - J := by omega
    have hcast : ((a - J).toNat : ℤ) = a - J := Int.toNat_of_nonneg hsub
    let i : Fin M := ⟨(a - J).toNat, by omega⟩
    have hi : integerIntervalPoint J i = a := by dsimp [integerIntervalPoint, i]; omega
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    change integerIntervalPoint J i ∈ A
    rwa [hi]

 theorem integerIntervalIndices_card (A : Finset ℤ) (J : ℤ) (M : ℕ)
    (hA : ∀ a ∈ A, J ≤ a ∧ a < J + M) :
    (integerIntervalIndices A J M).card = A.card := by
  have hh := congrArg Finset.card (integerIntervalIndices_image A J M hA)
  rw [Finset.card_image_of_injective _ (integerIntervalPoint_injective J M)] at hh
  exact hh

 theorem averagedCoordinates_image {ι κ α : Type*} (A : Finset ι) (f : ι → κ)
    (hf : Function.Injective f) (V : κ → α → ℂ) :
    averagedCoordinates (A.image f) V = averagedCoordinates A (fun x => V (f x)) := by
  funext x
  unfold averagedCoordinates
  rw [Finset.card_image_of_injective _ hf, Finset.sum_image]
  exact fun _ _ _ _ h => hf h

 theorem integerIntervalIndices_average (A : Finset ℤ) (J : ℤ) (M : ℕ)
    (hA : ∀ a ∈ A, J ≤ a ∧ a < J + M) {α : Type*} (V : ℤ → α → ℂ) :
    averagedCoordinates A V = averagedCoordinates (integerIntervalIndices A J M)
      (fun i => V (J + (i.val : ℤ))) := by
  funext x
  unfold averagedCoordinates
  rw [integerIntervalIndices_card A J M hA]
  congr 1
  symm
  apply Finset.sum_bij (fun i _ => integerIntervalPoint J i)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj hij
    exact integerIntervalPoint_injective J M hij
  · intro a ha
    have ha' : a ∈ (integerIntervalIndices A J M).image (integerIntervalPoint J) := by
      rwa [integerIntervalIndices_image A J M hA]
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ha'
    exact ⟨i, hi, he⟩
  · intro i hi
    rfl

 theorem restricted_integer_energy_budget (ls : PublishedAdditiveLargeSieve)
    {n m M Q : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (κ : ℕ → ℝ) (hκ : ∀ q ∈ Finset.univ.image p, 0 < κ q)
    (hκS : ∀ i, κ (p i) = (p i : ℝ) / (S i).card - 1)
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hcover : ∀ q, q.Prime → q ≤ Q → ∃ i, p i = q)
    (A : Finset ℤ) (hA : A.Nonempty) (J : ℤ)
    (hArange : ∀ a ∈ A, J ≤ a ∧ a < J + M)
    (ha : ∀ x ∈ A, ∀ i, (x : ZMod (p i)) ∈ S i)
    (e : Fin m ↪ Fin n) (K : ℕ)
    (hprod : ∀ T : Finset (Fin m), T.card ≤ K → (∏ i ∈ T, p (e i)) ≤ Q)
    (hsmall : ∀ T : Finset (Fin m), T.card ≤ K →
      (∑ q ∈ T.image (fun i => p (e i)), (q : ℝ)⁻¹) ≤ 1 / 16)
    (B : ℝ) (hB : 0 < B)
    (hP : (∑ q ∈ Finset.univ.image p, |Real.log (κ q)| / q) ≤ B / 16) :
    ((Q : ℝ) / 16 * Real.exp (-B)) *
      countingVectorNorm (lowModeVector K (averagedCoordinates A
        (fun x => tensorPointCoordinates (fun i => p (e i)) (fun i => S (e i))
          (fun i => (x : ZMod (p (e i))))))) ^ 2 ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  let I := integerIntervalIndices A J M
  have hcard : I.card = A.card := integerIntervalIndices_card A J M hArange
  have hI : I.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Finset.card_pos.mpr hA)
  have hh := restricted_lowMode_energy_budget ls p hc S hS κ hκ hκS hQ hM hcover I hI J
    (fun x hx i => ha _ (Finset.mem_filter.mp hx).2 i) e K hprod hsmall B hB hP
  rw [hcard] at hh
  have havg := integerIntervalIndices_average A J M hArange
    (fun x => tensorPointCoordinates (fun i => p (e i)) (fun i => S (e i))
      (fun i => (x : ZMod (p (e i)))))
  rw [← havg] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RoundedTailScale.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_rounded_tail_scale (β : ℝ) (hβ : 0 < β) (T₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∃ (X : ℕ) (T : ℝ), T₀ ≤ T ∧
      (X : ℝ) = Real.exp T ∧
      Real.log T ≤ (β + 1) * L + Real.log 1000 ∧
      Real.exp (β * L) ≤ T / 4 := by
  have hg := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith only [hβ] : 0 < β + 1))
  filter_upwards [hg.eventually (eventually_ge_atTop T₀), eventually_ge_atTop (4 : ℝ)]
    with L hlarge hL
  let v := (β + 1) * L
  have hv : 2 ≤ v := by dsimp [v]; nlinarith only [hL, hβ]
  obtain ⟨hX1, hX, _, hτlo, _, _, _, hlog⟩ :=
    character_rounded_endpoint_bounds 0 v 0 hv (by linarith only [hv])
  let X := characterRoundedEndpoint 0 v
  let T := characterEndpointFactor 0 * characterRoundedTau 0 v
  have hf : characterEndpointFactor 0 = 1000 := by norm_num [characterEndpointFactor]
  have hT : Real.exp v ≤ T := by
    dsimp only [T]
    rw [hf]
    nlinarith only [hτlo, Real.exp_pos v]
  refine ⟨X, T, hlarge.trans hT, hX, ?_, ?_⟩
  · rw [hX, Real.log_exp, hf] at hlog
    simpa only [T, hf] using hlog
  · have he : 4 ≤ Real.exp L := by linarith only [Real.add_one_le_exp L, hL]
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (β * L))
    have heq : Real.exp (β * L) * Real.exp L = Real.exp v := by
      rw [← Real.exp_add]
      congr 1
      dsimp [v]
      ring
    rw [heq] at hh
    linarith only [hh, hT]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SoftPrimeCellSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def smoothPrimeCenters (P : Finset ℕ) : Finset ℤ :=
  P.biUnion (fun p => {⌊Real.log (p : ℝ)⌋, ⌊Real.log (p : ℝ)⌋ + 1})

theorem logCellProfile_zero_off_centers (x : ℝ) (n : ℤ)
    (hn : n ∉ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ)) : logCellProfile (x - n) = 0 := by
  have hne : n ≠ ⌊x⌋ ∧ n ≠ ⌊x⌋ + 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hn
  apply logCellProfile_zero_outside
  by_cases hle : n ≤ ⌊x⌋
  · have hi : n + 1 ≤ ⌊x⌋ := by omega
    have hr : (n : ℝ) + 1 ≤ (⌊x⌋ : ℤ) := by exact_mod_cast hi
    exact (show (1 : ℝ) ≤ x - n by linarith [Int.floor_le x]).trans (le_abs_self _)
  · have hi : ⌊x⌋ + 2 ≤ n := by omega
    have hr : ((⌊x⌋ : ℤ) : ℝ) + 2 ≤ n := by exact_mod_cast hi
    exact (show (1 : ℝ) ≤ -(x - n) by linarith [Int.lt_floor_add_one x]).trans (neg_le_abs _)

theorem smoothPrimeCenters_partition (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) :
    (∑ n ∈ smoothPrimeCenters P, logCellProfile (Real.log p - n)) = 1 := by
  rw [← logCellProfile_partition_unity (Real.log p)]
  symm
  apply tsum_eq_sum
  intro n hn
  apply logCellProfile_zero_off_centers
  intro hm
  exact hn (Finset.mem_biUnion.mpr ⟨p, hp, hm⟩)


theorem smoothPrimeCell_exists (P : Finset ℕ) (ν f : ℕ → ℝ)
    (hν : ∀ p ∈ P, 0 ≤ ν p) (δ : ℝ)
    (hmean : δ * (∑ p ∈ P, ν p) < ∑ p ∈ P, ν p * f p) :
    ∃ n ∈ smoothPrimeCenters P,
      0 < ∑ p ∈ P, ν p * logCellProfile (Real.log p - n) ∧
      δ * (∑ p ∈ P, ν p * logCellProfile (Real.log p - n)) <
        ∑ p ∈ P, ν p * logCellProfile (Real.log p - n) * f p := by
  let mass := fun n : ℤ => ∑ p ∈ P, ν p * logCellProfile (Real.log p - n)
  let total := fun n : ℤ => ∑ p ∈ P, ν p * logCellProfile (Real.log p - n) * f p
  have hmass : (∑ n ∈ smoothPrimeCenters P, mass n) = ∑ p ∈ P, ν p := by
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.mul_sum, smoothPrimeCenters_partition P p hp, mul_one]
  have htotal : (∑ n ∈ smoothPrimeCenters P, total n) = ∑ p ∈ P, ν p * f p := by
    unfold total
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp_rw [mul_right_comm (ν p) _ (f p)]
    rw [← Finset.mul_sum, smoothPrimeCenters_partition P p hp, mul_one]
  have hex : ∃ n ∈ smoothPrimeCenters P, δ * mass n < total n := by
    by_contra! h
    have hh := Finset.sum_le_sum h
    rw [← Finset.mul_sum, hmass, htotal] at hh
    linarith
  obtain ⟨n, hn, hlt⟩ := hex
  refine ⟨n, hn, ?_, hlt⟩
  have hnon : 0 ≤ mass n := Finset.sum_nonneg fun p hp =>
    mul_nonneg (hν p hp) (logCellProfile_nonneg _)
  by_contra! hz
  have he : mass n = 0 := le_antisymm hz hnon
  have hpzero : ∀ p ∈ P, ν p * logCellProfile (Real.log p - n) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun p hp =>
      mul_nonneg (hν p hp) (logCellProfile_nonneg _))).mp he
  have htzero : total n = 0 := Finset.sum_eq_zero fun p hp => by rw [hpzero p hp, zero_mul]
  rw [he, htzero, mul_zero] at hlt
  exact lt_irrefl _ hlt


theorem smoothGiantPrior_exists_positive_mean (P : Finset ℕ) (f : ℕ → ℝ) (δ : ℝ)
    (hmean : δ * (∑ p ∈ P, (p : ℝ)⁻¹) < ∑ p ∈ P, (p : ℝ)⁻¹ * f p) :
    ∃ n ∈ smoothPrimeCenters P,
      0 < smoothGiantMass P logCellProfile n ∧
      δ < ∑ p : P, smoothGiantPrior P logCellProfile n p * f p := by
  obtain ⟨n, hn, hmass, htotal⟩ := smoothPrimeCell_exists P (fun p => (p : ℝ)⁻¹) f
    (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)) δ hmean
  have hm : (∑ p ∈ P, (p : ℝ)⁻¹ * logCellProfile (Real.log p - n)) =
      smoothGiantMass P logCellProfile n := by
    unfold smoothGiantMass
    apply Finset.sum_congr rfl
    intro p _
    rw [div_eq_mul_inv, mul_comm]
  rw [hm] at hmass htotal
  refine ⟨n, hn, hmass, ?_⟩
  have hs : (∑ p : P, smoothGiantPrior P logCellProfile n p * f p) =
      (smoothGiantMass P logCellProfile n)⁻¹ *
        ∑ p ∈ P, (p : ℝ)⁻¹ * logCellProfile (Real.log p - n) * f p := by
    simp only [smoothGiantPrior, smoothGiantLogNormalizer, Real.exp_neg,
      Real.exp_log hmass, div_eq_mul_inv]
    rw [Finset.mul_sum]
    have he := Finset.sum_coe_sort P (fun p : ℕ =>
      (smoothGiantMass P logCellProfile n)⁻¹ * (p : ℝ)⁻¹ * logCellProfile (Real.log p - n) * f p)
    convert he using 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring
  rw [hs]
  apply (mul_lt_mul_iff_of_pos_left hmass).mp
  rw [← mul_assoc, mul_inv_cancel₀ hmass.ne', one_mul]
  simpa only [mul_comm δ] using htotal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/LocalSmoothGiantSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def logCellFamilyWeight (C : Finset ℤ) (p : ℕ) : ℝ :=
  ∑ n ∈ C, logCellProfile (Real.log p - n)

theorem logCellFamilyWeight_nonneg (C : Finset ℤ) (p : ℕ) :
    0 ≤ logCellFamilyWeight C p :=
  Finset.sum_nonneg fun _ _ => logCellProfile_nonneg _

theorem smoothGiantPrior_real_mean (P : Finset ℕ) (G : ℝ) (f : ℕ → ℝ)
    (hpos : 0 < smoothGiantMass P logCellProfile G) :
    (∑ p : P, smoothGiantPrior P logCellProfile G p * f p) =
      (smoothGiantMass P logCellProfile G)⁻¹ *
        ∑ p ∈ P, (p : ℝ)⁻¹ * logCellProfile (Real.log p - G) * f p := by
  simp only [smoothGiantPrior, smoothGiantLogNormalizer, Real.exp_neg,
    Real.exp_log hpos, div_eq_mul_inv]
  rw [Finset.mul_sum]
  have he := Finset.sum_coe_sort P (fun p : ℕ =>
    (smoothGiantMass P logCellProfile G)⁻¹ * (p : ℝ)⁻¹ *
      logCellProfile (Real.log p - G) * f p)
  convert he using 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring

theorem local_smoothGiantPrior_exists_positive_mean
    (P : Finset ℕ) (C : Finset ℤ) (f : ℕ → ℝ) (δ : ℝ)
    (hmean : δ * (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p) <
      ∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p * f p) :
    ∃ n ∈ C, 0 < smoothGiantMass P logCellProfile n ∧
      δ < ∑ p : P, smoothGiantPrior P logCellProfile n p * f p := by
  let mass := fun n : ℤ => ∑ p ∈ P, (p : ℝ)⁻¹ * logCellProfile (Real.log p - n)
  let total := fun n : ℤ => ∑ p ∈ P, (p : ℝ)⁻¹ * logCellProfile (Real.log p - n) * f p
  have hm : (∑ n ∈ C, mass n) = ∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p := by
    dsimp only [mass, logCellFamilyWeight]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have ht : (∑ n ∈ C, total n) = ∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p * f p := by
    dsimp only [total, logCellFamilyWeight]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
  obtain ⟨n, hn, hlt⟩ : ∃ n ∈ C, δ * mass n < total n := by
    by_contra! h
    have hh := Finset.sum_le_sum h
    rw [← Finset.mul_sum, hm, ht] at hh
    exact (not_lt_of_ge hh) hmean
  have hnon : 0 ≤ mass n := Finset.sum_nonneg fun p _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (logCellProfile_nonneg _)
  have hpos : 0 < mass n := by
    by_contra! hz
    have he : mass n = 0 := le_antisymm hz hnon
    have hpzero : ∀ p ∈ P, (p : ℝ)⁻¹ * logCellProfile (Real.log p - n) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (logCellProfile_nonneg _))).mp he
    have htzero : total n = 0 := Finset.sum_eq_zero fun p hp => by rw [hpzero p hp, zero_mul]
    rw [he, htzero, mul_zero] at hlt
    exact lt_irrefl _ hlt
  have heq : mass n = smoothGiantMass P logCellProfile n := by
    dsimp only [mass, smoothGiantMass]
    apply Finset.sum_congr rfl
    intro p _
    rw [div_eq_mul_inv, mul_comm]
  rw [heq] at hpos hlt
  refine ⟨n, hn, hpos, ?_⟩
  rw [smoothGiantPrior_real_mean P n f hpos]
  apply (mul_lt_mul_iff_of_pos_left hpos).mp
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  simpa only [mul_comm δ] using hlt


theorem smoothGiant_full_cell_sums (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (G : ℝ) (hsub : smoothGiantPrimeRange G ⊆ P) (f : ℕ → ℝ) :
    smoothGiantMass P logCellProfile G =
      smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
    (∑ p ∈ P, (p : ℝ)⁻¹ * logCellProfile (Real.log p - G) * f p) =
      ∑ p ∈ smoothGiantPrimeRange G,
        (p : ℝ)⁻¹ * logCellProfile (Real.log p - G) * f p := by
  have hz (p : ℕ) (hp : p ∈ P) (hn : p ∉ smoothGiantPrimeRange G) :
      logCellProfile (Real.log p - G) = 0 := by
    by_contra h
    exact hn (smoothGiant_prime_support logCellProfile G logCellProfile_zero_outside p (hP p hp) h)
  constructor
  · unfold smoothGiantMass
    exact (Finset.sum_subset hsub fun p hp hn => by rw [hz p hp hn, zero_div]).symm
  · exact (Finset.sum_subset hsub fun p hp hn => by rw [hz p hp hn, mul_zero, zero_mul]).symm


theorem complete_smoothGiantPrior_exists_positive_mean
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (C : Finset ℤ)
    (hsub : ∀ n ∈ C, smoothGiantPrimeRange n ⊆ P) (f : ℕ → ℝ) (δ : ℝ)
    (hmean : δ * (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p) <
      ∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight C p * f p) :
    ∃ n ∈ C, 0 < smoothGiantMass (smoothGiantPrimeRange n) logCellProfile n ∧
      δ < ∑ p : smoothGiantPrimeRange n,
        smoothGiantPrior (smoothGiantPrimeRange n) logCellProfile n p * f p := by
  obtain ⟨n, hn, hpos, hlt⟩ := local_smoothGiantPrior_exists_positive_mean P C f δ hmean
  obtain ⟨hm, ht⟩ := smoothGiant_full_cell_sums P hP n (hsub n hn) f
  refine ⟨n, hn, by rwa [← hm], ?_⟩
  rw [smoothGiantPrior_real_mean P n f hpos, hm, ht] at hlt
  rwa [smoothGiantPrior_real_mean _ n f (by rwa [← hm])]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/LogCellFamilyWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def logBlockCenters (lo hi : ℝ) : Finset ℤ :=
  Finset.Icc (⌊lo⌋ - 1) (⌈hi⌉ + 1)

theorem logBlockCenters_bounds (lo hi : ℝ) {n : ℤ} (hn : n ∈ logBlockCenters lo hi) :
    lo - 2 ≤ n ∧ (n : ℝ) ≤ hi + 2 := by
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  have hl : ((⌊lo⌋ : ℤ) : ℝ) - 1 ≤ n := by exact_mod_cast hnlo
  have hh : (n : ℝ) ≤ ((⌈hi⌉ : ℤ) : ℝ) + 1 := by exact_mod_cast hnhi
  constructor <;> linarith [Int.lt_floor_add_one lo, Int.ceil_lt_add_one hi]

theorem logCellFamilyWeight_le_one (C : Finset ℤ) (p : ℕ) :
    logCellFamilyWeight C p ≤ 1 := by
  let D : Finset ℤ := {⌊Real.log p⌋, ⌊Real.log p⌋ + 1}
  have hs : logCellFamilyWeight C p =
      ∑ n ∈ C ∩ D, logCellProfile (Real.log p - n) := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro n hn hnot
    apply logCellProfile_zero_off_centers
    intro hm
    exact hnot (Finset.mem_inter.mpr ⟨hn, hm⟩)
  rw [hs]
  have hh : (∑ n ∈ C ∩ D, logCellProfile (Real.log p - n)) ≤
      ∑ n ∈ D, logCellProfile (Real.log p - n) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun n _ _ => logCellProfile_nonneg _)
  apply hh.trans_eq
  rw [← logCellProfile_partition_unity (Real.log p)]
  symm
  exact tsum_eq_sum fun n hn => logCellProfile_zero_off_centers (Real.log p) n hn

theorem logBlockCenters_partition (lo hi : ℝ) (p : ℕ)
    (hlo : lo ≤ Real.log p) (hhi : Real.log p ≤ hi) :
    logCellFamilyWeight (logBlockCenters lo hi) p = 1 := by
  rw [logCellFamilyWeight, ← logCellProfile_partition_unity (Real.log p)]
  symm
  apply tsum_eq_sum
  intro n hn
  apply logCellProfile_zero_off_centers
  intro hmem
  apply hn
  apply Finset.mem_Icc.mpr
  have hf : ⌊lo⌋ ≤ ⌊Real.log p⌋ := Int.floor_mono hlo
  have hc : ⌊Real.log p⌋ ≤ ⌈hi⌉ :=
    (Int.floor_le_floor hhi).trans (Int.floor_le_ceil hi)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> omega

theorem logBlockCenters_weight_zero (lo hi : ℝ) (p : ℕ)
    (hout : Real.log p < lo - 3 ∨ hi + 3 < Real.log p) :
    logCellFamilyWeight (logBlockCenters lo hi) p = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hl, hh⟩ := logBlockCenters_bounds lo hi hn
  apply logCellProfile_zero_outside
  rcases hout with hout | hout
  · exact (show 1 ≤ - (Real.log p - n) by linarith).trans (neg_le_abs _)
  · exact (show 1 ≤ Real.log p - n by linarith).trans (le_abs_self _)

theorem logBlockCenters_full_cells (lo hi : ℝ) :
    ∀ n ∈ logBlockCenters lo hi,
      smoothGiantPrimeRange n ⊆ smoothGiantPrimeRange (hi + 2) := by
  intro n hn p hp
  obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1, hpU⟩ := Finset.mem_Icc.mp hpI
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hp1, hpU.trans ?_⟩, hprime⟩
  exact Nat.ceil_mono (Real.exp_le_exp.mpr (by linarith [(logBlockCenters_bounds lo hi hn).2]))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeFamilyEnumeration.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def primeFamilyEnumeration (P : Finset ℕ) (i : Fin P.card) : ℕ :=
  ((P.equivFin).symm i).val

 theorem primeFamilyEnumeration_mem (P : Finset ℕ) (i : Fin P.card) :
    primeFamilyEnumeration P i ∈ P := ((P.equivFin).symm i).property

 theorem primeFamilyEnumeration_injective (P : Finset ℕ) :
    Function.Injective (primeFamilyEnumeration P) := by
  intro i j hij
  apply (P.equivFin.symm).injective
  exact Subtype.ext hij

 theorem primeFamilyEnumeration_surjective (P : Finset ℕ) (q : ℕ) (hq : q ∈ P) :
    ∃ i, primeFamilyEnumeration P i = q := by
  refine ⟨P.equivFin ⟨q, hq⟩, ?_⟩
  simp [primeFamilyEnumeration]

 theorem primeFamilyEnumeration_image (P : Finset ℕ) :
    Finset.univ.image (primeFamilyEnumeration P) = P := by
  ext q
  constructor
  · rintro hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact primeFamilyEnumeration_mem P i
  · intro hq
    obtain ⟨i, hi⟩ := primeFamilyEnumeration_surjective P q hq
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩

 theorem primeFamilyEnumeration_sum (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i, f (primeFamilyEnumeration P i)) = ∑ q ∈ P, f q := by
  calc
    _ = ∑ q ∈ Finset.univ.image (primeFamilyEnumeration P), f q := by
      rw [Finset.sum_image]
      exact fun i _ j _ hij => primeFamilyEnumeration_injective P hij
    _ = _ := by rw [primeFamilyEnumeration_image P]

theorem primeFamilyEnumeration_prod (P : Finset ℕ) :
    (∏ i, primeFamilyEnumeration P i) = ∏ q ∈ P, q := by
  calc
    _ = ∏ q ∈ Finset.univ.image (primeFamilyEnumeration P), q := by
      rw [Finset.prod_image]
      exact fun i _ j _ hij => primeFamilyEnumeration_injective P hij
    _ = _ := by rw [primeFamilyEnumeration_image P]

 theorem primeFamilyEnumeration_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Pairwise (fun i j => (primeFamilyEnumeration P i).Coprime (primeFamilyEnumeration P j)) := by
  intro i j hij
  exact (Nat.coprime_primes (hP _ (primeFamilyEnumeration_mem P i))
    (hP _ (primeFamilyEnumeration_mem P j))).mpr
      (fun h => hij (primeFamilyEnumeration_injective P h))

noncomputable def primeSubfamilyEmbedding (P Q : Finset ℕ) (hQP : Q ⊆ P) :
    Fin Q.card ↪ Fin P.card where
  toFun i := P.equivFin ⟨primeFamilyEnumeration Q i, hQP (primeFamilyEnumeration_mem Q i)⟩
  inj' := by
    intro i j h
    have hh := (P.equivFin).injective h
    have hn : primeFamilyEnumeration Q i = primeFamilyEnumeration Q j :=
      congrArg (fun x : P => x.val) hh
    exact primeFamilyEnumeration_injective Q hn

 theorem primeFamilyEnumeration_subfamily (P Q : Finset ℕ) (hQP : Q ⊆ P) (i : Fin Q.card) :
    primeFamilyEnumeration P (primeSubfamilyEmbedding P Q hQP i) = primeFamilyEnumeration Q i := by
  simp [primeFamilyEnumeration, primeSubfamilyEmbedding]

noncomputable def finitePrimeFamilyEmbedding {m : ℕ} (P : Finset ℕ)
    (p : Fin m → ℕ) (hinj : Function.Injective p) (hmem : ∀ i, p i ∈ P) :
    Fin m ↪ Fin P.card where
  toFun i := P.equivFin ⟨p i, hmem i⟩
  inj' := by
    intro i j hij
    apply hinj
    exact congrArg (fun x : P => x.val) ((P.equivFin).injective hij)

theorem primeFamilyEnumeration_embedding {m : ℕ} (P : Finset ℕ)
    (p : Fin m → ℕ) (hinj : Function.Injective p) (hmem : ∀ i, p i ∈ P) (i : Fin m) :
    primeFamilyEnumeration P (finitePrimeFamilyEmbedding P p hinj hmem i) = p i := by
  change ((P.equivFin).symm (P.equivFin ⟨p i, hmem i⟩)).val = p i
  simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailPairDeletion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

 theorem pair_sum_filter_error (A B : Finset ℕ) (lo : ℕ) (W : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hW : ∀ a ∈ A, ∀ b ∈ B, W (a + b) ≤ M) :
    (∑ a ∈ A, ∑ b ∈ B, W (a + b)) ≤
      (∑ a ∈ A.filter (fun a => lo < a), ∑ b ∈ B.filter (fun b => lo < b), W (a + b)) +
      M * (((A.filter (fun a => a ≤ lo)).card : ℝ) * B.card +
        (A.card : ℝ) * (B.filter (fun b => b ≤ lo)).card) := by
  have hp (a) (ha : a ∈ A) (b) (hb : b ∈ B) :
      W (a + b) ≤ (if lo < a then if lo < b then W (a + b) else 0 else 0) +
        (if a ≤ lo then M else 0) + (if b ≤ lo then M else 0) := by
    by_cases hla : lo < a <;> by_cases hlb : lo < b
    · simp only [hla, hlb, ite_true, Nat.not_le.mpr hla, Nat.not_le.mpr hlb, ite_false, add_zero]
      exact le_rfl
    · simp only [hla, hlb, ite_true, ite_false, Nat.not_le.mpr hla,
        Nat.le_of_not_lt hlb, zero_add]
      exact hW a ha b hb
    · simp only [hla, hlb, ite_true, ite_false, Nat.le_of_not_lt hla,
        Nat.not_le.mpr hlb, zero_add, add_zero]
      exact hW a ha b hb
    · simp only [hla, hlb, ite_true, ite_false, Nat.le_of_not_lt hla,
        Nat.le_of_not_lt hlb, zero_add]
      exact (hW a ha b hb).trans (by linarith)
  have hh := Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hp a ha b hb))
  have hg : (∑ a ∈ A, ∑ b ∈ B,
      if lo < a then if lo < b then W (a + b) else 0 else 0) =
      ∑ a ∈ A.filter (fun a => lo < a), ∑ b ∈ B.filter (fun b => lo < b), W (a + b) := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter]
  have hA : (∑ a ∈ A, ∑ _b ∈ B, if a ≤ lo then M else 0) =
      ((A.filter (fun a => a ≤ lo)).card : ℝ) * B.card * M := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← Finset.sum_filter]
    simp
    ring
  have hB : (∑ _a ∈ A, ∑ b ∈ B, if b ≤ lo then M else 0) =
      (A.card : ℝ) * (B.filter (fun b => b ≤ lo)).card * M := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  simp only [Finset.sum_add_distrib] at hh
  rw [hg, hA, hB] at hh
  convert hh using 1
  ring

 theorem prefix_pair_sum_le_tail (A B : Set ℕ) (lo X : ℕ) (hlo : lo ≤ X)
    (W : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hW : ∀ n, W n ≤ M) :
    (∑ a ∈ summandPrefix A X, ∑ b ∈ summandPrefix B X, W (a + b)) ≤
      (∑ a ∈ summandTail A lo X, ∑ b ∈ summandTail B lo X, W (a + b)) +
      M * (((summandPrefix A lo).card : ℝ) * (summandPrefix B X).card +
        ((summandPrefix A X).card : ℝ) * (summandPrefix B lo).card) := by
  have ht (T : Set ℕ) : (summandPrefix T X).filter (fun a => lo < a) = summandTail T lo X := by
    ext a
    simp only [Finset.mem_filter, mem_summandPrefix, mem_summandTail]
    tauto
  have hs (T : Set ℕ) : (summandPrefix T X).filter (fun a => a ≤ lo) = summandPrefix T lo := by
    ext a
    simp only [Finset.mem_filter, mem_summandPrefix]
    constructor
    · rintro ⟨⟨ha, _⟩, hh⟩; exact ⟨ha, hh⟩
    · rintro ⟨ha, hh⟩; exact ⟨⟨ha, hh.trans hlo⟩, hh⟩
  simpa only [ht, hs] using pair_sum_filter_error (summandPrefix A X) (summandPrefix B X)
    lo W M hM (fun a _ b _ => hW (a + b))

end Ostmann

end OAI

end
