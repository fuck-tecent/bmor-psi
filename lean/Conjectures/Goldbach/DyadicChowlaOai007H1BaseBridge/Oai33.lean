import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai21
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai23
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai29
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai31
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai32

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai33: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsPaddingDeletionComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma uniformFiniteLaw_sum_error {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι] (μ : FiniteLaw β)
    (f : ι → α → ℝ) (g : ι → β → ℝ) (ε : ι → ℝ)
    (h : ∀ i, |uniformAverage (f i) - μ.average (g i)| ≤ ε i) :
    |uniformAverage (fun x => ∑ i, f i x) - μ.average (fun y => ∑ i, g i y)| ≤ ∑ i, ε i := by
  rw [uniformAverage_sum, μ.average_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => h i))

theorem BravermanDepth22Input.eventually_padding_atom_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ retainedPrimeDivisors data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      ∀ (eligible : ℕ → Prop) (K : ℝ) (site : ℤ) (a N : ℕ),
      Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N =>
          paddingRejectionAtom data.Q S D eligible L K q ((a + x.val : ℤ) + site)) -
        (data.residueLaw B hB).average (fun x =>
          paddingRejectionAtom data.Q S D eligible L K q (data.residueOrigin x + site))| ≤
            2 * Real.exp (-(L ^ 9)) := by
  obtain ⟨A₁, hA₁, hd⟩ := hBr.eventually_degree_cost_comparison
  obtain ⟨A₂, hA₂, hs⟩ := hBr.eventually_density_cost_comparison
  refine ⟨A₁ + A₂, by omega, ?_⟩
  filter_upwards [hd, hs, eventually_ge_atTop (1 : ℝ)] with L hd hs hL
  intro h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD eligible K site a N hN
  have hN₁ : Real.exp (L ^ A₁ / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_right A₁ A₂)) (by norm_num))).trans hN
  have hN₂ : Real.exp (L ^ A₂ / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_left A₂ A₁)) (by norm_num))).trans hN
  by_cases he : eligible q
  · let H := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S n *
        if (q : ℤ) ∣ n ∧ 400 * Real.log L < (actualPaddingDegree data.Q n : ℝ) then 1 else 0
    let G := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S n *
        if (q : ℤ) ∣ n ∧ actualPaddingDegreeCut data.Q L n ∧
          K / L < paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex data.Q) n
          then 1 else 0
    have hlog : 0 ≤ 400 * Real.log L := mul_nonneg (by norm_num) (Real.log_nonneg hL)
    have hH := hd h J M B data hB hpool hBL S data.Q hS subset_union_right hSL
      q hq hqdegree (400 * Real.log L) hlog le_rfl site a N hN₁
    have hG := hs h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD eligible K site a N hN₂
    have hsplit (n : ℤ) : paddingRejectionAtom data.Q S D eligible L K q n = H n + G n := by
      simp only [paddingRejectionAtom, he, ite_true, padding_rejection_failure_split, mul_add, H, G]
    simp_rw [hsplit]
    have hu : uniformAverage (fun x : Fin N => H ((a + x.val : ℤ) + site) +
        G ((a + x.val : ℤ) + site)) =
        uniformAverage (fun x : Fin N => H ((a + x.val : ℤ) + site)) +
        uniformAverage (fun x : Fin N => G ((a + x.val : ℤ) + site)) := by
      simp only [uniformAverage, sum_add_distrib, add_div]
    rw [hu, (data.residueLaw B hB).average_add]
    calc
      _ = |(uniformAverage (fun x : Fin N => H ((a + x.val : ℤ) + site)) -
          (data.residueLaw B hB).average (fun x => H (data.residueOrigin x + site))) +
          (uniformAverage (fun x : Fin N => G ((a + x.val : ℤ) + site)) -
          (data.residueLaw B hB).average (fun x => G (data.residueOrigin x + site)))| := by
            congr 1
            ring
      _ ≤ _ := (abs_add_le _ _).trans (show _ ≤ 2 * Real.exp (-(L ^ 9)) by linarith [hH, hG])
  · simp only [paddingRejectionAtom, he, ite_false, uniformAverage, sum_const_zero,
      zero_div, (data.residueLaw B hB).average_const, sub_self, abs_zero]
    positivity

theorem BravermanDepth22Input.eventually_padding_mass_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ D, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η c K : ℝ) (site : ℤ) (a N : ℕ),
      Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => positivePrimeWeight S n * paddingRejectedMass data.Q D bins η c L K n
      |uniformAverage (fun x : Fin N => F ((a + x.val : ℤ) + site)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x + site))| ≤
          2 * bins.card * D.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_padding_atom_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL S hS hSL D hD hdegree bins η c K site a N hN
  dsimp only
  simp_rw [padding_rejection_bin_identity]
  have he (j : bins) :
      |uniformAverage (fun x : Fin N => ∑ q : D,
          paddingRejectionAtom data.Q S D (actualPaddingBin η c j.val) L K q.val
            ((a + x.val : ℤ) + site)) -
        (data.residueLaw B hB).average (fun x => ∑ q : D,
          paddingRejectionAtom data.Q S D (actualPaddingBin η c j.val) L K q.val
            (data.residueOrigin x + site))| ≤ D.card * (2 * Real.exp (-(L ^ 9))) := by
    simpa only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] using
      uniformFiniteLaw_sum_error (data.residueLaw B hB)
        (fun (q : D) (x : Fin N) => paddingRejectionAtom data.Q S D (actualPaddingBin η c j.val)
          L K q.val ((a + x.val : ℤ) + site))
        (fun (q : D) x => paddingRejectionAtom data.Q S D (actualPaddingBin η c j.val)
          L K q.val (data.residueOrigin x + site)) (fun _ => 2 * Real.exp (-(L ^ 9)))
        (fun q => hb h J M B data hB hpool hBL S hS hSL q.val (hD q.property)
          (hdegree q.val q.property) D hD (actualPaddingBin η c j.val) K site a N hN)
  simp_rw [← sum_coe_sort D, ← sum_coe_sort bins]
  have ht := uniformFiniteLaw_sum_error (data.residueLaw B hB)
    (fun (j : bins) (x : Fin N) => ∑ q : D,
      paddingRejectionAtom data.Q S D (actualPaddingBin η c j.val) L K q.val ((a + x.val : ℤ) + site))
    (fun (j : bins) x => ∑ q : D,
      paddingRejectionAtom data.Q S D (actualPaddingBin η c j.val) L K q.val (data.residueOrigin x + site))
    (fun _ => D.card * (2 * Real.exp (-(L ^ 9)))) he
  convert ht using 1
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem BravermanDepth22Input.eventually_integer_padding_deletion
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ (A : ℕ) (C : ℝ), 1000 ≤ A ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ D, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η c K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => positivePrimeWeight S ((a + x.val : ℤ) + site) *
        paddingRejectedMass data.Q D bins η c L K ((a + x.val : ℤ) + site)) /
          paddingTiltNormalizer data.Q ≤
        positivePrimeNormalizer S * (C / K + L ^ (-100 : ℝ)) +
          (2 * bins.card * D.card * Real.exp (-(L ^ 9))) / paddingTiltNormalizer data.Q := by
  obtain ⟨A, hA, hc⟩ := hBr.eventually_padding_mass_comparison
  obtain ⟨C, hC, hp⟩ := hP.eventually_positive_padding_cut_cost E
  refine ⟨A, C, hA, hC, ?_⟩
  filter_upwards [hc, hp] with L hc hp
  intro h J M B data hQ hB hpool hBL S hSP hSL D hD hdegree bins η c K hη hηone hK site a N hN
  have hcomp := hc h J M B data hB hpool hBL S (hSP.trans subset_union_left) hSL
    D hD hdegree bins η c K site a N hN
  have hmodel := hp η c K h J M B data hQ hB site bins hη hηone hK D hD S hSP
  have hdiff := (le_abs_self _).trans hcomp
  dsimp only at hdiff
  calc
    _ ≤ ((data.residueLaw B hB).average (fun x =>
          positivePrimeWeight S (data.residueOrigin x + site) *
            paddingRejectedMass data.Q D bins η c L K (data.residueOrigin x + site)) +
          2 * bins.card * D.card * Real.exp (-(L ^ 9))) / paddingTiltNormalizer data.Q :=
      div_le_div_of_nonneg_right (by linarith) (paddingTiltNormalizer_pos data.Q).le
    _ = _ := add_div _ _ _
    _ ≤ _ := by linarith

end TwoPointCorrelations
end MBoundsPaddingDeletionComparison

section MBoundsSymmetricEdgeTesting
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem symmetric_kernel_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (v : EuclideanSpace ℂ V) (hv : ∀ i, star (v i) = v i) :
    inner ℂ v (matrixOperator (fun i j => ((a i j + a j i : ℝ) : ℂ)) v) =
      2 * ∑ i, ∑ j, (a i j : ℂ) * v i * v j := by
  change (∑ i, (∑ j, ((a i j + a j i : ℝ) : ℂ) * v j) * star (v i)) = _
  have hf : (∑ i, ∑ j, (a i j : ℂ) * v j * v i) =
      ∑ i, ∑ j, (a i j : ℂ) * v i * v j := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hr : (∑ i, ∑ j, (a j i : ℂ) * v j * v i) =
      ∑ i, ∑ j, (a i j : ℂ) * v i * v j := by
    rw [sum_comm]
  calc
    _ = (∑ i, ∑ j, (a i j : ℂ) * v j * v i) +
        (∑ i, ∑ j, (a j i : ℂ) * v j * v i) := by
      simp only [hv, Complex.ofReal_add, add_mul, sum_add_distrib, sum_mul]
    _ = _ := by rw [hf, hr]; ring

lemma maskedIntegerEdgeMatrix_directed {V : Type*} [Fintype V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : V → V → Prop) (hgate : ∀ i j, gate i j ↔ gate j i) (i j : V) :
    maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate i j =
      ((if gate i j then ∑ q ∈ Q, directedIntegerEdge Q u eligible g center L K extra h d q
        (site i) (site j) else 0) +
       (if gate j i then ∑ q ∈ Q, directedIntegerEdge Q u eligible g center L K extra h d q
        (site j) (site i) else 0) : ℝ) := by
  simp only [maskedIntegerEdgeMatrix, maskMatrix, integerEdgeMatrix,
    hgate i j, sum_add_distrib]
  split_ifs <;> simp

theorem maskedIntegerEdgeMatrix_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : V → V → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, star (v i) = v i) :
    inner ℂ v (matrixOperator
      (maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate) v) =
      2 * ∑ i, ∑ j,
        ((if gate i j then ∑ q ∈ Q, directedIntegerEdge Q u eligible g center L K extra h d q
          (site i) (site j) else 0) : ℝ) * v i * v j := by
  have hm : maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate =
      fun i j => (((if gate i j then ∑ q ∈ Q,
          directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j) else 0) +
        (if gate j i then ∑ q ∈ Q,
          directedIntegerEdge Q u eligible g center L K extra h d q (site j) (site i) else 0) : ℝ) : ℂ) := by
    funext i j
    exact maskedIntegerEdgeMatrix_directed site Q u eligible g center L K extra h d gate hgate i j
  rw [hm]
  exact symmetric_kernel_quadratic _ v hv

end TwoPointCorrelations
end MBoundsSymmetricEdgeTesting

section MBoundsLiouvilleQuadraticIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem maskedLiouville_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop) (h d : ℕ)
    (gate : V → V → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (hg : ∀ z, g z ≠ 0) :
    let v := WithLp.toLp 2 (fun i => retainedLiouvilleScalar g keep (site i))
    inner ℂ v (matrixOperator
      (maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate) v) =
      (2 * (L : ℂ)) * ∑ i, ∑ j, if gate i j then
        ∑ q ∈ Q, retainedLiouvilleEdge Q u eligible g center L K extra keep h d q (site i) (site j)
      else 0 := by
  dsimp only
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 (fun i => retainedLiouvilleScalar g keep (site i))
  have hv (i : V) : star (v i) = v i := retainedLiouvilleScalar_star g keep (site i)
  have hterm (i j : V) :
      ((if gate i j then ∑ q ∈ Q,
        directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)
        else 0) : ℝ) * v i * v j =
        (L : ℂ) * (if gate i j then ∑ q ∈ Q,
          retainedLiouvilleEdge Q u eligible g center L K extra keep h d q (site i) (site j)
          else 0) := by
    by_cases hij : gate i j
    · simp only [ite_eq_left hij, Complex.ofReal_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro q _
      have ht := retainedLiouvilleEdge_test Q u eligible g center L K extra keep h d q
        (site i) (site j) hg
      rw [retainedLiouvilleScalar_star] at ht
      calc
        _ = retainedLiouvilleScalar g keep (site i) *
            (directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j) : ℂ) *
            retainedLiouvilleScalar g keep (site j) := by dsimp [v]; ring
        _ = _ := ht
    · simp [hij]
  rw [maskedIntegerEdgeMatrix_quadratic site Q u eligible g center L K extra h d gate hgate v hv]
  simp_rw [hterm]
  simp only [← mul_sum, mul_assoc]

end TwoPointCorrelations
end MBoundsLiouvilleQuadraticIdentity

section MBoundsPrimeLiouvilleQuadratic
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem prime_graph_liouville_quadratic {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (keep : ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hg : ∀ z, g z ≠ 0) :
    let v := WithLp.toLp 2 (fun i => retainedLiouvilleScalar g keep (site i))
    inner ℂ v ((∑ d, primeFamilyGraphOperator (fun j (p : P j) => p.val)
      (fun _ _ => 0) site Q u eligible g L K extra h gate d) v) =
      (2 * (L : ℂ)) * ∑ d : (j : Fin J) → P j, ∑ i, ∑ j,
        if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
          retainedLiouvilleEdge Q u (eligible (∏ k, (d k).val)) g
            (centeredTuple (∏ k, (d k).val).primeFactors) L K
            (extra (∏ k, (d k).val)) keep h (∏ k, (d k).val) q (site i) (site j)
        else 0 := by
  dsimp only
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 (fun i => retainedLiouvilleScalar g keep (site i))
  have hd (d : (j : Fin J) → P j) :
      inner ℂ v (primeFamilyGraphOperator (fun j (p : P j) => p.val)
        (fun _ _ => 0) site Q u eligible g L K extra h gate d v) =
        (2 * (L : ℂ)) * ∑ i, ∑ j,
          if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
            retainedLiouvilleEdge Q u (eligible (∏ k, (d k).val)) g
              (centeredTuple (∏ k, (d k).val).primeFactors) L K
              (extra (∏ k, (d k).val)) keep h (∏ k, (d k).val) q (site i) (site j)
          else 0 := by
    have hc : familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d =
        centeredTuple (∏ j, (d j).val).primeFactors := by
      funext n
      exact familyCenter_zero_eq_centeredTuple _ (fun j p => hprime j _ p.property)
        d (selectedPrimeValues_injective d hdisjoint) n
    unfold primeFamilyGraphOperator
    rw [hc]
    exact maskedLiouville_quadratic site Q u _ g _ L K _ keep h _ _ (hgate _) hg
  change inner ℂ v ((∑ d, primeFamilyGraphOperator (fun j (p : P j) => p.val)
    (fun _ _ => 0) site Q u eligible g L K extra h gate d) v) = _
  have hsum : ∀ s : Finset ((j : Fin J) → P j),
      (∑ d ∈ s, primeFamilyGraphOperator (fun j (p : P j) => p.val)
        (fun _ _ => 0) site Q u eligible g L K extra h gate d) v =
      ∑ d ∈ s, primeFamilyGraphOperator (fun j (p : P j) => p.val)
        (fun _ _ => 0) site Q u eligible g L K extra h gate d v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => simp [ih]
  rw [hsum univ, inner_sum]
  simp_rw [hd]
  rw [mul_sum]

end TwoPointCorrelations
end MBoundsPrimeLiouvilleQuadratic

section MBoundsVariableWindowComparison
namespace TwoPointCorrelations

open Finset

lemma finite_interval_family_error {ι β : Type*} [Fintype β]
    (I : Finset ι) (μ : FiniteLaw β) (a N : ι → ℕ)
    (f : ι → ℤ → ℝ) (g : ι → β → ℝ) (ε : ι → ℝ)
    (h : ∀ i ∈ I, |uniformAverage (fun x : Fin (N i) => f i (a i + x.val)) -
      μ.average (g i)| ≤ ε i) :
    |(∑ i ∈ I, uniformAverage (fun x : Fin (N i) => f i (a i + x.val))) -
      μ.average (fun x => ∑ i ∈ I, g i x)| ≤ ∑ i ∈ I, ε i := by
  rw [μ.average_finset_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

lemma finset_sum_error {ι : Type*} (I : Finset ι) (f g ε : ι → ℝ)
    (h : ∀ i ∈ I, |f i - g i| ≤ ε i) :
    |(∑ i ∈ I, f i) - ∑ i ∈ I, g i| ≤ ∑ i ∈ I, ε i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

end TwoPointCorrelations
end MBoundsVariableWindowComparison

section MWalksBlockTesting
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma norm_inner_operator_le {V : Type*} [Fintype V]
    (T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (v : EuclideanSpace ℂ V) :
    ‖inner ℂ v (T v)‖ ≤ ‖T‖ * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

theorem FiniteLaw.average_operator_test {Ω V : Type*} [Fintype Ω] [Fintype V]
    (μ : FiniteLaw Ω) (T : Ω → EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v : Ω → EuclideanSpace ℂ V) (B D Z δ : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hv : μ.average (fun x => ‖v x‖ ^ 2) ≤ Z)
    (hbad : μ.probability (fun x => B < ‖T x‖) ≤ δ)
    (hbound : ∀ x, B < ‖T x‖ → ‖inner ℂ (v x) (T x (v x))‖ ≤ D) :
    μ.average (fun x => ‖inner ℂ (v x) (T x (v x))‖) ≤ B * Z + D * δ := by
  have hp (x : Ω) : ‖inner ℂ (v x) (T x (v x))‖ ≤
      B * ‖v x‖ ^ 2 + D * (if B < ‖T x‖ then 1 else 0) := by
    by_cases hx : B < ‖T x‖
    · rw [ite_eq_left hx, mul_one]
      exact (hbound x hx).trans (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg _)))
    · rw [ite_eq_right hx, mul_zero, add_zero]
      exact (norm_inner_operator_le (T x) (v x)).trans
        (mul_le_mul_of_nonneg_right (le_of_not_gt hx) (sq_nonneg _))
  calc
    _ ≤ μ.average (fun x => B * ‖v x‖ ^ 2 + D * (if B < ‖T x‖ then 1 else 0)) :=
      μ.average_mono hp
    _ = B * μ.average (fun x => ‖v x‖ ^ 2) +
        D * μ.probability (fun x => B < ‖T x‖) := by
      simp only [FiniteLaw.average, FiniteLaw.probability, mul_add, sum_add_distrib]
      congr 1 <;> rw [mul_sum] <;> apply sum_congr rfl <;> intro x _ <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hv hB)
      (mul_le_mul_of_nonneg_left hbad hD)

noncomputable def paddingTestVector {V : Type*} (Q : Finset ℕ) (L : ℝ)
    (site : V → ℤ) (f : ℤ → ℂ) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 (fun i => if actualPaddingDegreeCut Q L (site i) then
    (actualPaddingVertex Q (site i) : ℂ) * f (site i) else 0)

lemma paddingTestVector_norm_sq_le {V : Type*} [Fintype V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖paddingTestVector Q L site f‖ ^ 2 ≤
      ∑ i, (actualPaddingVertex Q (site i)) ^ 2 *
        (if actualPaddingDegreeCut Q L (site i) then 1 else 0) := by
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_le_sum
  intro i _
  by_cases hi : actualPaddingDegreeCut Q L (site i)
  · simp only [paddingTestVector, WithLp.ofLp_toLp, ite_eq_left hi, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (actualPaddingVertex_pos Q _), mul_one]
    apply pow_le_pow_left₀
      (mul_nonneg (actualPaddingVertex_pos Q (site i)).le (norm_nonneg _)) _ 2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hf (site i)) (actualPaddingVertex_pos Q (site i)).le
  · simp [paddingTestVector, hi]

theorem BravermanDepth22Input.eventually_padding_test_norm
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ {V : Type*} [Fintype V] (site : V → ℤ) (f : ℤ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => ‖paddingTestVector Q L
        (fun i => ((a + x.val : ℕ) : ℤ) + site i) f‖ ^ 2) ≤
        2 * Fintype.card V * paddingTiltNormalizer Q := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_actual_padding_weight_sum
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro Q hQ hupper V _ site f hf a N hN
  classical
  calc
    _ ≤ uniformAverage (fun x : Fin N => ∑ i : V,
        (actualPaddingVertex Q (((a + x.val : ℕ) : ℤ) + site i)) ^ 2 *
          if actualPaddingDegreeCut Q L (((a + x.val : ℕ) : ℤ) + site i) then 1 else 0) := by
      unfold uniformAverage
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun x _ => paddingTestVector_norm_sq_le Q L _ f hf)
    _ = ∑ i : V, uniformAverage (fun x : Fin N =>
        (actualPaddingVertex Q (((a + x.val : ℕ) : ℤ) + site i)) ^ 2 *
          if actualPaddingDegreeCut Q L (((a + x.val : ℕ) : ℤ) + site i) then 1 else 0) := by
      unfold uniformAverage
      rw [sum_comm, sum_div]
    _ ≤ _ := by simpa only [card_univ] using hb Q hQ hupper univ site a N hN

theorem BravermanDepth22Input.eventually_padding_test_progression_norm
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ {V : Type*} [Fintype V] (site : V → ℤ) (f : ℤ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ a l N : ℕ, 0 < l → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => ‖paddingTestVector Q L
        (fun i => ((a + l * x.val : ℕ) : ℤ) + site i) f‖ ^ 2) ≤
        (l : ℝ) * (2 * Fintype.card V * paddingTiltNormalizer Q) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_padding_test_norm
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro Q hQ hupper V _ site f hf a l N hl hN
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : Real.exp (L ^ A / 2) ≤ (l * N : ℕ) := by
    rw [Nat.cast_mul]
    exact hN.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hp := uniformAverage_progression_le
    (fun n => ‖paddingTestVector Q L (fun i => (n : ℤ) + site i) f‖ ^ 2)
    (fun n => sq_nonneg _) a l N hl
  exact hp.trans (mul_le_mul_of_nonneg_left
    (hb Q hQ hupper site f hf a (l * N) hNl) (Nat.cast_nonneg _))

lemma projected_paddingTestVector_norm_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (f : ℤ → ℂ)
    (keep : V → Prop) :
    ‖coordinateProjection keep (paddingTestVector Q L site f)‖ ^ 2 ≤
      ‖paddingTestVector Q L site f‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (coordinateProjection_norm_le _ _)

end TwoPointCorrelations
end MWalksBlockTesting

section MBoundsProjectedGraphTesting
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma paddingTestVector_apply_norm_le {V : Type*} (Q : Finset ℕ) (L : ℝ)
    (site : V → ℤ) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (i : V) :
    ‖paddingTestVector Q L site f i‖ ≤ actualPaddingVertex Q (site i) := by
  by_cases hi : actualPaddingDegreeCut Q L (site i)
  · simp only [paddingTestVector, WithLp.ofLp_toLp, ite_eq_left hi, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (actualPaddingVertex_pos Q _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf (site i))
      (actualPaddingVertex_pos Q _).le
  · simpa [paddingTestVector, hi] using (actualPaddingVertex_pos Q (site i)).le

lemma projected_paddingTestVector_support {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (f : ℤ → ℂ) (keep : V → Prop)
    (i : V) (hi : coordinateProjection keep (paddingTestVector Q L site f) i ≠ 0) :
    keep i ∧ actualPaddingDegreeCut Q L (site i) := by
  constructor
  · by_contra hk
    apply hi
    simp only [coordinateProjection_apply, ite_eq_right hk]
  · by_contra hq
    apply hi
    simp [coordinateProjection_apply, paddingTestVector, hq]

lemma paddingVertex_cut_bound (Q : Finset ℕ) (L : ℝ) (n : ℤ)
    (hn : actualPaddingDegreeCut Q L n) :
    actualPaddingVertex Q n ^ 2 ≤ (5 : ℝ) ^ (400 * Real.log L) := by
  rw [actualPaddingVertex_sq, actualPaddingWeight, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn

theorem projected_padding_graph_test {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (gate : ℕ → V → V → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hW : 0 ≤ W) (hu : ∀ q ∈ Q, 0 ≤ u q)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible (actualPaddingVertex Qp) L K extra h gate
    let proj := coordinateProjection (fun i : V =>
      (actualPaddingDegree (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    let v := paddingTestVector Qp L site f
    ‖inner ℂ v ((proj * (∑ d, B d) * proj) v)‖ ≤
      Fintype.card V * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L) := by
  dsimp only
  let keep := fun i : V => (actualPaddingDegree (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J
  let proj := coordinateProjection keep
  let v := paddingTestVector Qp L site f
  have hcoord (i : V) : ‖proj v i‖ ≤ actualPaddingVertex Qp (site i) := by
    dsimp only [proj]
    rw [coordinateProjection_apply]
    split_ifs
    · exact paddingTestVector_apply_norm_le Qp L site f hf i
    · simpa only [norm_zero] using (actualPaddingVertex_pos Qp (site i)).le
  have hsupp (i : V) (hi : proj v i ≠ 0) :
      keep i ∧ actualPaddingDegreeCut Qp L (site i) :=
    projected_paddingTestVector_support Qp L site f keep i hi
  have hb := prime_graph_test_deterministic P hprime hdisjoint site hinj Q u eligible
    (actualPaddingVertex Qp) L K W extra h gate hL hK hW hu
    (actualPaddingVertex_pos Qp) hV (proj v) hcoord (fun i hi => (hsupp i hi).1)
    ((5 : ℝ) ^ (400 * Real.log L)) (Real.rpow_nonneg (by norm_num) _)
    (fun i hi => paddingVertex_cut_bound Qp L (site i) (hsupp i hi).2)
  have he := (coordinateProjection_selfAdjoint keep).isSymmetric v
    ((∑ d, primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible (actualPaddingVertex Qp) L K extra h gate d) (proj v))
  change inner ℂ (proj v) _ = inner ℂ v (proj _) at he
  exact (le_of_eq (congrArg norm he.symm)).trans hb

end TwoPointCorrelations
end MBoundsProjectedGraphTesting

section MBoundsProjectedLiouvilleVector
namespace TwoPointCorrelations

open scoped Classical

lemma projectedLiouvilleVector_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (keep : ℤ → Prop) :
    coordinateProjection (fun i => keep (site i))
        (paddingTestVector Q L site integerLiouville) =
      WithLp.toLp 2 (fun i => retainedLiouvilleScalar (actualPaddingVertex Q)
        (fun n => keep n ∧ actualPaddingDegreeCut Q L n) (site i)) := by
  ext i
  by_cases hp : keep (site i) <;> by_cases hq : actualPaddingDegreeCut Q L (site i) <;>
    simp [coordinateProjection_apply, paddingTestVector, retainedLiouvilleScalar, hp, hq]

lemma projectedLiouvilleVector_star {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (keep : ℤ → Prop) (i : V) :
    star (coordinateProjection (fun i => keep (site i))
      (paddingTestVector Q L site integerLiouville) i) =
      coordinateProjection (fun i => keep (site i))
        (paddingTestVector Q L site integerLiouville) i := by
  rw [projectedLiouvilleVector_eq]
  exact retainedLiouvilleScalar_star _ _ _

end TwoPointCorrelations
end MBoundsProjectedLiouvilleVector

section MBoundsProjectedPrimeLiouville
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem projected_prime_liouville_quadratic {J : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i) :
    let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible (actualPaddingVertex Qp) L K extra h gate
    let keep := fun n => (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J
    let proj := coordinateProjection (fun i => keep (site i))
    let v := paddingTestVector Qp L site integerLiouville
    inner ℂ v ((proj * (∑ d, B d) * proj) v) =
      (2 * (L : ℂ)) * ∑ d : (j : Fin J) → P j, ∑ i, ∑ j,
        if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
          retainedLiouvilleEdge Q u (eligible (∏ k, (d k).val)) (actualPaddingVertex Qp)
            (centeredTuple (∏ k, (d k).val).primeFactors) L K (extra (∏ k, (d k).val))
            (fun n => keep n ∧ actualPaddingDegreeCut Qp L n)
            h (∏ k, (d k).val) q (site i) (site j)
        else 0 := by
  dsimp only
  let keep := fun n => (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J
  let proj := coordinateProjection (fun i => keep (site i))
  let v := paddingTestVector Qp L site integerLiouville
  let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
    site Q u eligible (actualPaddingVertex Qp) L K extra h gate
  have hq := prime_graph_liouville_quadratic P hprime hdisjoint site Q u eligible
    (actualPaddingVertex Qp) L K extra (fun n => keep n ∧ actualPaddingDegreeCut Qp L n)
    h gate hgate (actualPaddingVertex_ne_zero Qp)
  dsimp only at hq
  rw [← projectedLiouvilleVector_eq Qp L site keep] at hq
  have he := (coordinateProjection_selfAdjoint (fun i => keep (site i))).isSymmetric
    v ((∑ d, B d) (proj v))
  exact he.symm.trans hq

end TwoPointCorrelations
end MBoundsProjectedPrimeLiouville

section MWalksColumnMatrixTrace
namespace TwoPointCorrelations

open Finset
open scoped Classical

def actualColumnLabel {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hP : ∀ j, P j ⊆ data.P)
    (w : ColumnPrimeAssignment J R P) (t : Fin R × Fin J) : ↥(data.P ∪ data.Q) :=
  ⟨(w t.2 t.1).val, mem_union_left _ (hP t.2 (w t.2 t.1).property)⟩

theorem columnMatrix_residue_trace_le {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s budget : ℕ) (hk : 0 < 2 * k) (hbudget : 2 * k ≤ budget)
    (embed : V → ((j : Fin J) → P j) × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n, g n ≠ 0)
    (hgdep : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (hallowed : ∀ d q, eligible d q → (d, q) ∈ data.pairs) :
    let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
    let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
    (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
      (shiftMatrix embed (integerShiftNext Q tuple h) (physicalShiftWeight Q tuple h gate
        (fun t n => weight t (n + data.residueOrigin r))) ^ k)) ≤
      ∑ i : V, ∑ forward, ∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q tuple h gate data.pairs k (embed i)) forward,
        |prohibitedCenteredAverage data hB s budget
          (columnTupleWord a.1 forward (fun j => (a.2 j).val)) (actualColumnLabel data hP a.1)
          (data.residueValue (fun n => scalarWalkProduct h
            (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K
              (fun t => extra t.tuple) h) n (columnTupleWord a.1 forward (fun j => (a.2 j).val))))| := by
  dsimp only
  let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
  let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
    L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
  let F (i : V) := actualClosedPairCatalog embed Q tuple h gate data.pairs k (embed i)
  have hbound := physicalResidueMatrix_moment_le data hB embed hinj Q tuple gate weight
    (maskedSignedIntegerWeight_flip Q u eligible g _ L K extra h _) k
    (fun a b t ht n m hnm => primeClosedPair_residue_congr data hB hP hprime hdisjoint
      s Q u eligible g L K extra hsq hpool hgdep hextra a b t ht n m hnm)
  refine hbound.trans_eq ?_
  apply sum_congr rfl
  intro i _
  trans (∑ a : Fin k → ((j : Fin J) → P j) × (Q × Bool),
    ∑ b : Fin k → ((j : Fin J) → P j) × (Q × Bool),
    if closedPairNumericalTest embed Q tuple h gate (embed i) (a, b) then
      |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
        (data.residueOrigin r) (integerClosedWordCode Q tuple (a, b)))| else 0)
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    unfold closedPairNumericalTest
    split_ifs <;> rfl
  rw [actualClosedPairCatalog_sum data hB embed Q tuple gate weight
    (maskedSignedIntegerWeight_pairs Q u eligible g _ L K extra h _ data.pairs hallowed)]
  let term (forward : Fin (2 * k) → Bool)
      (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    |(data.residueLaw B hB).average (fun r => scalarWalkProduct h weight
      (data.residueOrigin r) (columnTupleWord a.1 forward (fun j => (a.2 j).val)))|
  calc
    _ = ∑ p ∈ F i, term (closedTraceEncoding Q p).1 (closedTraceEncoding Q p).2 := by
      apply sum_congr rfl
      intro p _
      simp only [term, closedTraceEncoding_word]
      rfl
    _ = ∑ forward, ∑ a ∈ closedTraceFiber Q (F i) forward, term forward a :=
      sum_closedTraceFiber Q hprime hdisjoint (F i) term
    _ = _ := by
      apply sum_congr rfl
      intro forward _
      apply sum_congr rfl
      intro a ha
      obtain ⟨p, hp, hword⟩ := closedTraceFiber_word Q (F i) forward a ha
      have hc : wordDisplacement h (columnTupleWord a.1 forward (fun j => (a.2 j).val)) = 0 := by
        rw [hword]
        exact actualClosedPairCatalog_closed embed Q tuple gate data.pairs (embed i) p hp
      dsimp only [term]
      apply congrArg abs
      exact maskedClosedWord_residue_average data hB a.1 forward (fun j => (a.2 j).val)
        hprime hdisjoint (actualColumnLabel data hP a.1) (fun _ _ => rfl)
        s budget hk hbudget hc Q u eligible g L K extra hg

end TwoPointCorrelations
end MWalksColumnMatrixTrace

section MBoundsActualColumnWeights
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def actualColumnWeight {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  data.residueValue (fun n => scalarWalkProduct h
    (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
    n (columnTupleWord a.1 forward (fun i => (a.2 i).val))) x

lemma actualColumnWeight_nonneg {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    0 ≤ actualColumnWeight data u eligible g L K extra forward a x :=
  scalarWalkProduct_nonneg h _
    (retainedEdgeDeparture_nonneg Q u _ g L K _ h hL hu) _ _

lemma actualColumnWeight_le_cap {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q) (hub : ∀ q, u q ≤ crudePaddingWeight q)
    (hg : ∀ n, 1 ≤ (g n) ^ 2)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    actualColumnWeight data u eligible g L K extra forward a x ≤ columnCrudeCap L a :=
  retained_word_le_crude Q u _ g L K _ h hL hu hub hg
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) _

lemma actualColumnWeight_padding {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : actualColumnWeight data u eligible g L K extra forward a x ≠ 0) :
    MainPaddingTests Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x :=
  lifted_retained_word_padding_tests data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) x hx

lemma actualColumnWeight_independent {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hP : ∀ j, P j ⊆ data.P)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image (actualColumnLabel data hP a.1) → x p = y p) :
    actualColumnWeight data u eligible g L K extra forward a x =
      actualColumnWeight data u eligible g L K extra forward a y := by
  apply lifted_retained_word_independent_tuple data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
    hsq hpool hg (fun t => hextra t.tuple) (actualColumnLabel data hP a.1) _ x y hxy
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hP i.2 (a.1 i.2 i.1).property

lemma actualColumnWeight_le_retained {h J M B k : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin (2 * k) → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    actualColumnWeight data u eligible g L K extra forward a x ≤
      retainedColumnPaddingWeight Q u (fun w i => eligible (columnTupleAtNat w i)) g L K
        (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward)
        (data.residueOrigin x) a.1 a.2 :=
  retained_word_le_column Q u eligible g L K extra h hL hu a.1 forward a.2 _

end TwoPointCorrelations
end MBoundsActualColumnWeights

section MBoundsActualColumnCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma singletonLabels_card_le_slots {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (label : τ → ι) :
    (singletonLabels label).card ≤ Fintype.card τ := by
  rw [← singleton_slot_count label]
  exact (card_le_card (filter_subset _ _)).trans_eq (card_univ)

variable {h J M k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V]

omit [Fintype V] in
lemma actualColumnCatalog_pairs (data : ProhibitedPrimeFamily h J M)
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward)
    (i : Fin (2 * k)) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs := by
  obtain ⟨p, hp, hw⟩ := closedTraceFiber_word Q _ forward a ha
  have hs := (mem_filter.mp hp).2.2
  apply hs (SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
  rw [← hw]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

lemma actualColumnCatalog_chains (data : ProhibitedPrimeFamily h J M)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take k).IsChain
        (fun a b => a.tuple ≠ b.tuple) ∧
      ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop k).IsChain
        (fun a b => a.tuple ≠ b.tuple) := by
  obtain ⟨p, hp, hw⟩ := closedTraceFiber_word Q _ forward a ha
  rw [hw]
  exact actualClosedPairCatalog_chains embed Q _ (primeTuple_injective hprime hdisjoint)
    gate data.pairs x p hp

omit [Fintype V] in
lemma actualColumnCatalog_crude_cost (data : ProhibitedPrimeFamily h J M)
    (hP : ∀ j, P j ⊆ data.P) (L C : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hk : (k : ℝ) ≤ L)
    (hJ : (J : ℝ) ≤ C * Real.log L) (hM : (M : ℝ) ≤ 100 * Real.log L)
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    columnCrudeCap L a * 2 ^ (2 * k * J + (singletonLabels (actualColumnLabel data hP a.1)).card) ≤
      Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2) := by
  have hs : (singletonLabels (actualColumnLabel data hP a.1)).card ≤ 2 * k * J := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      singletonLabels_card_le_slots (actualColumnLabel data hP a.1)
  apply columnCrudeCap_exp L (4 * C) a hL hlog (by push_cast; linarith)
  · have hs' : ((singletonLabels (actualColumnLabel data hP a.1)).card : ℝ) ≤ 2 * k * J := by
      exact_mod_cast hs
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (show (0 : ℝ) ≤ J by positivity) (show 0 ≤ 2 * L by positivity)
    push_cast
    nlinarith
  · intro i
    exact (show (((a.2 i).val).primeFactors.card : ℝ) ≤ M by
      exact_mod_cast data.padding_card _
        (actualColumnCatalog_pairs data embed Q gate x forward a ha i)).trans hM

end TwoPointCorrelations
end MBoundsActualColumnCatalog

section MBoundsActualColumnTrace
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_actual_column_trace (h : ℕ) (C W : ℝ)
    (hh : 0 < h) (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Squarefree q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : ℕ → ℝ) (g : ℤ → ℝ) (K : ℝ)
        (eligible : ℕ → ℕ → Prop) (extra : ℕ → ℤ → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ crudePaddingWeight q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ)
        (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
        (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * ⌊L⌋₊) → Bool),
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let D := 2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s
      Real.exp (108 * L) * (∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs ⌊L⌋₊ x) forward,
        |prohibitedCenteredAverage data hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_prohibited_column_trace_total h C 0 (2 * C + 1) (4 * C + 402) W
      hC (by norm_num) (by positivity) (by positivity) hW,
    eventually_trace_slot_budgets C hC, eventually_trace_witness_budgets C hC,
    eventually_trace_absorption, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    L htrace hslots hwitness habs hL hlog
  intro J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra V _ _ embed gate x forward
  dsimp only
  let k := ⌊L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let n := ⌊L ^ (1 / 12 : ℝ)⌋₊
  let D := 2 * k + n * s
  let F := closedTraceFiber Q
    (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward
  let label (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    actualColumnLabel data hP a.1
  let base (p : ↥(data.P ∪ data.Q)) : Fin B :=
    ⟨0, (data.prime p).pos.trans_le (hB p.val p.property)⟩
  have hklo : L / 2 ≤ (k : ℝ) := hwitness.1
  have hkhi : (k : ℝ) ≤ L := hwitness.2.1
  have hk : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hR : 0 < 2 * k := by omega
  have hJC : (J : ℝ) ≤ C * Real.log L :=
    (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hs := hslots k J M hkhi hJM
  obtain ⟨_, _, hspos, hslo, hnpos, hnhi, hKn, hKlo, hKhi, hDL, hcover⟩ := hwitness
  have hpairs (a) (ha : a ∈ F) (i) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs :=
    actualColumnCatalog_pairs data embed Q gate x forward a ha i
  have hchains (a) (ha : a ∈ F) :=
    actualColumnCatalog_chains data hprime hdisjoint embed Q gate x forward a ha
  have hb := htrace J M B s D k n (n / 8) H Y Qmax Dmax data hB P Q F hR forward label base
    (actualColumnWeight data u eligible g L K extra forward) (columnCrudeCap L)
    (Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2)) 1 ⟨k, by omega⟩
    u (fun w i => eligible (columnTupleAtNat w i)) g K
    (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward) data.residueOrigin
    hJ hklo hkhi hJM hs.1 hs.2.1 hs.2.2 hP hVm hVM hVpoly hmass hPmass hQmass hM
    hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hpairs
    (fun a ha i => hqmax _ (hpairs a ha i))
    (fun a _ i j => hdmax (fun l => a.1 l i) j) (fun _ _ _ _ => rfl)
    (Real.exp_pos _).le le_rfl (by norm_num) (by simp)
    (fun a _ => columnCrudeCap_nonneg L (by linarith) a)
    (fun a _ z => actualColumnWeight_nonneg data u eligible g L K extra forward
      (by linarith) hu a z)
    (fun a _ z => actualColumnWeight_le_cap data u eligible g L K extra forward
      (by linarith) hu hub hg a z)
    (fun a ha => actualColumnCatalog_crude_cost data hP L C (by linarith) hlog hkhi hJC hM
      embed Q gate x forward a ha)
    (fun a _ ha => columnCrudeCap_small L (by linarith) a ha)
    (fun a _ z t ht => actualColumnWeight_independent data hP u eligible g L K extra forward
      hsq hpool hgdep hextra a z t ht)
    (fun a _ z hz => actualColumnWeight_padding data u eligible g L K extra forward a z hz)
    le_rfl (fun a _ ha => hcover J _ hJC ha) hDL hnpos hnhi hKn hKlo hKhi hh hspos hslo
    (fun a ha => (hchains a ha).1) (fun a ha => (hchains a ha).2) (by linarith) hu
    (fun a _ z => actualColumnWeight_le_retained data u eligible g L K extra forward
      (by linarith) hu a z)
  exact habs J k K W _ hJ (by omega) hK hW hb

end TwoPointCorrelations
end MBoundsActualColumnTrace

section MBoundsMatrixTraceSummation
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma trace_dimension_allowance (L : ℝ) (k N : ℕ) (_hL : 0 ≤ L)
    (hk : (k : ℝ) ≤ L) (hN : (N : ℝ) ≤ Real.exp (106 * L)) :
    (N : ℝ) * (2 : ℝ) ^ (2 * k) ≤ Real.exp (108 * L) := by
  have hlog : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    _ ≤ Real.exp (106 * L) * (2 : ℝ) ^ (2 * k) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ = Real.exp (106 * L + (2 * k : ℕ) * Real.log 2) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hb := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * k by positivity)
      push_cast at hb ⊢
      nlinarith

theorem matrix_residue_trace_of_column_bounds {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s budget : ℕ) (hk : 0 < 2 * k) (hbudget : 2 * k ≤ budget)
    (embed : V → ((j : Fin J) → P j) × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K T : ℝ) (extra : ℕ → ℤ → Prop)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n, g n ≠ 0)
    (hgdep : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (hallowed : ∀ d q, eligible d q → (d, q) ∈ data.pairs)
    (hT : 0 ≤ T)
    (hdim : (Fintype.card V : ℝ) * (2 : ℝ) ^ (2 * k) ≤ Real.exp (108 * L))
    (hcolumn : ∀ (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool),
      Real.exp (108 * L) * (∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward,
        |prohibitedCenteredAverage data hB s budget
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) ≤ T) :
    let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
    let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
    (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
      (shiftMatrix embed (integerShiftNext Q tuple h) (physicalShiftWeight Q tuple h gate
        (fun t n => weight t (n + data.residueOrigin r))) ^ k)) ≤ T := by
  dsimp only
  have hb := columnMatrix_residue_trace_le data hB hP hprime hdisjoint s budget hk hbudget
    embed hinj Q u eligible g L K extra gate hsq hpool hg hgdep hextra hallowed
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (108 * L))).mp
  calc
    _ ≤ Real.exp (108 * L) * (∑ i : V, ∑ forward, ∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k (embed i)) forward,
        |prohibitedCenteredAverage data hB s budget
          (columnTupleWord a.1 forward (fun j => (a.2 j).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ ∑ _i : V, ∑ _forward : Fin (2 * k) → Bool, T := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro forward _
      simpa only [mul_sum] using hcolumn (embed i) forward
    _ = ((Fintype.card V : ℝ) * (2 : ℝ) ^ (2 * k)) * T := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ Real.exp (108 * L) * T := mul_le_mul_of_nonneg_right hdim hT

end TwoPointCorrelations
end MBoundsMatrixTraceSummation

section MBoundsActualMatrixTrace
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_actual_matrix_trace (h : ℕ) (C W : ℝ)
    (hh : 0 < h) (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (_hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Squarefree q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : ℕ → ℝ) (g : ℤ → ℝ) (K : ℝ)
        (eligible : ℕ → ℕ → Prop) (extra : ℕ → ℤ → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ crudePaddingWeight q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ), Function.Injective embed →
      (Fintype.card V : ℝ) ≤ Real.exp (106 * L) →
      ∀ (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop),
      (∀ d q, eligible d q → (d, q) ∈ data.pairs) →
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
      let weight := maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
        L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
      (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
        (shiftMatrix embed (integerShiftNext Q tuple h) (physicalShiftWeight Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_actual_column_trace h C W hh hC hW,
    eventually_ge_atTop (2 : ℝ)] with L hcolumn hL
  intro J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra V _ _ embed hinj hdim gate hallowed
  dsimp only
  have hkhi : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hk : 0 < ⌊L⌋₊ := by
    have ht := Nat.lt_floor_add_one L
    have hp : (0 : ℝ) < (⌊L⌋₊ : ℝ) := by linarith
    exact_mod_cast hp
  have hgzero (n : ℤ) : g n ≠ 0 := by
    intro he
    have hb := hg n
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hb
    linarith
  apply matrix_residue_trace_of_column_bounds data hB hP hprime hdisjoint
    ⌊L ^ (1 / 10 : ℝ)⌋₊
    (2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * ⌊L ^ (1 / 10 : ℝ)⌋₊)
    (by omega) (by omega) embed hinj Q u eligible g L K _ extra gate hsq hpool
    hgzero hgdep hextra hallowed (by positivity)
    (trace_dimension_allowance L ⌊L⌋₊ (Fintype.card V) (by linarith) hkhi hdim)
  exact hcolumn J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass
    hPmass hQmass hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax
    hsq hpool u g K eligible extra hu hub hg hK hgdep hextra V embed gate

end TwoPointCorrelations
end MBoundsActualMatrixTrace

section MBoundsActualPrimeMatrix
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def canonicalTraceFamily (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    ProhibitedPrimeFamily h (primeSupplyCount W L) ⌊100 * Real.log L⌋₊ :=
  actualProhibitedPrimeFamily h (primeSupplyCount W L) ⌊100 * Real.log L⌋₊ E
    (L ^ (199 / 200 : ℝ)) W L eligible
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW) hE

lemma canonicalTraceFamily_residue_bound (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    ∀ p ∈ (canonicalTraceFamily h E W L eligible hL hW hE).P ∪
      (canonicalTraceFamily h E W L eligible hL hW hE).Q, p ≤ ⌊Real.exp L⌋₊ :=
  fun _ hp => actualProhibitedPrimeFamily_residue_bound h _ _ E _ W L eligible _ _ hE
    (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL) hp

theorem ModFiveThetaInput.eventually_actual_prime_matrix_trace (hprime : ModFiveThetaInput)
    (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
      let g := actualPaddingVertex Qp
      let keep := fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L) h keep
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ), Function.Injective embed →
      (Fintype.card V : ℝ) ≤ Real.exp (106 * L) →
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
        (shiftMatrix embed (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_actual_matrix_trace h 101 W hh (by norm_num) hW,
    hprime.eventually_actual_pool_masses E W hW] with L htrace hmasses
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : primeSupplyEndpoint A W J ≤ L :=
    primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL
  have hP (j : Fin J) : P j ⊆ data.P := centeredPrimeBand_subset_pool E A W J j
  have hdegree := prime_trace_degree_budget W L hW hL
  have hep := prime_trace_endpoints L hL
  have hq (q : ℕ) (hq : q ∈ Q) : q ∈ retainedPrimeDivisors Qp := (mem_filter.mp hq).1
  intro V _ _ embed hinj hdim gate
  apply htrace J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ ⌈Real.exp A⌉₊
    ⌊Real.exp L⌋₊ ⌊Real.exp (100 * L + 1)⌋₊ ⌊Real.exp (2 * L)⌋₊ data hB P Q hP
    hmasses.1 hdegree.1
    (fun j => (hmasses.2.1 j).1) (fun j => (hmasses.2.1 j).2.1)
    (fun j => (hmasses.2.1 j).2.2)
    hmasses.2.2.1 hmasses.2.2.2.2.1 hmasses.2.2.2.2.2 hdegree.2
    (centeredPrimeBands_prime E A W J) (centeredPrimeBands_disjoint E A W J hA.le (by linarith))
    (fun _ hp => centeredPrimePool_lower_nat E A W L J hA.le (by linarith) hend hp)
    (fun p hp => hB p (mem_union_left _ hp))
    hep.1 hep.2.1 hep.2.2.1 hep.2.2.2.1 hep.2.2.2.2
    (fun dq hdq => actualProhibitedPrimeFamily_padding_upper h J ⌊100 * Real.log L⌋₊
      E A W L η eligible hA.le (by linarith) hE hη hηone he hdq)
    (fun w j => centeredPrimeTuple_complement_upper E A W L J hA hW hend w j)
    (fun q hqQ => retainedPrimeDivisor_squarefree Qp (fun _ hp => paddingPrimeSupply_prime hp) (hq q hqQ))
    (fun q hqQ => retainedPrimeDivisor_factors Qp (fun _ hp => paddingPrimeSupply_prime hp) (hq q hqQ))
    actualPaddingCoefficient (actualPaddingVertex Qp) (Real.exp (4 * J))
    (fun d q => (d, q) ∈ data.pairs) (fun _ => actualPaddingDegreeCut Qp L)
    actualPaddingCoefficient_nonneg (fun _ => le_rfl)
    (fun n => by rw [actualPaddingVertex_sq]; exact actualPaddingWeight_one_le Qp n)
    (Real.one_le_exp (by positivity))
    (actualPaddingVertex_residue_congr Qp)
    (fun _ n m hnm => actualPaddingDegreeCut_residue_congr Qp L n m hnm)
    V embed hinj hdim gate (fun _ _ hp => hp)

end TwoPointCorrelations
end MBoundsActualPrimeMatrix

section MBoundsActualBlockTrace
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

def primeBlockEmbedding {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ) :
    (((j : Fin J) → P j) × Fin N) → (((j : Fin J) → P j) × ℤ) :=
  fun x => (x.1, (x.2.val : ℤ))

lemma primeBlockEmbedding_injective {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ) :
    Function.Injective (primeBlockEmbedding (P := P) N) := by
  intro a b hab
  apply Prod.ext
  · exact congrArg (fun z : ((j : Fin J) → P j) × ℤ => z.1) hab
  · apply Fin.ext
    have he : (a.2.val : ℤ) = (b.2.val : ℤ) := congrArg Prod.snd hab
    exact_mod_cast he

theorem ModFiveThetaInput.eventually_actual_block_trace (hprime : ModFiveThetaInput)
    (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
      let g := actualPaddingVertex Qp
      let keep := fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L) h keep
      let N := ⌈Real.exp (103 * L)⌉₊
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
        (shiftMatrix (primeBlockEmbedding (P := P) N)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [hprime.eventually_actual_prime_matrix_trace h hh E hE W hW] with L htrace
  intro hL η hη hηone eligible he
  dsimp only
  intro gate
  exact htrace hL η hη hηone eligible he _ (primeBlockEmbedding _)
    (primeBlockEmbedding_injective _) (actual_prime_block_dimension E W L hW hL) gate

end TwoPointCorrelations
end MBoundsActualBlockTrace

section MBoundsActualProhibitedDensity
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma ProhibitedPrimeFamily.whole_factor_card_le {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (dq : ℕ × ℕ) (hdq : dq ∈ data.pairs) :
    (dq.2 * dq.1).primeFactors.card ≤ J + M := by
  rw [Nat.primeFactors_mul (data.padding_squarefree dq hdq).ne_zero
    (data.tuple_squarefree dq hdq).ne_zero]
  have hc := card_union_le dq.2.primeFactors dq.1.primeFactors
  rw [data.tuple_card dq hdq] at hc
  have hm := data.padding_card dq hdq
  omega

theorem ModFiveThetaInput.eventually_actual_prohibited_density
    (hP : ModFiveThetaInput) (h : ℕ) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (eligible : ℕ → ℕ → Prop),
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
      (data.residueLaw B hB).probability (data.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  have hs := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [eventually_prohibited_density 101 (by norm_num),
    hP.eventually_actual_pool_masses E W hW, hs] with L hd hm hs
  intro hL eligible
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let B := ⌊Real.exp L⌋₊
  let H := ⌈Real.exp (L ^ (199 / 200 : ℝ))⌉₊
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
  have hspos : 1 ≤ s := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hL) _)).mpr
    simpa only [Nat.cast_one] using hs
  have hsupper : (s : ℝ) ≤ L ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hslots : ((s * (J + M) : ℕ) : ℝ) ≤ 101 * s * Real.log L := by
    have hb := mul_le_mul_of_nonneg_left (prime_trace_degree_budget W L hW hL).1
      (show (0 : ℝ) ≤ s by positivity)
    push_cast at hb ⊢
    nlinarith
  have hlo (p : ℕ) (hp : p ∈ data.P) : H ≤ p := by
    apply centeredPrimePool_lower_nat E (L ^ (199 / 200 : ℝ)) W L J
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
      (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL)
    exact hp
  exact hd h s J M B H data hB hspos hsupper hslots hm.2.2.1 hm.2.2.2.2.1
    hm.2.2.2.2.2 (Nat.le_ceil _) (prime_trace_endpoints L hL).1
    (prime_trace_endpoints L hL).2.1 hlo

end TwoPointCorrelations
end MBoundsActualProhibitedDensity

end DyadicChowlaOai007
