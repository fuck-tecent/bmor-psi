import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai29
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai33
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai34

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai35: 14 source units.
-/

namespace DyadicChowlaOai007

section MBoundsShiftedDegreeDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_shifted_tuple_degree_deletion
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      ∀ W : ℝ, 10 ≤ W → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (J : ℝ) ≤ L ^ 2 → 6 * W * J ≤ 400 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η : ℝ) (c : ℕ → ℝ), 0 < η →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q.filter (actualPaddingBin η (c d) j),
        uniformAverage (fun x : Fin (N j) =>
          positiveDegreeCost data.P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) ≤
      (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * paddingTiltNormalizer data.Q *
        Real.exp (-2 * W * J) +
          bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_integer_degree_cost
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL P hP hprime hdisjoint W hW hV hJ hTL D hD Q hQ
    hqdegree bins η c hη site a N hN
  have hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * J := by
    rw [← primeHarmonicMass_eq_sum, ← hP, primeTuplePool_mass P hdisjoint]
    calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => hV j)
      _ = _ := by simp; ring
  have ht (d : ℕ) (hd : d ∈ D) :
      (∑ j ∈ bins, ∑ q ∈ Q.filter (actualPaddingBin η (c d) j),
        uniformAverage (fun x : Fin (N j) =>
          positiveDegreeCost data.P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) ≤
      positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) * paddingTiltNormalizer data.Q +
        bins.card * Q.card * Real.exp (-(L ^ 9)) := by
    have ha := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hd)
    have heach (j : ℤ) (hj : j ∈ bins) :
        (∑ q ∈ Q.filter (actualPaddingBin η (c d) j),
          uniformAverage (fun x : Fin (N j) =>
            positiveDegreeCost data.P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) ≤
        positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
          (∑ q ∈ Q.filter (actualPaddingBin η (c d) j), actualPaddingCoefficient q / q) +
            Q.card * Real.exp (-(L ^ 9)) := by
      have hpoint (q : ℕ) (hq : q ∈ Q.filter (actualPaddingBin η (c d) j)) :
          uniformAverage (fun x : Fin (N j) =>
            positiveDegreeCost data.P d.primeFactors W q
              ((a j + x.val : ℤ) + site j d q)) ≤
            actualPaddingCoefficient q / q * positivePrimeNormalizer d.primeFactors *
              Real.exp (-2 * W * J) + Real.exp (-(L ^ 9)) := by
        have hx := hb h J M B data hB hpool hBL d.primeFactors (ha.2.2.trans_eq hP)
          (by simpa only [ha.2.1] using hJ) W hW (by simpa only [ha.2.1] using hTL)
          (by simpa only [ha.2.1] using hmass) q (hQ (mem_filter.mp hq).1)
          (hqdegree q (mem_filter.mp hq).1) (site j d q) (a j) (N j) (hN j hj)
        simpa only [positiveDegreeCost, ha.2.1] using hx
      have hcard : ((Q.filter (actualPaddingBin η (c d) j)).card : ℝ) ≤ Q.card := by
        exact_mod_cast card_filter_le Q (actualPaddingBin η (c d) j)
      calc
        _ ≤ ∑ q ∈ Q.filter (actualPaddingBin η (c d) j),
            (actualPaddingCoefficient q / q * positivePrimeNormalizer d.primeFactors *
              Real.exp (-2 * W * J) + Real.exp (-(L ^ 9))) := sum_le_sum hpoint
        _ = positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
              (∑ q ∈ Q.filter (actualPaddingBin η (c d) j), actualPaddingCoefficient q / q) +
              (Q.filter (actualPaddingBin η (c d) j)).card * Real.exp (-(L ^ 9)) := by
          simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          have he := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(L ^ 9))).le
          linarith
    calc
      _ ≤ ∑ j ∈ bins, (positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
            (∑ q ∈ Q.filter (actualPaddingBin η (c d) j), actualPaddingCoefficient q / q) +
              Q.card * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
            (∑ j ∈ bins, ∑ q ∈ Q.filter (actualPaddingBin η (c d) j), actualPaddingCoefficient q / q) +
              bins.card * Q.card * Real.exp (-(L ^ 9)) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left
          (padding_bin_reciprocal_sum_le data.Q Q data.primeQ hQ bins η (c d) hη)
          (show 0 ≤ positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) by
            unfold positivePrimeNormalizer; positivity)
        linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ D, (positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
          paddingTiltNormalizer data.Q + bins.card * Q.card * Real.exp (-(L ^ 9))) := sum_le_sum ht
    _ = (∑ d ∈ D, positivePrimeNormalizer d.primeFactors) * Real.exp (-2 * W * J) *
          paddingTiltNormalizer data.Q + bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tuple_normalizer_sum_le P hprime hdisjoint D hD)
          (Real.exp_pos (-2 * W * J)).le) (paddingTiltNormalizer_pos data.Q).le
      nlinarith

end TwoPointCorrelations
end MBoundsShiftedDegreeDeletion

section MWalksTuplePaddingDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_integer_tuple_padding_deletion
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ (A : ℕ) (C : ℝ), 1000 ≤ A ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) → (J : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      (∑ d ∈ D, uniformAverage (fun x : Fin N =>
        positivePrimeWeight d.primeFactors ((a + x.val : ℤ) + site) *
          paddingRejectedMass data.Q Q bins η (c d) L K ((a + x.val : ℤ) + site))) /
            paddingTiltNormalizer data.Q ≤
      (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * (C / K + L ^ (-100 : ℝ)) +
        (2 * bins.card * Q.card * D.card * Real.exp (-(L ^ 9))) / paddingTiltNormalizer data.Q := by
  obtain ⟨A, C, hA, hC, hb⟩ := hBr.eventually_integer_padding_deletion hP E
  refine ⟨A, C, hA, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h J M B data hQ hB hpool hBL P hPeq hprime hdisjoint hJ D hD Q hQsub hqdegree
    bins η K c hη hηone hK site a N hN
  have hd (d : ℕ) (hd : d ∈ D) := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hd)
  have heach (d : ℕ) (hmem : d ∈ D) :
      uniformAverage (fun x : Fin N => positivePrimeWeight d.primeFactors ((a + x.val : ℤ) + site) *
        paddingRejectedMass data.Q Q bins η (c d) L K ((a + x.val : ℤ) + site)) /
          paddingTiltNormalizer data.Q ≤
      positivePrimeNormalizer d.primeFactors * (C / K + L ^ (-100 : ℝ)) +
        (2 * bins.card * Q.card * Real.exp (-(L ^ 9))) / paddingTiltNormalizer data.Q := by
    exact hb h J M B data hQ hB hpool hBL d.primeFactors ((hd d hmem).2.2.trans_eq hPeq)
      (by simpa only [(hd d hmem).2.1] using hJ) Q hQsub hqdegree bins η (c d) K
      hη hηone hK site a N hN
  have hn : 0 ≤ C / K + L ^ (-100 : ℝ) := by
    exact add_nonneg (div_nonneg hC.le hK.le) (Real.rpow_nonneg (by linarith) _)
  calc
    _ = ∑ d ∈ D, uniformAverage (fun x : Fin N =>
        positivePrimeWeight d.primeFactors ((a + x.val : ℤ) + site) *
          paddingRejectedMass data.Q Q bins η (c d) L K ((a + x.val : ℤ) + site)) /
            paddingTiltNormalizer data.Q := sum_div _ _ _
    _ ≤ ∑ d ∈ D, (positivePrimeNormalizer d.primeFactors * (C / K + L ^ (-100 : ℝ)) +
        (2 * bins.card * Q.card * Real.exp (-(L ^ 9))) / paddingTiltNormalizer data.Q) :=
      sum_le_sum heach
    _ = (∑ d ∈ D, positivePrimeNormalizer d.primeFactors) * (C / K + L ^ (-100 : ℝ)) +
        (2 * bins.card * Q.card * D.card * Real.exp (-(L ^ 9))) / paddingTiltNormalizer data.Q := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right (tuple_normalizer_sum_le P hprime hdisjoint D hD) hn
      linarith

end TwoPointCorrelations
end MWalksTuplePaddingDeletion

section MBoundsVariablePaddingDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_variable_padding_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (D : Finset ℕ),
      (∀ d ∈ D, d.primeFactors ⊆ data.P ∪ data.Q) →
      (∀ d ∈ D, (d.primeFactors.card : ℝ) ≤ L ^ 2) →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ) (site : ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      |(∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q, uniformAverage (fun x : Fin (N j) =>
          paddingRejectionAtom data.Q d.primeFactors Q (actualPaddingBin η (c d) j) L K q
            ((a j + x.val : ℤ) + site))) -
        (data.residueLaw B hB).average (fun x => ∑ d ∈ D,
          positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
            paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x + site))| ≤
        2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_padding_atom_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL D hD hcard Q hQ hqdegree bins η K c site a N hN
  let I := bins ×ˢ (D ×ˢ Q)
  let f := fun (i : ℤ × (ℕ × ℕ)) (n : ℤ) =>
    paddingRejectionAtom data.Q i.2.1.primeFactors Q (actualPaddingBin η (c i.2.1) i.1)
      L K i.2.2 (n + site)
  let g := fun (i : ℤ × (ℕ × ℕ)) (x : ↥(data.P ∪ data.Q) → Fin B) => f i (data.residueOrigin x)
  have hs := finite_interval_family_error I (data.residueLaw B hB)
    (fun i => a i.1) (fun i => N i.1) f g (fun _ => 2 * Real.exp (-(L ^ 9))) (by
      intro i hi
      obtain ⟨hj, hdq⟩ := mem_product.mp hi
      obtain ⟨hd, hq⟩ := mem_product.mp hdq
      exact hb h J M B data hB hpool hBL i.2.1.primeFactors (hD _ hd) (hcard _ hd)
        i.2.2 (hQ hq) (hqdegree _ hq) Q hQ (actualPaddingBin η (c i.2.1) i.1)
        K site (a i.1) (N i.1) (hN _ hj))
  have he : (∑ _i ∈ I, 2 * Real.exp (-(L ^ 9))) =
      2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
    simp only [sum_const, nsmul_eq_mul, I, card_product, Nat.cast_mul]
    ring
  rw [he] at hs
  simp only [I, sum_product, f, g] at hs
  have hmodel (x : ↥(data.P ∪ data.Q) → Fin B) :
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q,
        paddingRejectionAtom data.Q d.primeFactors Q (actualPaddingBin η (c d) j) L K q
          (data.residueOrigin x + site)) =
      ∑ d ∈ D, positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
        paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x + site) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    exact (padding_rejection_bin_identity data.Q d.primeFactors Q bins η (c d) L K _).symm
  simpa only [hmodel] using hs

theorem ModFiveThetaInput.eventually_model_tuple_padding_deletion
    (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K → ∀ site : ℤ,
      (data.residueLaw B hB).average (fun x => ∑ d ∈ D,
        positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
          paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
      (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hP.eventually_positive_padding_cut_cost E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h J M B data hQ hB P hPeq hprime hdisjoint D hD Q hQsub bins η K c hη hηone hK site
  have heach (d : ℕ) (hmem : d ∈ D) :
      (data.residueLaw B hB).average (fun x =>
        positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
          paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
      positivePrimeNormalizer d.primeFactors * (C / K + L ^ (-100 : ℝ)) := by
    have hd := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hmem)
    exact hb η (c d) K h J M B data hQ hB site bins hη hηone hK Q hQsub
      d.primeFactors (hd.2.2.trans_eq hPeq)
  rw [(data.residueLaw B hB).average_finset_sum, sum_div]
  calc
    _ ≤ ∑ d ∈ D, positivePrimeNormalizer d.primeFactors * (C / K + L ^ (-100 : ℝ)) :=
      sum_le_sum heach
    _ = (∑ d ∈ D, positivePrimeNormalizer d.primeFactors) * (C / K + L ^ (-100 : ℝ)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (tuple_normalizer_sum_le P hprime hdisjoint D hD)
      (add_nonneg (div_nonneg hC.le hK.le) (Real.rpow_nonneg (by linarith) _))

end TwoPointCorrelations
end MBoundsVariablePaddingDeletion

section MBoundsShiftedPaddingComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_shifted_padding_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (D : Finset ℕ),
      (∀ d ∈ D, d.primeFactors ⊆ data.P ∪ data.Q) →
      (∀ d ∈ D, (d.primeFactors.card : ℝ) ≤ L ^ 2) →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ) (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      |(∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q, uniformAverage (fun x : Fin (N j) =>
          paddingRejectionAtom data.Q d.primeFactors Q (actualPaddingBin η (c d) j) L K q
            ((a j + x.val : ℤ) + site j d q))) -
        (data.residueLaw B hB).average (fun x => ∑ d ∈ D,
          positivePrimeWeight d.primeFactors (data.residueOrigin x) *
            paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x))| ≤
        2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_padding_atom_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL D hD hcard Q hQ hqdegree bins η K c site a N hN
  let I := bins ×ˢ (D ×ˢ Q)
  let f := fun (i : ℤ × (ℕ × ℕ)) (n : ℤ) =>
    paddingRejectionAtom data.Q i.2.1.primeFactors Q (actualPaddingBin η (c i.2.1) i.1)
      L K i.2.2 (n + site i.1 i.2.1 i.2.2)
  let g := fun (i : ℤ × (ℕ × ℕ)) (x : ↥(data.P ∪ data.Q) → Fin B) =>
    paddingRejectionAtom data.Q i.2.1.primeFactors Q (actualPaddingBin η (c i.2.1) i.1)
      L K i.2.2 (data.residueOrigin x)
  have hs := finite_interval_family_error I (data.residueLaw B hB)
    (fun i => a i.1) (fun i => N i.1) f g (fun _ => 2 * Real.exp (-(L ^ 9))) (by
      intro i hi
      obtain ⟨hj, hdq⟩ := mem_product.mp hi
      obtain ⟨hd, hq⟩ := mem_product.mp hdq
      have hx := hb h J M B data hB hpool hBL i.2.1.primeFactors (hD _ hd) (hcard _ hd)
        i.2.2 (hQ hq) (hqdegree _ hq) Q hQ (actualPaddingBin η (c i.2.1) i.1)
        K (site i.1 i.2.1 i.2.2) (a i.1) (N i.1) (hN _ hj)
      rw [data.padding_rejection_average_translate hB i.2.1.primeFactors Q (hD _ hd)
        hQ (actualPaddingBin η (c i.2.1) i.1) L K i.2.2 (hQ hq)
          (site i.1 i.2.1 i.2.2)] at hx
      exact hx)
  have he : (∑ _i ∈ I, 2 * Real.exp (-(L ^ 9))) =
      2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
    simp only [sum_const, nsmul_eq_mul, I, card_product, Nat.cast_mul]
    ring
  rw [he] at hs
  simp only [I, sum_product, f, g] at hs
  have hmodel (x : ↥(data.P ∪ data.Q) → Fin B) :
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q,
        paddingRejectionAtom data.Q d.primeFactors Q (actualPaddingBin η (c d) j) L K q
          (data.residueOrigin x)) =
      ∑ d ∈ D, positivePrimeWeight d.primeFactors (data.residueOrigin x) *
        paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    exact (padding_rejection_bin_identity data.Q d.primeFactors Q bins η (c d) L K _).symm
  simpa only [hmodel] using hs

end TwoPointCorrelations
end MBoundsShiftedPaddingComparison

section MBoundsShiftedPaddingBound
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_shifted_padding_deletion_uniform
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ E : Finset ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) → (J : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q, uniformAverage (fun x : Fin (N j) =>
        paddingRejectionAtom data.Q d.primeFactors Q (actualPaddingBin η (c d) j) L K q
          ((a j + x.val : ℤ) + site j d q))) / paddingTiltNormalizer data.Q ≤
        (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * (C / K + L ^ (-100 : ℝ)) +
          (2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9))) /
            paddingTiltNormalizer data.Q := by
  obtain ⟨A, hA, hc⟩ := hBr.eventually_shifted_padding_comparison
  refine ⟨A, hA, ?_⟩
  intro E
  obtain ⟨C, hC, hm⟩ := hP.eventually_model_tuple_padding_deletion E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, hm] with L hc hm
  intro h J M B data hQ hB hpool hBL P hPeq hprime hdisjoint hJ D hD Q hQsub hqdegree
    bins η K c hη hηone hK site a N hN
  have hd (d : ℕ) (hd : d ∈ D) := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hd)
  have he := hc h J M B data hB hpool hBL D
    (fun d hmem => ((hd d hmem).2.2.trans_eq hPeq).trans subset_union_left)
    (fun d hmem => by simpa only [(hd d hmem).2.1] using hJ)
    Q hQsub hqdegree bins η K c site a N hN
  have he' := (abs_le.mp he).2
  have hm' := hm h J M B data hQ hB P hPeq hprime hdisjoint D hD Q hQsub
    bins η K c hη hηone hK 0
  simp only [add_zero] at hm'
  have hS := paddingTiltNormalizer_pos data.Q
  have hx := (div_le_div_iff_of_pos_right hS).mpr he'
  rw [sub_div] at hx
  linarith

theorem BravermanDepth22Input.eventually_shifted_padding_deletion
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ (A : ℕ) (C : ℝ), 1000 ≤ A ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) → (J : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q, uniformAverage (fun x : Fin (N j) =>
        paddingRejectionAtom data.Q d.primeFactors Q (actualPaddingBin η (c d) j) L K q
          ((a j + x.val : ℤ) + site j d q))) / paddingTiltNormalizer data.Q ≤
        (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * (C / K + L ^ (-100 : ℝ)) +
          (2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9))) /
            paddingTiltNormalizer data.Q := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_shifted_padding_deletion_uniform hP
  obtain ⟨C, hC, hb⟩ := hb E
  exact ⟨A, C, hA, hC, hb⟩

end TwoPointCorrelations
end MBoundsShiftedPaddingBound

section MWalksCanonicalShiftedDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def canonicalShiftedSourceDeletion (h : ℕ) (E : Finset ℕ) (W L η K : ℝ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop)
    (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ) : ℝ :=
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let bad := fun j n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible j) hL hW hE).pairs) n
  ∑ j ∈ bins, ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
    uniformAverage (fun x : Fin (N j) => positiveDeletionAtom (primeTuplePool P) Q R
      η c L K W eligible bad j d q ((a j + x.val : ℤ) + site j d q))

theorem BravermanDepth22Input.eventually_canonical_shifted_source_deletion_uniform
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (h : ℕ) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ (W Cbins : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ Cbins),
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop),
      (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (c d) j q) →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      canonicalShiftedSourceDeletion h E W L η K hL (by linarith) hE bins c eligible site a N /
        (paddingTiltNormalizer (paddingPrimeSupply E L) * ∏ j, primeHarmonicMass (P j)) ≤
        (2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
          2 * Real.exp (-L ^ (9 / 10 : ℝ)) := by
  obtain ⟨Ap, hAp, hp⟩ := hBr.eventually_shifted_padding_deletion_uniform hP
  obtain ⟨Ad, hAd, hd⟩ := hBr.eventually_shifted_tuple_degree_deletion
  obtain ⟨Ar, hAr, hr⟩ := hP.eventually_shifted_variable_rare_deletion_uniform hBr
  let A := Ap + Ad + Ar
  refine ⟨A, by dsimp [A]; omega, ?_⟩
  intro h E hE W Cbins hW hC
  obtain ⟨Cp, hCp, hp⟩ := hp E
  have hr := hr h E hE W Cbins hW hC
  refine ⟨Cp, hCp, ?_⟩
  filter_upwards [hp, hd, hr, hP.eventually_actual_pool_masses E W (by linarith),
    eventually_deletion_comparison_error Cbins hC, eventually_ge_atTop (4800 : ℝ)]
      with L hp hd hr hm herr hlarge
  intro hL η K hη hηone hK bins c eligible hbins helig hbin site a N hN
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let data := canonicalTraceFamily h E W L (fun _ _ => False) hL (by linarith) hE
  let hB := canonicalTraceFamily_residue_bound h E W L (fun _ _ => False) hL (by linarith) hE
  let bad := fun j n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible j) hL (by linarith) hE).pairs) n
  let S := paddingTiltNormalizer Q
  let V := ∏ j, primeHarmonicMass (P j)
  let pad := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
    paddingRejectionAtom Q d.primeFactors R (actualPaddingBin η (c d) j) L K q
      ((a j + x.val : ℤ) + site j d q))
  let deg := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
    uniformAverage (fun x : Fin (N j) =>
      positiveDegreeCost (primeTuplePool P) d.primeFactors W q ((a j + x.val : ℤ) + site j d q))
  let rare := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
    uniformAverage (fun x : Fin (N j) => actualPaddingCoefficient q *
      positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
        if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧ bad j ((a j + x.val : ℤ) + site j d q)
          then 1 else 0)
  have hN' (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hN j hj)
  have hprime : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hx := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hx
    rw [hempty] at hx
    norm_num [primeHarmonicMass] at hx
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have ht := (prime_trace_degree_budget W L (by linarith) hL).1
    have hj : (J : ℝ) ≤ ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right J ⌊100 * Real.log L⌋₊
    have hl : Real.log L ≤ L :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact hj.trans (ht.trans (by nlinarith))
  have hR : R ⊆ retainedPrimeDivisors data.Q := filter_subset _ _
  have hdegree : ∀ q ∈ R, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    intro q hq
    have hx : (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) := by
      exact_mod_cast (mem_filter.mp hq).2
    exact hx.trans (prime_trace_degree_budget W L (by linarith) hL).2
  have hpad := hp h J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data rfl hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint hJ D subset_rfl R hR hdegree
      bins η K c hη hηone hK site a N (hN' Ap (by dsimp [A]; omega))
  have hdeg := hd h J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint W hW
      (fun j => (hm.2.1 j).2.1) hJ
      (by have ht := primeSupplyCount_mul_bound W L (by linarith) hL; nlinarith [Real.log_nonneg hL])
      D subset_rfl R hR hdegree bins η c hη site a N (hN' Ad (by dsimp [A]; omega))
  have hrare := hr hL η hη hηone bins eligible helig hbins site a N
    (hN' Ar (by dsimp [A]; omega))
  have hrare' : rare ≤ Real.exp (-L ^ (9 / 10 : ℝ)) +
      bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
    simpa only [shiftedProhibitedRow, uniformAverage_finset_sum, canonicalPairPadding] using hrare
  have hS : 1 ≤ S := paddingTiltNormalizer_one_le Q
  have hV : 1 ≤ V := by
    apply one_le_prod₀
    intro j _
    exact (hm.2.1 j).1
  have hDcard : (D.card : ℝ) ≤ Real.exp (2 * L) := by
    have hc : D.card ≤ Fintype.card ((j : Fin J) → P j) := by
      exact (card_image_le).trans_eq card_univ
    have ht := primeTuple_card_le P hprime hdisjoint ⌊Real.exp (2 * L)⌋₊ (fun d =>
      centeredPrimeTuple_upper E _ W L J
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) (by linarith)
        (primeSupplyScale_endpoint W L (by linarith) hL) (mem_image.mpr ⟨d, mem_univ _, rfl⟩))
    exact (show (D.card : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hc.trans ht).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have herror := herr bins.card D.card R.card S V (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hbins hDcard (boundedPaddingDivisors_card E L hL) hS hV
  have hsplit := shifted_source_deletion_split (primeTuplePool P) Q D R bins η c L K W
    eligible bad (fun j hj d _ q _ => hbin j hj d q) site a N
  have hpad' : pad ≤ S * V * (2 : ℝ) ^ J * (Cp / K + L ^ (-100 : ℝ)) +
      2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change pad / S ≤ (2 : ℝ) ^ J * V * (Cp / K + L ^ (-100 : ℝ)) +
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9))) / S at hpad
    have hx := (div_le_iff₀ (show 0 < S from paddingTiltNormalizer_pos Q)).mp hpad
    rw [add_mul, div_mul_cancel₀ _ (show 0 < S from paddingTiltNormalizer_pos Q).ne'] at hx
    nlinarith
  have hdeg' : deg ≤ S * V * (2 : ℝ) ^ J * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change deg ≤ ((2 : ℝ) ^ J * V) * S * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) at hdeg
    convert hdeg using 1; ring
  have hn := normalize_three_deletion_costs
    (canonicalShiftedSourceDeletion h E W L η K hL (by linarith) hE bins c eligible site a N)
    pad deg rare S V ((2 : ℝ) ^ J) (Cp / K + L ^ (-100 : ℝ))
      (Real.exp (-2 * W * J)) (Real.exp (-L ^ (9 / 10 : ℝ)))
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)))
    hS hV (Real.exp_pos _).le hsplit hpad' hdeg' hrare'
  have heq :
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9))) /
        (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
    convert herror using 1; ring
  change _ / (S * V) ≤ _
  linarith

theorem BravermanDepth22Input.eventually_canonical_shifted_source_deletion
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput)
    (h : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (W Cbins : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ Cbins) :
    ∃ (A : ℕ) (C : ℝ), 1000 ≤ A ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop),
      (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (c d) j q) →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      canonicalShiftedSourceDeletion h E W L η K hL (by linarith) hE bins c eligible site a N /
        (paddingTiltNormalizer (paddingPrimeSupply E L) * ∏ j, primeHarmonicMass (P j)) ≤
        (2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
          2 * Real.exp (-L ^ (9 / 10 : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_canonical_shifted_source_deletion_uniform hP
  obtain ⟨C, hC, hb⟩ := hb h E hE W Cbins hW hC
  exact ⟨A, C, hA, hC, hb⟩

end TwoPointCorrelations
end MWalksCanonicalShiftedDeletion

section MWalksWeightedWordCoefficient
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def centeredWordBits {R J : ℕ} (p : Fin R → Fin J → ℕ)
    (bits : BooleanCube (R * J)) : ℝ :=
  ∏ i : Fin R, ∏ j : Fin J,
    ((if bits (finProdFinEquiv (i, j)) then 1 else 0) - (p i j : ℝ)⁻¹)

lemma centeredWordBits_abs_le {R J : ℕ} (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (bits : BooleanCube (R * J)) :
    |centeredWordBits p bits| ≤ 1 := by
  unfold centeredWordBits
  simp only [abs_prod]
  apply prod_le_one₀
  · intro i _
    positivity
  · intro i _
    apply prod_le_one₀
    · intro j _
      exact abs_nonneg _
    · intro j _
      have hpos : (0 : ℝ) < p i j := by exact_mod_cast (hp i j).pos
      have hone : (1 : ℝ) ≤ p i j := by exact_mod_cast (hp i j).one_lt.le
      have hinv : (p i j : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hone
      cases bits (finProdFinEquiv (i, j)) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · simpa only [zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hpos.le)] using hinv
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (p i j : ℝ)⁻¹)]
        linarith [inv_nonneg.mpr hpos.le]

noncomputable def actualWordCoefficient {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) : ℝ :=
  (∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
    (S i.castSucc) (S i.succ)) * centeredWordBits p bits

lemma actualWordCoefficient_abs_le {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (hL : 0 ≤ L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |actualWordCoefficient Qp Q e eligible L K step p S bits| ≤
      ∏ i : Fin R, L * actualPaddingCoefficient (step i).padding := by
  rw [actualWordCoefficient, abs_mul, abs_prod]
  calc
    _ ≤ (∏ i : Fin R, L * actualPaddingCoefficient (step i).padding) * 1 := by
      apply mul_le_mul _ (centeredWordBits_abs_le p hp bits) (abs_nonneg _)
        (prod_nonneg (fun i _ => mul_nonneg hL (actualPaddingCoefficient_nonneg _)))
      apply prod_le_prod₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        rw [abs_of_nonneg (paddingStateDeparture_nonneg Qp Q e eligible L K _ _ _ hL)]
        exact paddingStateDeparture_le Qp Q e eligible L K _ _ _ hL
    _ = _ := mul_one _

lemma actualWordCoefficient_budget {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (hL : 4800 ≤ L) (hR : (R : ℝ) ≤ 4 * L)
    (hdeg : ∀ i, ((step i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |actualWordCoefficient Qp Q e eligible L K step p S bits| ≤ Real.exp (L ^ 4) := by
  have hLp : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hu (i : Fin R) : L * actualPaddingCoefficient (step i).padding ≤ Real.exp (401 * L) := by
    have hd : actualPaddingCoefficient (step i).padding ≤ Real.exp (400 * L) := by
      unfold actualPaddingCoefficient
      calc
        _ ≤ (Real.exp 4) ^ (step i).padding.primeFactors.card :=
          pow_le_pow_left₀ (by norm_num) hfour _
        _ = Real.exp ((step i).padding.primeFactors.card * 4) := by rw [Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hdeg i])
    calc
      _ ≤ Real.exp L * Real.exp (400 * L) :=
        mul_le_mul hLexp hd (actualPaddingCoefficient_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (actualWordCoefficient_abs_le Qp Q e eligible L K step p hp hLp S bits).trans
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (401 * L) :=
      prod_le_prod₀ (fun i _ => mul_nonneg hLp (actualPaddingCoefficient_nonneg _)) (fun i _ => hu i)
    _ = Real.exp ((R : ℝ) * (401 * L)) := by simp only [prod_const, card_univ,
      Fintype.card_fin, Real.exp_nat_mul]
    _ ≤ Real.exp (1604 * L ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ 401 * L by positivity)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh : 1604 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 1604 by linarith) (sq_nonneg L)]

end TwoPointCorrelations
end MWalksWeightedWordCoefficient

section MBoundsActualWordStateIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

def wordVertexSite {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin (R + 1)) : ℤ :=
  n + wordDisplacement h ((List.ofFn step).take i.val)

lemma wordVertexSite_step {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin R) :
    wordVertexSite h step n i.succ =
      wordVertexSite h step n i.castSucc + (step i).displacement h := by
  unfold wordVertexSite
  rw [wordDisplacement_take, wordDisplacement_take]
  simp only [Fin.val_succ, Fin.val_castSucc, sum_range_succ]
  have he : wordStepDisplacement h (List.ofFn step) i.val = (step i).displacement h := by
    simp [wordStepDisplacement]
  rw [he]
  ring

lemma retainedWord_eq_state_product {R m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ)
    (h : ℕ) (step : Fin R → SignedStep) (n : ℤ) :
    scalarWalkProduct h
      (retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
        (fun _ => actualPaddingDegreeCut Qp L) h) n (List.ofFn step) =
      ∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
        (paddingActiveState Qp e (wordVertexSite h step n i.castSucc))
        (paddingActiveState Qp e (wordVertexSite h step n i.succ)) := by
  rw [scalarWalkProduct_ofFn]
  apply prod_congr rfl
  intro i _
  rw [retainedEdgeDeparture_eq_state Qp Q hQp hQ e]
  change paddingStateDeparture Qp Q e eligible L K (step i)
      (paddingActiveState Qp e (wordVertexSite h step n i.castSucc))
      (paddingActiveState Qp e (wordVertexSite h step n i.castSucc + (step i).displacement h)) = _
  rw [← wordVertexSite_step]

noncomputable def wordCenteredBits {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (h : ℕ) (step : Fin R → SignedStep) (n : ℤ) :
    BooleanCube (R * J) := fun k =>
  let ij := finProdFinEquiv.symm k
  decide (((w ij.2 ij.1).val : ℤ) ∣ wordVertexSite h step n ij.1.castSucc)

lemma wordCenteredBits_apply {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin R) (j : Fin J) :
    wordCenteredBits w h step n (finProdFinEquiv (i, j)) =
      decide (((w j i).val : ℤ) ∣ wordVertexSite h step n i.castSucc) :=
  congrArg (fun ij : Fin R × Fin J =>
    decide (((w ij.2 ij.1).val : ℤ) ∣ wordVertexSite h step n ij.1.castSucc))
    ((finProdFinEquiv : Fin R × Fin J ≃ Fin (R * J)).symm_apply_apply (i, j))

lemma centeredWord_eq_state_bits {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (h : ℕ) (n : ℤ) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) =
      centeredWordBits (fun i j => (w j i).val) (wordCenteredBits w h step n) := by
  dsimp only
  rw [scalarWalkProduct_ofFn]
  unfold centeredWordBits
  apply prod_congr rfl
  intro i _
  rw [centeredTuple_column w i hprime hdisjoint]
  apply prod_congr rfl
  intro j _
  simp only [wordCenteredBits_apply, decide_eq_true_eq]
  rfl

lemma actualWordCoefficient_integer_identity {J R m : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset ℕ) (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (h : ℕ) (n : ℤ) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    actualWordCoefficient Qp Q e eligible L K step (fun i j => (w j i).val)
      (fun i => paddingActiveState Qp e (wordVertexSite h step n i))
      (wordCenteredBits w h step n) =
    scalarWalkProduct h
      (retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
        (fun _ => actualPaddingDegreeCut Qp L) h) n (List.ofFn step) *
      scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) := by
  dsimp only
  rw [actualWordCoefficient, retainedWord_eq_state_product Qp Q hQp hQ e,
    centeredWord_eq_state_bits w forward padding hprime hdisjoint]

end TwoPointCorrelations
end MBoundsActualWordStateIdentity

section MBoundsActualWordInputs
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev ActualWordInput {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) :=
  (Fin (R + 1) × Fin m) ⊕
    ((Fin R × Fin J) ⊕ (Fin (R + 1) × Fin (Fintype.card (ProhibitedInputs data.pairs h s))))

noncomputable def actualWordInputEquiv {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) : ActualWordInput data s R m ≃ Fin (Fintype.card (ActualWordInput data s R m)) :=
  Fintype.equivFin _

noncomputable def actualWordLiterals {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) :
    Fin (Fintype.card (ActualWordInput data s R m)) → ↥(data.P ∪ data.Q) × ℤ := fun i =>
  match (actualWordInputEquiv data s R m).symm i with
  | .inl (r, j) => (⟨(e j).val, mem_union_right _ (e j).property⟩, wordVertexSite h step 0 r)
  | .inr (.inl (r, j)) => (label (r, j), wordVertexSite h step 0 r.castSucc)
  | .inr (.inr (r, j)) =>
      ((data.prohibitedLiteral s j).1, wordVertexSite h step 0 r + (data.prohibitedLiteral s j).2)

noncomputable def actualWordQIndex {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin m) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inl (r, j))

noncomputable def actualWordPIndex {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (k : Fin (R * J)) : Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inr (.inl (finProdFinEquiv.symm k)))

noncomputable def actualWordBadIndex {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inr (.inr (r, j)))

noncomputable def actualWordIntegerBits {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) :
    BooleanCube (Fintype.card (ActualWordInput data s R m)) :=
  residueCircuitInputs (primeResidueModuli (data.P ∪ data.Q))
    (primeLiteralCoordinate (data.P ∪ data.Q) (actualWordLiterals data s e step label))
    (primeLiteralTest (data.P ∪ data.Q) (actualWordLiterals data s e step label))
    (fun j => (n : ZMod (primeResidueModuli (data.P ∪ data.Q) j)))

lemma actualWordQIndex_eval {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) (r : Fin (R + 1)) (j : Fin m) :
    actualWordIntegerBits data s e step label n (actualWordQIndex data s R m r j) =
      decide (((e j).val : ℤ) ∣ wordVertexSite h step n r) := by
  rw [actualWordIntegerBits, primeLiteral_integer_input]
  simp only [actualWordLiterals, actualWordQIndex, Equiv.symm_apply_apply, wordVertexSite,
    zero_add]
  rfl

lemma actualWordBadIndex_eval {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) (r : Fin (R + 1))
    (j : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    actualWordIntegerBits data s e step label n (actualWordBadIndex data s R m r j) =
      prohibitedInputAt data.pairs h s (wordVertexSite h step n r) j := by
  rw [actualWordIntegerBits, primeLiteral_integer_input]
  simp only [actualWordLiterals, actualWordBadIndex, Equiv.symm_apply_apply,
    ProhibitedPrimeFamily.prohibitedLiteral, prohibitedInputAt, wordVertexSite, zero_add, add_assoc]

lemma actualWordPIndex_eval {h J M R m : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (e : Fin m ≃ data.Q)
    (w : ColumnPrimeAssignment J R P) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) (n : ℤ) (k : Fin (R * J)) :
    actualWordIntegerBits data s e step label n (actualWordPIndex data s R m k) =
      wordCenteredBits w h step n k := by
  rw [actualWordIntegerBits, primeLiteral_integer_input]
  simp only [actualWordLiterals, actualWordPIndex, Equiv.symm_apply_apply]
  simp only [hlabel, wordCenteredBits, wordVertexSite, zero_add]
  rfl

end TwoPointCorrelations
end MBoundsActualWordInputs

section MWalksClosedWordStateMask
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma wordVertexSite_closed {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) :
    wordVertexSite h step n (Fin.last R) = wordVertexSite h step n 0 := by
  simp [wordVertexSite, List.take_of_length_le (by simp : (List.ofFn step).length ≤ R), hclosed]

lemma closed_word_vertex_iff {R : ℕ} (hR : 0 < R) (h : ℕ)
    (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) (keep : ℤ → Prop) :
    (∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)) ↔
      ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) := by
  constructor
  · intro hi i
    by_cases hb : i.val < R
    · have he : (⟨i.val, hb⟩ : Fin R).castSucc = i := Fin.ext rfl
      simpa only [he] using hi ⟨i.val, hb⟩
    · have he : i = Fin.last R := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [he, wordVertexSite_closed h step n hclosed]
      exact hi ⟨0, hR⟩
  · intro hi i
    exact hi i.castSucc

lemma closed_word_mask {R : ℕ} (hR : 0 < R) (h : ℕ)
    (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) (keep : ℤ → Prop) :
    scalarWalkProduct h (fun _ z => vertexIndicator keep z) n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then 1 else 0 := by
  rw [scalarWalkProduct_ofFn]
  change (∏ i : Fin R, vertexIndicator keep (wordVertexSite h step n i.castSucc)) = _
  by_cases hv : ∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)
  · have hv' := (closed_word_vertex_iff hR h step n hclosed keep).mp hv
    simp [vertexIndicator, hv, hv']
  · have hv' : ¬∀ i : Fin (R + 1), keep (wordVertexSite h step n i) :=
      fun hh => hv ((closed_word_vertex_iff hR h step n hclosed keep).mpr hh)
    rw [ite_eq_right hv']
    obtain ⟨i, hi⟩ := not_forall.mp hv
    exact prod_eq_zero (mem_univ i) (by simp [vertexIndicator, hi])

lemma closed_actual_word_state {J R m : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset ℕ) (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → ℕ → Prop) (L K : ℝ) (h : ℕ) (n : ℤ)
    (hR : 0 < R) (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (keep : ℤ → Prop) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut Qp L) h keep)
      n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then
        actualWordCoefficient Qp Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val)
          (fun i => paddingActiveState Qp e (wordVertexSite h step n i)) (wordCenteredBits w h step n)
      else 0 := by
  dsimp only
  rw [show maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex Qp)
      (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut Qp L) h keep =
      fun t z => vertexIndicator keep z *
        signedIntegerWeight Q actualPaddingCoefficient (eligible t.tuple) (actualPaddingVertex Qp)
          (centeredTuple t.tuple.primeFactors) L K (actualPaddingDegreeCut Qp L) h t z *
        vertexIndicator keep (z + t.displacement h) from rfl]
  rw [closed_masked_scalar_word hR h _ n hclosed _ _
    (fun z => by unfold vertexIndicator; split_ifs <;> simp)]
  rw [closed_signed_word_factorization Q actualPaddingCoefficient (fun t => eligible t.tuple)
    (actualPaddingVertex Qp) (fun t => centeredTuple t.tuple.primeFactors) L K
    (fun _ => actualPaddingDegreeCut Qp L) h n
    (List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)))
    (actualPaddingVertex_ne_zero Qp)
    (fun t q _ z => centeredTuple_padding_periodic t.tuple.primeFactors h t.tuple
      (fun p hp => (Nat.mem_primeFactors.mp hp).2.1) q z) hclosed]
  rw [← actualWordCoefficient_integer_identity w forward padding hprime hdisjoint Qp Q hQp hQ e]
  rw [closed_word_mask hR h _ n hclosed keep]
  split_ifs <;> simp

end TwoPointCorrelations
end MWalksClosedWordStateMask

section MWalksWordDegreeSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma paddingStateDeparture_degree_of_ne_zero {m : ℕ} (Qp Q : Finset ℕ)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hn : paddingStateDeparture Qp Q e eligible L K t S T ≠ 0) :
    (S.card : ℝ) ≤ 400 * Real.log L ∧ (T.card : ℝ) ≤ 400 * Real.log L := by
  unfold paddingStateDeparture at hn
  split_ifs at hn with hh
  · exact ⟨hh.2.2.2.1.2, hh.2.2.2.2.2⟩
  · contradiction

lemma all_vertices_of_endpoint_pairs {R : ℕ} (hR : 0 < R)
    (P : Fin (R + 1) → Prop) (hP : ∀ i : Fin R, P i.castSucc ∧ P i.succ) :
    ∀ i, P i := by
  cases R with
  | zero => omega
  | succ R =>
    intro i
    by_cases hi : i.val < R + 1
    · have he : (⟨i.val, hi⟩ : Fin (R + 1)).castSucc = i := Fin.ext rfl
      simpa only [he] using (hP ⟨i.val, hi⟩).1
    · have he : (Fin.last R).succ = i := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      simpa only [he] using (hP (Fin.last R)).2

lemma actualWordCoefficient_degree_of_ne_zero {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hn : actualWordCoefficient Qp Q e eligible L K step p S bits ≠ 0) :
    ∀ i, ((S i).card : ℝ) ≤ 400 * Real.log L := by
  have hprod : (∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
      (S i.castSucc) (S i.succ)) ≠ 0 := (mul_ne_zero_iff.mp hn).1
  apply all_vertices_of_endpoint_pairs hR
  intro i
  apply paddingStateDeparture_degree_of_ne_zero Qp Q e eligible L K (step i)
  exact (prod_ne_zero_iff.mp hprod) i (mem_univ i)

lemma actualWordCoefficient_truncation {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hL : 1 ≤ L) :
    (if ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊
      then actualWordCoefficient Qp Q e eligible L K step p S bits else 0) =
      actualWordCoefficient Qp Q e eligible L K step p S bits := by
  by_cases hn : actualWordCoefficient Qp Q e eligible L K step p S bits = 0
  · simp [hn]
  · have hcard := actualWordCoefficient_degree_of_ne_zero Qp Q e eligible L K step p S bits hR hn
    have hm : ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊ := fun i =>
      (Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.log_nonneg hL))).mpr (hcard i)
    exact ite_eq_left hm

end TwoPointCorrelations
end MWalksWordDegreeSupport

section MBoundsActualWordBoolean
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def actualWordBoolean {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (Q : Finset ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (p : Fin R → Fin J → ℕ) (eligible : ℕ → ℕ → Prop) (L K : ℝ)
    (x : BooleanCube (Fintype.card (ActualWordInput data s R m))) : ℝ :=
  let S := fun r => activeState (fun i => x (actualWordQIndex data s R m r i))
  if (∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊) ∧
      (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m)).eval x = true
    then actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step p S
      (fun k => x (actualWordPIndex data s R m k))
    else 0

lemma actualWordBoolean_integer {h J M R m : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ retainedPrimeDivisors data.Q) (e : Fin m ≃ data.Q)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (eligible : ℕ → ℕ → Prop) (L K : ℝ) (hL : 1 ≤ L) (n : ℤ)
    (hR : 0 < R) (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    actualWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K
      (actualWordIntegerBits data s e step label n) =
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex data.Q)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut data.Q L)
        h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z))
      n (List.ofFn step) := by
  dsimp only
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let x := actualWordIntegerBits data s e step label n
  have hS (r : Fin (R + 1)) :
      activeState (fun i => x (actualWordQIndex data s R m r i)) =
        paddingActiveState data.Q e (wordVertexSite h step n r) := by
    unfold paddingActiveState
    congr 1
    funext i
    exact actualWordQIndex_eval data s e step label n r i
  have hbits : (fun k => x (actualWordPIndex data s R m k)) = wordCenteredBits w h step n :=
    funext (actualWordPIndex_eval data s e w step label hlabel n)
  have hmask : (prohibitedWordKeepCircuit data.pairs h s
      (actualWordBadIndex data s R m)).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (wordVertexSite h step n r) :=
    prohibitedWordKeepCircuit_eval data.pairs h s data.whole_squarefree _ _ x
      (actualWordBadIndex_eval data s e step label n)
  rw [closed_actual_word_state w forward padding hprime hdisjoint data.Q Q
    data.primeQ hQ e eligible L K h n hR hclosed]
  change actualWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K x = _
  simp only [actualWordBoolean, hS, hbits, hmask]
  let S := fun r => paddingActiveState data.Q e (wordVertexSite h step n r)
  let coeff := actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step
    (fun i j => (w j i).val) S (wordCenteredBits w h step n)
  have ht : (if ∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊ then coeff else 0) = coeff :=
    actualWordCoefficient_truncation data.Q Q e (fun t => eligible t.tuple) L K step
      (fun i j => (w j i).val) S _ hR hL
  dsimp only [S, coeff, step] at ht ⊢
  by_cases hm : ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
      (wordVertexSite h (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)) n r)
  · simpa [hm] using ht
  · simp [hm]

end TwoPointCorrelations
end MBoundsActualWordBoolean

section MBoundsActualWordComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

local instance wordPrime_neZero {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (primeResidueModuli (data.P ∪ data.Q) i) :=
  ⟨(primeResidueModuli_prime _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩

lemma ProhibitedPrimeFamily.pair_primeFactors_card {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (dq : ℕ × ℕ) (hdq : dq ∈ data.pairs) :
    (dq.2 * dq.1).primeFactors.card ≤ J + M := by
  rw [Nat.primeFactors_mul (data.padding_squarefree _ hdq).ne_zero
    (data.tuple_squarefree _ hdq).ne_zero]
  have hh := card_union_le dq.2.primeFactors dq.1.primeFactors
  rw [data.tuple_card _ hdq] at hh
  have hq := data.padding_card _ hdq
  omega

theorem BravermanDepth22Input.eventually_actual_word_comparison (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M R s B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → ((J + M : ℕ) : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      0 < R → ((R + 1 : ℕ) : ℝ) ≤ 4 * L → ((R * J : ℕ) : ℝ) ≤ L ^ 2 →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      ∀ (P : Fin J → Finset ℕ)
        (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ i, ((padding i).primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (label : Fin R × Fin J → ↥(data.P ∪ data.Q)),
      (∀ i j, (label (i, j)).val = (w j i).val) →
      wordDisplacement h (columnTupleWord w forward padding) = 0 →
      ∀ (eligible : ℕ → ℕ → Prop) (K : ℝ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
        (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
        (fun _ => actualPaddingDegreeCut data.Q L) h
        (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + x.val)
          (columnTupleWord w forward padding)) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward padding))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcomp⟩ := hBr.eventually_weighted_word_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcomp, eventually_ge_atTop (4800 : ℝ)] with L hcomp hL
  intro h J M R s B data hB hpool hBL hs hJM hpairs hR hRL hRJ Q hQ P w forward padding
    hprime hdisjoint hdeg label hlabel hclosed eligible K a N hN
  let m := Fintype.card ↥data.Q
  let e : Fin m ≃ data.Q := (Fintype.equivFin ↥data.Q).symm
  let primes := data.P ∪ data.Q
  let modulus := primeResidueModuli primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨(primeResidueModuli_prime primes (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let literal := actualWordLiterals data s e step label
  let F := fun z : ∀ i, ZMod (modulus i) => actualWordBoolean data s Q e step
    (fun i j => (w j i).val) eligible L K
    (residueCircuitInputs modulus (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal) z)
  have hp : ∀ p ∈ primes, p.Prime := fun p hp => data.prime ⟨p, hp⟩
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hb := primePool_card_bound primes hp B hB
    have hb' : (primes.card : ℝ) ≤ B := by exact_mod_cast hb
    simpa only [Fintype.card_coe] using hb'.trans hBL
  have hm : (m : ℝ) ≤ Real.exp L := by
    have he : m = data.Q.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
    rw [he]
    have hq : (data.Q.card : ℝ) ≤ primes.card := by
      exact_mod_cast card_le_card (subset_union_right : data.Q ⊆ primes)
    exact hq.trans (by simpa only [Fintype.card_coe] using hcard)
  have hpzero : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod : ∀ i, (modulus i : ℝ) ≤ Real.exp L := by
    intro i
    exact primeResidueModuli_bound primes (Real.exp L)
      (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL) i
  have hR' : (R : ℝ) ≤ 4 * L := by push_cast at hRL; linarith
  have hsize := prohibitedWordKeepCircuit_size_budget data.pairs h s (J + M)
    (actualWordBadIndex data s R m) L (by linarith) hRL hs hJM hpairs
    (data.pair_primeFactors_card)
  have hc := hcomp (Fintype.card primes) modulus hpzero (by linarith)
    (primeResidueModuli_coprime primes hp) hmod (R + 1) m (R * J) _ ⌊400 * Real.log L⌋₊
    hm (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) hRL hRJ
    (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal)
    (actualWordQIndex data s R m) (actualWordPIndex data s R m)
    (actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val))
    (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m))
    (fun b => actualWordCoefficient_budget data.Q Q e (fun t => eligible t.tuple) L K step _
      (fun i j => hprime j _ (w j i).property) hL hR' hdeg _ _)
    ((prohibitedWordKeepCircuit_depth data.pairs h s _).trans (by norm_num)) hsize a N hN
  change |uniformAverage (fun x : Fin N => F (fun i => (a + x.val : ZMod (modulus i)))) -
    uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hc
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
    (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
    (fun _ => actualPaddingDegreeCut data.Q L) h
    (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) =
      scalarWalkProduct h weight n (columnTupleWord w forward padding) :=
    actualWordBoolean_integer data s Q hQ e w forward padding hprime hdisjoint label hlabel
      eligible L K (by linarith) n hR hclosed
  have hmodel : (data.residueLaw B hB).average (fun r =>
      scalarWalkProduct h weight (data.residueOrigin r) (columnTupleWord w forward padding)) =
      uniformAverage F := by
    rw [← data.residue_average_canonical hB F]
    apply congrArg (data.residueLaw B hB).average
    funext r
    rw [← hF, data.canonical_origin]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : Fin N => scalarWalkProduct h weight (a + x.val)
      (columnTupleWord w forward padding)) =
      (fun x : Fin N => F (fun i => (a + x.val : ZMod (modulus i)))) := by
    funext x
    simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add] using (hF (a + x.val)).symm
  rw [hsample]
  exact hc

end TwoPointCorrelations
end MBoundsActualWordComparison

section MBoundsActualAffineWordComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

local instance affineWordPrime_neZero {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (primeResidueModuli (data.P ∪ data.Q) i) :=
  ⟨(primeResidueModuli_prime _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩

theorem BravermanDepth22Input.eventually_actual_affine_word_comparison (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M R s B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → ((J + M : ℕ) : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      0 < R → ((R + 1 : ℕ) : ℝ) ≤ 4 * L → ((R * J : ℕ) : ℝ) ≤ L ^ 2 →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      ∀ (P : Fin J → Finset ℕ)
        (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ i, ((padding i).primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (label : Fin R × Fin J → ↥(data.P ∪ data.Q)),
      (∀ i j, (label (i, j)).val = (w j i).val) →
      wordDisplacement h (columnTupleWord w forward padding) = 0 →
      ∀ (eligible : ℕ → ℕ → Prop) (K : ℝ) (a l N : ℕ),
      (∀ p ∈ data.P ∪ data.Q, l.Coprime p) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
        (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
        (fun _ => actualPaddingDegreeCut data.Q L) h
        (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + l * x.val)
          (columnTupleWord w forward padding)) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward padding))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcomp⟩ := hBr.eventually_affine_weighted_word_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcomp, eventually_ge_atTop (4800 : ℝ)] with L hcomp hL
  intro h J M R s B data hB hpool hBL hs hJM hpairs hR hRL hRJ Q hQ P w forward padding
    hprime hdisjoint hdeg label hlabel hclosed eligible K a l N hl hN
  let m := Fintype.card ↥data.Q
  let e : Fin m ≃ data.Q := (Fintype.equivFin ↥data.Q).symm
  let primes := data.P ∪ data.Q
  let modulus := primeResidueModuli primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨(primeResidueModuli_prime primes (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let literal := actualWordLiterals data s e step label
  let F := fun z : ∀ i, ZMod (modulus i) => actualWordBoolean data s Q e step
    (fun i j => (w j i).val) eligible L K
    (residueCircuitInputs modulus (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal) z)
  have hp : ∀ p ∈ primes, p.Prime := fun p hp => data.prime ⟨p, hp⟩
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hb := primePool_card_bound primes hp B hB
    have hb' : (primes.card : ℝ) ≤ B := by exact_mod_cast hb
    simpa only [Fintype.card_coe] using hb'.trans hBL
  have hm : (m : ℝ) ≤ Real.exp L := by
    have he : m = data.Q.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
    rw [he]
    have hq : (data.Q.card : ℝ) ≤ primes.card := by
      exact_mod_cast card_le_card (subset_union_right : data.Q ⊆ primes)
    exact hq.trans (by simpa only [Fintype.card_coe] using hcard)
  have hpzero : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod : ∀ i, (modulus i : ℝ) ≤ Real.exp L := by
    intro i
    exact primeResidueModuli_bound primes (Real.exp L)
      (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL) i
  have hR' : (R : ℝ) ≤ 4 * L := by push_cast at hRL; linarith
  have hsize := prohibitedWordKeepCircuit_size_budget data.pairs h s (J + M)
    (actualWordBadIndex data s R m) L (by linarith) hRL hs hJM hpairs
    (data.pair_primeFactors_card)
  have hc := hcomp (Fintype.card primes) modulus hpzero (by linarith)
    (primeResidueModuli_coprime primes hp) hmod (R + 1) m (R * J) _ ⌊400 * Real.log L⌋₊
    hm (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) hRL hRJ
    (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal)
    (actualWordQIndex data s R m) (actualWordPIndex data s R m)
    (actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val))
    (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m))
    (fun b => actualWordCoefficient_budget data.Q Q e (fun t => eligible t.tuple) L K step _
      (fun i j => hprime j _ (w j i).property) hL hR' hdeg _ _)
    ((prohibitedWordKeepCircuit_depth data.pairs h s _).trans (by norm_num)) hsize a l N (fun i => hl _ ((Fintype.equivFin primes).symm i).property) hN
  change |uniformAverage (fun x : Fin N => F (fun i => (a + l * x.val : ZMod (modulus i)))) -
    uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hc
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
    (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
    (fun _ => actualPaddingDegreeCut data.Q L) h
    (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) =
      scalarWalkProduct h weight n (columnTupleWord w forward padding) :=
    actualWordBoolean_integer data s Q hQ e w forward padding hprime hdisjoint label hlabel
      eligible L K (by linarith) n hR hclosed
  have hmodel : (data.residueLaw B hB).average (fun r =>
      scalarWalkProduct h weight (data.residueOrigin r) (columnTupleWord w forward padding)) =
      uniformAverage F := by
    rw [← data.residue_average_canonical hB F]
    apply congrArg (data.residueLaw B hB).average
    funext r
    rw [← hF, data.canonical_origin]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : Fin N => scalarWalkProduct h weight (a + l * x.val)
      (columnTupleWord w forward padding)) =
      (fun x : Fin N => F (fun i => (a + l * x.val : ZMod (modulus i)))) := by
    funext x
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using
      (hF (a + l * x.val)).symm
  rw [hsample]
  exact hc

end TwoPointCorrelations
end MBoundsActualAffineWordComparison

end DyadicChowlaOai007
