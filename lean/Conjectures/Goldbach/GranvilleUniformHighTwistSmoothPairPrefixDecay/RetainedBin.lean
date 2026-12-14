import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedPrefix
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedColor

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.  Two bounded weights replace Liouville.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
open Finset Filter
open scoped Classical

private lemma edge_paint_sum (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (active : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n : ℕ)
    (η : ℝ) (j : ℤ) (hh : 0 < h) (hη : η ≤ 1)
    (he : ∀ d q, active d q → numericalBinEligible L η j d q) :
    let m := (n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ)
    let F := fun a => complexTest (paint (h * Real.exp (j * η)) f g a)
    retainedPrimeEdge f g P Q Qp u active L K W extra h keep e n m =
      ∑ a : Palette, dye a *
        retainedPrimeEdge (F a) (F a) P Q Qp u active L K W extra h keep e n m := by
  dsimp only
  unfold retainedPrimeEdge retainedPairEdge
  split_ifs with hk ht
  · have hadv := numerical_advance n hh hη
      (he (∏ k, (e.1 k).val) e.2.val ht.2.2.2.2.1)
    simp only [← Nat.cast_add, Int.toNat_natCast]
    rw [mul_assoc, ← paint_sum hadv f g, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold complexTest
    ring
  all_goals simp

private lemma prefix_paint_sum (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (active : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (N : ℕ) (η : ℝ) (j : ℤ) (hh : 0 < h) (hη : η ≤ 1)
    (he : ∀ d q, active d q → numericalBinEligible L η j d q) :
    let F := fun a => complexTest (paint (h * Real.exp (j * η)) f g a)
    retainedPrimePrefix f g P Q Qp u active L K W extra h keep N =
      ∑ a : Palette, dye a *
        retainedPrimePrefix (F a) (F a) P Q Qp u active L K W extra h keep N := by
  dsimp only
  unfold retainedPrimePrefix positivePrefix
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm (s := univ) (t := range N)]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := (univ : Finset Palette))]
  exact sum_congr rfl fun e _ => edge_paint_sum f g P Q Qp u active L K W extra h keep
    e (v+1) η j hh hη he

theorem eventually_retained_bin_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h : ℕ) (_hh : 0 < h) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ j ∈ paddingBinIndices L η,
      ∀ (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ∀ f g : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      let J := primeSupplyCount W L
      let Qp := paddingPrimeSupply E L
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ‖canonicalRetainedPrefix f g h E W L (numericalBinEligible L η j) hL hW hE N‖ ≤
        324 * (3 * paddingTiltNormalizer Qp * R / L + 3 * Real.exp (-L)) := by
  obtain ⟨A, hA, hb⟩ := eventually_real_retained_bin_uniform hprime hBr
  refine ⟨A, hA, ?_⟩
  intro h hh E hE W hW
  filter_upwards [hb h hh E hE W hW] with L hb
  intro hL η hη hηone j hj N hN f g hf hg
  dsimp only
  let jbin := numericalBinEligible L η j
  let data := canonicalTraceFamily h E W L jbin hL hW hE
  let active := fun d q => (d, q) ∈ data.pairs
  have he : ∀ d q, active d q → numericalBinEligible L η j d q :=
    canonicalTraceFamily_pair_eligible h E W L jbin hL hW hE
  unfold canonicalRetainedPrefix
  dsimp only
  rw [prefix_paint_sum f g _ _ _ _ active _ _ _ _ h _ N η j hh hηone he]
  refine (norm_sum_le _ _).trans ?_
  let J := primeSupplyCount W L
  let Qp := paddingPrimeSupply E L
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let B := 3 * paddingTiltNormalizer Qp * R / L + 3 * Real.exp (-L)
  calc
    _ ≤ ∑ _ : Palette, B := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul, dye_norm, one_mul]
      exact hb hL η hη hηone jbin (numericalBinEligible_pair L η hη j hj)
        _ (paint_bound hf hg _ a) N hN
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      norm_num [Palette, B, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rfl

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
