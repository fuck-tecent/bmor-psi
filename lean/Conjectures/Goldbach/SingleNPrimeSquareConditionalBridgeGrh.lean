import Mathlib
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers
import Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.PrimeSieveL2
import Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.MajorMain

/-!
# Conditional Goldbach prime-square bridge under GRH

Formalizes `Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh`:
under Dirichlet GRH, a smooth weight `φ` supported in `[1/2, 1]` with `φ (3/4) > 0`,
and a pointwise exponential-sum bound `‖S_P(c/r + η)‖ ≤ C₁ M ((r (1 + M^2 |η|))^(-θ) + M^(-δ)) (log M)^C₂`,
for every `ε > 0`, a positive proportion of primes `l ≤ ⌊(log N)^(γ + ε)⌋₊`
(where `γ = max (1/θ + 1/2) (1/δ)`) appear in representations `N = p₁ + p₂ + 2 l^2`.
-/

namespace Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrhAux

open scoped BigOperators
open Complex MeasureTheory Finset Filter Topology
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux hiding
  e e_add e_zero e_int norm_e integral_e_int
open Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrhAux
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.PrimeSieveL2
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.MajorMain

noncomputable section

/-! ## Section 1: Circle-method identity and decomposition for `S_P_fn` -/

lemma circle_identity_SP (φ : ℝ → ℝ) (N M : ℕ) (hMN : 2 * M ^ 2 < N) :
    (intervalIntegral (fun α : ℝ =>
      P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α))
      0 1 MeasureTheory.volume).re =
    Finset.sum (Finset.Icc 1 M) (fun m =>
      (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2)) := by
  let a : ℕ → ℝ := fun n => W_fn ((n : ℝ) / (N : ℝ)) * θw n
  have hexpand' : ∀ α : ℝ,
      P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α) =
      Finset.sum (Finset.Icc 1 M) (fun m =>
        Finset.sum (Finset.Icc 1 N) (fun n₁ =>
          Finset.sum (Finset.Icc 1 N) (fun n₂ =>
            (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * (a n₁ * a n₂) : ℝ) : ℂ) *
              e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α)))) := by
    intro α
    unfold P_sum S_P_fn
    rw [sq]
    have hstep1 :
        (Finset.sum (Finset.Icc 1 N) (fun n₁ => (a n₁ : ℂ) * e ((n₁ : ℝ) * α)) *
          Finset.sum (Finset.Icc 1 N) (fun n₂ => (a n₂ : ℂ) * e ((n₂ : ℝ) * α))) *
        Finset.sum (Finset.Icc 1 M) (fun m =>
          ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            e ((m : ℝ) ^ 2 * (2 * α))) *
        e (-(N : ℝ) * α) =
        Finset.sum (Finset.Icc 1 M) (fun m =>
          (Finset.sum (Finset.Icc 1 N) (fun n₁ => (a n₁ : ℂ) * e ((n₁ : ℝ) * α)) *
            Finset.sum (Finset.Icc 1 N) (fun n₂ => (a n₂ : ℂ) * e ((n₂ : ℝ) * α))) *
          (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            e ((m : ℝ) ^ 2 * (2 * α))) *
          e (-(N : ℝ) * α)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hstep1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have heq : e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e ((m : ℝ) ^ 2 * (2 * α)) *
          e (-(N : ℝ) * α) =
        e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add, ← e_add, ← e_add]
      congr 1; push_cast; ring
    calc ((a n₁ : ℂ) * e ((n₁ : ℝ) * α)) * ((a n₂ : ℂ) * e ((n₂ : ℝ) * α)) *
            (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
              e ((m : ℝ) ^ 2 * (2 * α))) *
            e (-(N : ℝ) * α)
        = (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
              ((a n₁ : ℂ) * (a n₂ : ℂ))) *
            (e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e ((m : ℝ) ^ 2 * (2 * α)) *
              e (-(N : ℝ) * α)) := by ring
      _ = (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * (a n₁ * a n₂) : ℝ) : ℂ) *
            e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC :
      intervalIntegral (fun α : ℝ =>
        P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α))
        0 1 MeasureTheory.volume =
      ((Finset.sum (Finset.Icc 1 M) (fun m =>
        (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr fun α _ => hexpand' α]
    rw [int_finset_sum]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have h2m2 : 2 * m ^ 2 < N := by
        have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hm.2 2
        omega
      rw [int_finset_sum]
      · have hswap_inner : ∀ n₁ ∈ Finset.Icc 1 N,
            intervalIntegral (fun α : ℝ =>
              Finset.sum (Finset.Icc 1 N) (fun n₂ =>
                (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * (a n₁ * a n₂) : ℝ) : ℂ) *
                  e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α)))
              0 1 MeasureTheory.volume =
            Finset.sum (Finset.Icc 1 N) (fun n₂ =>
              intervalIntegral (fun α : ℝ =>
                (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * (a n₁ * a n₂) : ℝ) : ℂ) *
                  e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α))
                0 1 MeasureTheory.volume) := fun _ _ =>
          int_finset_sum _ fun _ _ =>
            (continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        rw [Finset.sum_congr rfl hswap_inner]
        simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
        have hinner : ∀ n₁ ∈ Finset.Icc 1 N,
            Finset.sum (Finset.Icc 1 N) (fun n₂ =>
              (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * (a n₁ * a n₂) : ℝ) : ℂ) *
                (if (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) = 0 then (1 : ℂ) else 0)) =
            if n₁ ≤ N - 2 * m ^ 2 ∧ 1 ≤ (N - 2 * m ^ 2) - n₁ then
              (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) *
                  (a n₁ * a ((N - 2 * m ^ 2) - n₁)) : ℝ) : ℂ)
            else 0 := by
          intro n₁ hn₁
          rw [Finset.mem_Icc] at hn₁
          by_cases hle : n₁ ≤ N - 2 * m ^ 2 ∧ 1 ≤ (N - 2 * m ^ 2) - n₁
          · rw [if_pos hle]
            have hn₂_mem : (N - 2 * m ^ 2) - n₁ ∈ Finset.Icc 1 N := by
              rw [Finset.mem_Icc]; omega
            rw [Finset.sum_eq_single ((N - 2 * m ^ 2) - n₁)]
            · have hcond : (n₁ : ℤ) + (((N - 2 * m ^ 2) - n₁ : ℕ) : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) = 0 := by
                have hnat : n₁ + (N - 2 * m ^ 2 - n₁) + 2 * m ^ 2 = N := by omega
                have hz : (n₁ : ℤ) + (((N - 2 * m ^ 2) - n₁ : ℕ) : ℤ) + 2 * (m : ℤ) ^ 2 = (N : ℤ) := by
                  exact_mod_cast hnat
                linarith only [hz]
              simp [hcond]
            · intro n₂ _ hne
              have hcond : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) ≠ 0 := by
                intro hz
                have hzeq : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 = (N : ℤ) := by linarith only [hz]
                have hnat : n₁ + n₂ + 2 * m ^ 2 = N := by exact_mod_cast hzeq
                exact hne (by omega)
              simp [hcond]
            · intro hnot; exact absurd hn₂_mem hnot
          · rw [if_neg hle]
            refine Finset.sum_eq_zero fun n₂ hn₂ => ?_
            rw [Finset.mem_Icc] at hn₂
            have hcond : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) ≠ 0 := by
              intro hz
              have hzeq : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 = (N : ℤ) := by linarith only [hz]
              have hnat : n₁ + n₂ + 2 * m ^ 2 = N := by exact_mod_cast hzeq
              exact hle (by omega)
            simp [hcond]
        rw [Finset.sum_congr rfl hinner]
        have hRW : (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) *
              R_W_fn W_fn N (N - 2 * m ^ 2) : ℝ) : ℂ) =
            Finset.sum (Finset.Icc 1 N) (fun n₁ =>
              if n₁ ≤ N - 2 * m ^ 2 ∧ 1 ≤ (N - 2 * m ^ 2) - n₁ then
                (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) *
                    (a n₁ * a ((N - 2 * m ^ 2) - n₁)) : ℝ) : ℂ)
              else 0) := by
          unfold R_W_fn
          rw [Finset.mul_sum, Complex.ofReal_sum]
          have hsub : Finset.Icc 1 (N - 2 * m ^ 2 - 1) ⊆ Finset.range (N - 2 * m ^ 2 + 1) := by
            intro n₁ hn₁; rw [Finset.mem_Icc] at hn₁; rw [Finset.mem_range]; omega
          have hsubN : Finset.Icc 1 (N - 2 * m ^ 2 - 1) ⊆ Finset.Icc 1 N := by
            intro n₁ hn₁; rw [Finset.mem_Icc] at hn₁ ⊢; omega
          have hzero1 : ∀ n₁ ∈ Finset.range (N - 2 * m ^ 2 + 1),
              n₁ ∉ Finset.Icc 1 (N - 2 * m ^ 2 - 1) →
              (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) *
                  (a n₁ * a ((N - 2 * m ^ 2) - n₁)) : ℝ) : ℂ) = 0 := by
            intro n₁ hn₁ hnot
            rw [Finset.mem_range] at hn₁
            rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with h0 | hhi
            · have hn0 : n₁ = 0 := by omega
              subst hn0; simp [a, θw]
            · have hdiff0 : (N - 2 * m ^ 2) - n₁ = 0 := by omega
              simp [a, θw, hdiff0]
          rw [← Finset.sum_subset hsub hzero1]
          have hzero2 : ∀ n₁ ∈ Finset.Icc 1 N, n₁ ∉ Finset.Icc 1 (N - 2 * m ^ 2 - 1) →
              (if n₁ ≤ N - 2 * m ^ 2 ∧ 1 ≤ (N - 2 * m ^ 2) - n₁ then
                (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) *
                    (a n₁ * a ((N - 2 * m ^ 2) - n₁)) : ℝ) : ℂ)
              else 0) = 0 := by
            intro n₁ hn₁ hnot
            rw [Finset.mem_Icc] at hn₁
            rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
            rw [if_neg]; omega
          rw [← Finset.sum_subset hsubN hzero2]
          refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
          rw [Finset.mem_Icc] at hn₁
          rw [if_pos (by omega)]
        exact hRW.symm
      · intro n₁ _
        exact (cont_finset_sum _ fun _ _ =>
          continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    · intro m _
      exact (cont_finset_sum _ fun _ _ => cont_finset_sum _ fun _ _ =>
        continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [hC, Complex.ofReal_re]

lemma circle_split_four_SP {φ : ℝ → ℝ} {N M R₀ R₁ : ℕ}
    (hR₁ : 1 ≤ R₁) (hR₁R₀ : R₁ ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    let M_arc : ℕ → ℝ → ℂ := fun q β =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V β
    let headMain : ℂ :=
      Finset.sum (Finset.Icc 1 R₁) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
          intervalIntegral (fun β : ℝ =>
            (M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              M_arc q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad MeasureTheory.volume))
    let tailMain : ℂ :=
      Finset.sum (Finset.Ioc R₁ R₀) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
          intervalIntegral (fun β : ℝ =>
            (M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              M_arc q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad MeasureTheory.volume))
    let replErr : ℂ :=
      Finset.sum (Finset.Icc 1 R₀) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₁ β ^ 2) *
                e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₂ β ^ 2) *
                e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-rad) rad MeasureTheory.volume))
    let δ₀ : ℝ := (R₀ : ℝ) / (4 * (M : ℝ) ^ 2)
    let majorSet : Set ℝ := ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2
    let minorSet : Set ℝ := Set.Icc δ₀ (δ₀ + 1) \ majorSet
    let minorErr : ℂ := ∫ α in minorSet, P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)
    intervalIntegral (fun α : ℝ => P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α))
      0 1 MeasureTheory.volume = headMain + tailMain + replErr + minorErr := by
  intro V M_arc headMain tailMain replErr δ₀ majorSet minorSet minorErr
  have hR₀ : 1 ≤ R₀ := hR₁.trans hR₁R₀
  let F : ℝ → ℂ := fun α => P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)
  have hFcont : Continuous F :=
    (((P_sum_continuous W_fn N).pow 2).mul
      ((S_P_continuous φ M).comp (continuous_const.mul continuous_id))).mul
      (e_continuous.comp (continuous_const.mul continuous_id))
  have hFper : Function.Periodic F 1 := by
    intro α
    dsimp only [F]
    have h1 : P_sum W_fn N (α + 1) = P_sum W_fn N α := P_sum_periodic W_fn N α
    have h2 : S_P_fn φ M (2 * (α + 1)) = S_P_fn φ M (2 * α) := by
      have harg : 2 * (α + 1) = (2 * α + 1) + 1 := by ring
      rw [harg, S_P_periodic φ M (2 * α + 1), S_P_periodic φ M (2 * α)]
    have h3 : e (-(N : ℝ) * (α + 1)) = e (-(N : ℝ) * α) := by
      have harg : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-N : ℤ) : ℝ) := by push_cast; ring
      rw [harg, e_add_int]
    rw [h1, h2, h3]
  have hsplit := major_minor_integral_split hR₀ h10 F hFcont hFper
  rw [hsplit]
  have hfull_eq : (Finset.sum (Finset.Icc 1 R₀) fun r =>
      Finset.sum ((Finset.Icc 1 r).filter fun c => Nat.Coprime c r) fun c =>
        intervalIntegral (fun β => F ((c : ℝ) / (2 * (r : ℝ)) + β) +
          F (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume) =
      (headMain + tailMain) + replErr := by
    have hIcc_union : Finset.Icc 1 R₀ = Finset.Icc 1 R₁ ∪ Finset.Ioc R₁ R₀ := by
      ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hIcc_disj : Disjoint (Finset.Icc 1 R₁) (Finset.Ioc R₁ R₀) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    have hsum_R₀ :
        Finset.sum (Finset.Icc 1 R₀) (fun r =>
          Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
            let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
            let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
            let rad : ℝ := arcRad M R₀ r
            intervalIntegral (fun β : ℝ =>
              (M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
                M_arc q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad MeasureTheory.volume)) =
        headMain + tailMain := by
      rw [hIcc_union, Finset.sum_union hIcc_disj]; rfl
    rw [← hsum_R₀, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    set q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
    set q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
    have hI₁ : Continuous (fun β : ℝ =>
        (M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
          M_arc q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) := by
      have h1 : Continuous (M_arc q₁) := M_arc_continuous W_fn N q₁
      have h2 : Continuous (M_arc q₂) := M_arc_continuous W_fn N q₂
      have he1 : Continuous (fun β : ℝ => e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) :=
        e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
      have he2 : Continuous (fun β : ℝ => e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) :=
        e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
      have hs : Continuous (fun β : ℝ => S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
        (S_P_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id))
      exact (((h1.pow 2).mul he1).add ((h2.pow 2).mul he2)).mul hs
    have hI₂ : Continuous (fun β : ℝ =>
        ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₁ β ^ 2) *
            e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
          (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₂ β ^ 2) *
            e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) := by
      have hP1 : Continuous (fun β : ℝ => P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β)) :=
        (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
      have hP2 : Continuous (fun β : ℝ => P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) :=
        (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
      have hM1 := M_arc_continuous W_fn N q₁
      have hM2 := M_arc_continuous W_fn N q₂
      have he1 : Continuous (fun β : ℝ => e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) :=
        e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
      have he2 : Continuous (fun β : ℝ => e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) :=
        e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
      have hs : Continuous (fun β : ℝ => S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
        (S_P_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id))
      exact ((((hP1.pow 2).sub (hM1.pow 2)).mul he1).add
        (((hP2.pow 2).sub (hM2.pow 2)).mul he2)).mul hs
    rw [← intervalIntegral.integral_add (hI₁.intervalIntegrable _ _) (hI₂.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun β _ => ?_
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hS2 : S_P_fn φ M (2 * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) =
        S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β) := by
      have harg : 2 * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) =
          ((c : ℝ) / (r : ℝ) + 2 * β) + 1 := by
        field_simp [hrne]; ring
      rw [harg, S_P_periodic φ M]
    have hS1 : S_P_fn φ M (2 * ((c : ℝ) / (2 * (r : ℝ)) + β)) =
        S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β) := by
      have harg : 2 * ((c : ℝ) / (2 * (r : ℝ)) + β) = (c : ℝ) / (r : ℝ) + 2 * β := by ring
      rw [harg]
    have hM1 : M_arc q₁ β = M_arc_fn W_fn N q₁ β := rfl
    have hM2 : M_arc q₂ β = M_arc_fn W_fn N q₂ β := rfl
    dsimp only [F]
    rw [hS1, hS2, hM1, hM2]; ring
  rw [hfull_eq]

/-! ## Section 2: Minor-arc bound via Dirichlet approximation -/

lemma minor_SP_bound {φ : ℝ → ℝ} {θ δ C₁ C₂ : ℝ}
    (hθ0 : 0 < θ) (hδ0 : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hSP : ∀ (M r : ℕ) (c : ℤ) (η : ℝ), 2 ≤ M → 1 ≤ r → r ≤ M → Int.gcd c r = 1 →
      |η| ≤ 1 / ((r : ℝ) * (M : ℝ)) →
      ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + η)‖ ≤
        C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |η|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
          (Real.log (M : ℝ)) ^ C₂)
    {M R₀ : ℕ} (hR₀ : 4 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {α : ℝ}
    (hα_Icc : α ∈ Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1))
    (hα_not : α ∉ ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2) :
    ‖S_P_fn φ M (2 * α)‖ ≤
      C₁ * (M : ℝ) * (((R₀ : ℝ) / 4) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂ := by
  have hR₀1 : 1 ≤ R₀ := by omega
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  obtain ⟨q_rat, hq_approx, hq_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le (2 * α) (n := M) (by omega)
  set q : ℕ := q_rat.den
  set a : ℤ := q_rat.num
  have hq1 : 1 ≤ q := q_rat.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hcop : Int.gcd a q = 1 := q_rat.reduced
  have hqcast : (q_rat : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def q_rat
  set β : ℝ := 2 * α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
    have h1 : |β| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by
      simpa [β, hqcast, q] using hq_approx
    have h2 : 1 / (((M : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      nlinarith
    exact h1.trans h2
  have h2α_eq : (a : ℝ) / (q : ℝ) + β = 2 * α := by dsimp only [β]; ring
  have hP1 := hSP M q a β hM2 hq1 hq_den hcop hβ_le
  rw [h2α_eq] at hP1
  have hden_ge : (R₀ : ℝ) / 4 ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by
    by_cases hqR : R₀ < q
    · have hqR' : (R₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqR.le
      have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 * |β| := by positivity
      nlinarith
    · push Not at hqR
      set t : ℤ := (a - 1) / (2 * (q : ℤ))
      set rem_z : ℤ := (a - 1) % (2 * (q : ℤ)) + 1
      have h2qpos : (0 : ℤ) < 2 * (q : ℤ) := by omega
      have hdiv_eq : 2 * (q : ℤ) * t + rem_z = a := by
        dsimp only [t, rem_z]
        have h := Int.mul_ediv_add_emod (a - 1) (2 * (q : ℤ))
        linarith
      have hrem_lo : 1 ≤ rem_z := by
        dsimp only [rem_z]
        have := Int.emod_nonneg (a - 1) h2qpos.ne'
        linarith
      have hrem_hi : rem_z ≤ 2 * (q : ℤ) := by
        dsimp only [rem_z]
        have := Int.emod_lt_of_pos (a - 1) h2qpos
        linarith
      set rem : ℕ := rem_z.toNat
      have hrem_eq : (rem : ℤ) = rem_z := Int.toNat_of_nonneg (by omega)
      have hrem1 : 1 ≤ rem := by omega
      have hrem2q : rem ≤ 2 * q := by omega
      have ha_int : a = 2 * (q : ℤ) * t + (rem : ℤ) := by linarith
      have ha_eq : (a : ℝ) / (2 * (q : ℝ)) = (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) := by
        have h1 : (a : ℝ) = 2 * (q : ℝ) * (t : ℝ) + (rem : ℝ) := by exact_mod_cast ha_int
        rw [h1]; field_simp [hqpos.ne']
      have hγ_le : |α - ((t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)))| ≤ 1 / (2 * (q : ℝ) * (M : ℝ)) := by
        have heq : α - ((t : ℝ) + (rem : ℝ) / (2 * (q : ℝ))) = β / 2 := by
          rw [← ha_eq]; dsimp only [β]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |β| / 2 ≤ (1 / ((q : ℝ) * (M : ℝ))) / 2 := by linarith
        calc |β| / 2 ≤ (1 / ((q : ℝ) * (M : ℝ))) / 2 := this
          _ = 1 / (2 * (q : ℝ) * (M : ℝ)) := by ring
      rcases Set.mem_Icc.mp hα_Icc with ⟨hα_lo, hα_hi⟩
      have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
      have hqR_real : (q : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hqR
      have hβ_ge : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) ≤ |β| := by
        by_cases ht0 : t = 0
        · have hc_exists : ∃ (c : ℕ) (j : Fin 2), (q, c, j) ∈ arcIndex R₀ ∧
              arcCenter q c j = (rem : ℝ) / (2 * (q : ℝ)) := by
            have hcop_rem : Nat.Coprime rem q := by
              have h1 : Int.gcd (rem : ℤ) q = 1 := by
                have h2 : a = (rem : ℤ) + (2 * t) * (q : ℤ) := by linarith
                rw [h2] at hcop
                simpa [Int.gcd_add_mul_left_right] using hcop
              simpa [Int.gcd] using h1
            by_cases hle : rem ≤ q
            · refine ⟨rem, 0, ?_, by simp [arcCenter]⟩
              rw [mem_arcIndex]; dsimp only
              exact ⟨hq1, hqR, hrem1, hle, hcop_rem⟩
            · have hsub1 : 1 ≤ rem - q := by omega
              have hsub2 : rem - q ≤ q := by omega
              refine ⟨rem - q, 1, ?_, ?_⟩
              · rw [mem_arcIndex]; dsimp only
                refine ⟨hq1, hqR, hsub1, hsub2, ?_⟩
                have hsum : (rem - q) + q = rem := by omega
                rw [← hsum] at hcop_rem
                simpa [Nat.coprime_add_self_right] using hcop_rem
              · have h10f : (1 : Fin 2) ≠ 0 := by decide
                simp only [arcCenter, h10f, ite_false]
                have : ((rem - q : ℕ) : ℝ) + (q : ℝ) = (rem : ℝ) := by
                  rw [Nat.cast_sub (by omega)]; ring
                rw [this]
          obtain ⟨c, j, hmem, hcent⟩ := hc_exists
          have hnot_arc : α ∉ arcSet M R₀ q c j := fun h =>
            hα_not (Set.mem_iUnion₂.mpr ⟨(q, c, j), hmem, h⟩)
          unfold arcSet at hnot_arc
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_arc
          have hradpos : 0 < arcRad M R₀ q := by unfold arcRad; positivity
          have hgt : arcRad M R₀ q < |α - arcCenter q c j| := by
            rcases hnot_arc with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have heq : |β| = 2 * |α - arcCenter q c j| := by
            have h1 : β = 2 * (α - arcCenter q c j) := by
              rw [show (t : ℝ) = 0 from by exact_mod_cast ht0, zero_add, ← hcent] at ha_eq
              dsimp only [β]
              rw [show (a : ℝ) / (q : ℝ) = 2 * ((a : ℝ) / (2 * (q : ℝ))) by ring, ha_eq]
              ring
            rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [heq]
          have h2rad : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) = 2 * arcRad M R₀ q := by
            unfold arcRad; ring
          linarith
        · by_cases htpos : 1 ≤ t
          · exfalso
            have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
            have hremR : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem1
            have hlo : (1 : ℝ) + 1 / (2 * (q : ℝ)) ≤ (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) := by
              have : 1 / (2 * (q : ℝ)) ≤ (rem : ℝ) / (2 * (q : ℝ)) :=
                div_le_div_of_nonneg_right hremR (by positivity)
              linarith
            have habs := (abs_le.mp hγ_le).1
            have hgap : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1 / (2 * (q : ℝ) * (M : ℝ)) < 1 / (2 * (q : ℝ)) := by
              have h1 : 1 / (2 * (q : ℝ) * (M : ℝ)) ≤ 1 / (4 * (q : ℝ)) := by
                refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
                have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
                nlinarith
              have h2 : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) < 1 / (4 * (q : ℝ)) := by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              have hhalf : 1 / (4 * (q : ℝ)) + 1 / (4 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by ring
              linarith
            linarith
          · have htneg : t ≤ -1 := by omega
            by_cases hzero : t = -1 ∧ rem = 2 * q
            · have ha0 : a = 0 := by
                rcases hzero with ⟨ht1, hrem2⟩
                rw [ht1, hrem2] at ha_int
                push_cast at ha_int; linarith
              have hβeq : β = 2 * α := by dsimp only [β]; rw [ha0]; simp
              have hδnn : (0 : ℝ) ≤ (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
              rw [hβeq, abs_of_nonneg (by linarith)]
              have h1 : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) ≤ (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) := by
                refine div_le_div_of_nonneg_left hR₀pos.le (by positivity) ?_
                have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
                nlinarith
              have h2 : (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) = 2 * ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) := by ring
              linarith
            · exfalso
              have hiz : 2 * (q : ℤ) * t + (rem : ℤ) ≤ -1 := by
                by_cases ht1 : t = -1
                · have hne : rem ≠ 2 * q := fun h => hzero ⟨ht1, h⟩
                  have hlt : (rem : ℤ) < 2 * (q : ℤ) := by omega
                  rw [ht1]; linarith
                · have ht2 : t ≤ -2 := by omega
                  have hq0z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
                  have hremz : (rem : ℤ) ≤ 2 * (q : ℤ) := by exact_mod_cast hrem2q
                  nlinarith
              have hir : 2 * (q : ℝ) * (t : ℝ) + (rem : ℝ) ≤ -1 := by exact_mod_cast hiz
              have hnum_le : (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) ≤ -(1 / (2 * (q : ℝ))) := by
                have h1 : (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) =
                    (2 * (q : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q : ℝ)) := by
                  field_simp [hqpos.ne']
                rw [h1]
                calc (2 * (q : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q : ℝ))
                    ≤ (-1 : ℝ) / (2 * (q : ℝ)) := div_le_div_of_nonneg_right hir (by positivity)
                  _ = -(1 / (2 * (q : ℝ))) := by ring
              have habs := (abs_le.mp hγ_le).2
              have hgap : 1 / (2 * (q : ℝ) * (M : ℝ)) < 1 / (2 * (q : ℝ)) := by
                refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
                have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
                have h12 := mul_le_mul_of_nonneg_left hM2r (mul_pos (by norm_num : (0 : ℝ) < 2) hqpos).le
                nlinarith only [h12, hqpos]
              have hδ0_pos : (0 : ℝ) < (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
              linarith only [habs, hnum_le, hgap, hα_lo, hδ0_pos]
      have hmul : (R₀ : ℝ) / 4 ≤ (q : ℝ) * ((M : ℝ) ^ 2 * |β|) := by
        calc (R₀ : ℝ) / 4 = (q : ℝ) * (M : ℝ) ^ 2 * ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) := by
              field_simp [hqpos.ne', hMpos.ne']
          _ ≤ (q : ℝ) * (M : ℝ) ^ 2 * |β| := mul_le_mul_of_nonneg_left hβ_ge (by positivity)
          _ = (q : ℝ) * ((M : ℝ) ^ 2 * |β|) := by ring
      calc (R₀ : ℝ) / 4 ≤ (q : ℝ) * ((M : ℝ) ^ 2 * |β|) := hmul
        _ ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by nlinarith only [hqpos]
  have hpow_le : ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) ^ (-θ) ≤ ((R₀ : ℝ) / 4) ^ (-θ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← one_div, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) θ)
      (Real.rpow_le_rpow (by positivity) hden_ge hθ0.le)
  calc ‖S_P_fn φ M (2 * α)‖
      ≤ C₁ * (M : ℝ) * (((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
          (Real.log (M : ℝ)) ^ C₂ := hP1
    _ ≤ C₁ * (M : ℝ) * (((R₀ : ℝ) / 4) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂ := by
        gcongr

lemma minor_integral_bound_SP {φ : ℝ → ℝ} {θ δ C₁ C₂ : ℝ}
    (hθ0 : 0 < θ) (hδ0 : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hSP : ∀ (M r : ℕ) (c : ℤ) (η : ℝ), 2 ≤ M → 1 ≤ r → r ≤ M → Int.gcd c r = 1 →
      |η| ≤ 1 / ((r : ℝ) * (M : ℝ)) →
      ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + η)‖ ≤
        C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |η|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
          (Real.log (M : ℝ)) ^ C₂)
    {N M R₀ : ℕ} (hN : 2 ≤ N) (hR₀ : 4 ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    let δ₀ : ℝ := (R₀ : ℝ) / (4 * (M : ℝ) ^ 2)
    let majorSet : Set ℝ := ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2
    let minorSet : Set ℝ := Set.Icc δ₀ (δ₀ + 1) \ majorSet
    ‖∫ α in minorSet, P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)‖ ≤
      (2 * C₁) * (((R₀ : ℝ) / 4) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂ *
        Real.log (N : ℝ) * ((M : ℝ) * (N : ℝ)) := by
  intro δ₀ majorSet minorSet
  have hM2 : 2 ≤ M := by omega
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  set B : ℝ := C₁ * (M : ℝ) * (((R₀ : ℝ) / 4) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂
  have hBnn : 0 ≤ B := by dsimp only [B]; positivity
  have hmin_meas : MeasurableSet minorSet :=
    measurableSet_Icc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)
  have hmin_sub : minorSet ⊆ Set.Icc δ₀ (δ₀ + 1) := Set.sdiff_subset
  have hF_cont : Continuous (fun α : ℝ => P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)) :=
    (((P_sum_continuous W_fn N).pow 2).mul
      ((S_P_continuous φ M).comp (continuous_const.mul continuous_id))).mul
      (e_continuous.comp (continuous_const.mul continuous_id))
  have hint_F_Icc : IntegrableOn
      (fun α : ℝ => P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α))
      (Set.Icc δ₀ (δ₀ + 1)) MeasureTheory.volume :=
    hF_cont.continuousOn.integrableOn_Icc
  have hint_F_min : IntegrableOn
      (fun α : ℝ => ‖P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)‖)
      minorSet MeasureTheory.volume :=
    (hint_F_Icc.mono_set hmin_sub).norm
  have hint_P_Icc : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2)
      (Set.Icc δ₀ (δ₀ + 1)) MeasureTheory.volume :=
    ((continuous_norm.comp (P_sum_continuous W_fn N)).pow 2).continuousOn.integrableOn_Icc
  have hint_P_min : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2)
      minorSet MeasureTheory.volume :=
    hint_P_Icc.mono_set hmin_sub
  have h1 : ‖∫ α in minorSet, P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)‖ ≤
      ∫ α in minorSet, ‖P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : ∫ α in minorSet, ‖P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)‖ ≤
      ∫ α in minorSet, B * ‖P_sum W_fn N α‖ ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on hint_F_min (hint_P_min.const_mul B) hmin_meas ?_
    intro α hα
    rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
    have hS := minor_SP_bound hθ0 hδ0 hC₁ hC₂ hSP hR₀ h10 hα.1 hα.2
    calc ‖P_sum W_fn N α‖ ^ 2 * ‖S_P_fn φ M (2 * α)‖
        ≤ ‖P_sum W_fn N α‖ ^ 2 * B := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ = B * ‖P_sum W_fn N α‖ ^ 2 := mul_comm _ _
  have h3 : ∫ α in minorSet, B * ‖P_sum W_fn N α‖ ^ 2 ≤
      B * ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖P_sum W_fn N α‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hBnn
    exact MeasureTheory.setIntegral_mono_set hint_P_Icc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hmin_sub)
  have h4 : ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖P_sum W_fn N α‖ ^ 2 =
      intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 MeasureTheory.volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hper : Function.Periodic (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 1 := by
      intro α; dsimp only; rw [P_sum_periodic W_fn N α]
    simpa using hper.intervalIntegral_add_eq δ₀ 0
  calc ‖∫ α in minorSet, P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)‖
      ≤ B * ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖P_sum W_fn N α‖ ^ 2 := (h1.trans h2).trans h3
    _ = B * intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 MeasureTheory.volume := by
        rw [h4]
    _ ≤ B * (2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (parseval_P_le N hN) hBnn
    _ = (2 * C₁) * (((R₀ : ℝ) / 4) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂ *
          Real.log (N : ℝ) * ((M : ℝ) * (N : ℝ)) := by dsimp only [B]; ring

/-! ## Section 3: Major-arc replacement error bound via single-scale Gallagher L2 -/

private noncomputable def termSP (C₁ C₂ θ δ : ℝ) (N M R₀ : ℕ) (p : ℕ × ℕ) : ℝ :=
  (2 * C₁ * (M : ℝ) * ((p.1 : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂) *
    intervalIntegral (fun β : ℝ => errQ N p.1 p.2 β)
      (-radQ M R₀ p.1) (radQ M R₀ p.1) MeasureTheory.volume

private lemma single_arc_repl_err_SP {φ : ℝ → ℝ} {θ δ C₁ C₂ : ℝ}
    (hθ0 : 0 < θ) (hθ12 : θ ≤ 1 / 2) (_hδ0 : 0 < δ) (hC₁ : 0 < C₁) (_hC₂ : 0 ≤ C₂)
    (hSP : ∀ (M r : ℕ) (c : ℤ) (η : ℝ), 2 ≤ M → 1 ≤ r → r ≤ M → Int.gcd c r = 1 →
      |η| ≤ 1 / ((r : ℝ) * (M : ℝ)) →
      ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + η)‖ ≤
        C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |η|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
          (Real.log (M : ℝ)) ^ C₂)
    {N M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {x : ℕ × ℕ × Fin 2} (hx : x ∈ arcIndex R₀) :
    let r := x.1
    let c := x.2.1
    let j := x.2.2
    let q := (arcRed x).1
    ‖intervalIntegral (fun β : ℝ =>
      (P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
      (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume‖ ≤
    termSP C₁ C₂ θ δ N M R₀ (arcRed x) := by
  rcases x with ⟨r, c, j⟩
  have hx' := mem_arcIndex.mp hx
  have hrp := arcRed_props hx
  dsimp only at hx' hrp ⊢
  set q : ℕ := (arcRed (r, c, j)).1
  set a : ℕ := (arcRed (r, c, j)).2
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hrad0 : 0 ≤ arcRad M R₀ r := by unfold arcRad; positivity
  have hrad_le_q : arcRad M R₀ r ≤ radQ M R₀ q := by
    unfold arcRad radQ
    have hq2r : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrp.2.2.2.2.2.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hRM : 0 < (R₀ : ℝ) * (M : ℝ) ^ 2 := by positivity
    nlinarith
  have hqr_pow : (r : ℝ) ^ (-θ) ≤ 2 * (q : ℝ) ^ (-θ) := by
    have hq2r : (q : ℝ) / 2 ≤ (r : ℝ) := by
      have : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrp.2.2.2.2.2.1
      linarith
    have h1 : (r : ℝ) ^ (-θ) ≤ ((q : ℝ) / 2) ^ (-θ) := by
      rw [Real.rpow_neg hrpos.le, Real.rpow_neg (by positivity), ← one_div, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) θ)
        (Real.rpow_le_rpow (by positivity) hq2r hθ0.le)
    have h2 : ((q : ℝ) / 2) ^ (-θ) = (2 : ℝ) ^ θ * (q : ℝ) ^ (-θ) := by
      rw [Real.div_rpow hqpos.le (by norm_num), Real.rpow_neg hqpos.le, Real.rpow_neg (by norm_num),
        div_eq_mul_inv, inv_inv, mul_comm]
    have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
      calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc (r : ℝ) ^ (-θ) ≤ (2 : ℝ) ^ θ * (q : ℝ) ^ (-θ) := h1.trans_eq h2
      _ ≤ 2 * (q : ℝ) ^ (-θ) := mul_le_mul_of_nonneg_right h2θ (Real.rpow_nonneg hqpos.le _)
  set B_q : ℝ := 2 * C₁ * (M : ℝ) * ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂
  have hBq_nn : 0 ≤ B_q := by dsimp only [B_q]; positivity
  have hpt : ∀ β ∈ Set.Icc (-arcRad M R₀ r) (arcRad M R₀ r),
      ‖(P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖ ≤
      B_q * errQ N q a β := by
    intro β hβ
    rw [Set.mem_Icc] at hβ
    have hβabs : |β| ≤ arcRad M R₀ r := abs_le.mpr hβ
    have h2β : |2 * β| ≤ 1 / ((r : ℝ) * (M : ℝ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * |β| ≤ (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) := by
        have h2r : 2 * arcRad M R₀ r = (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) := by
          unfold arcRad; ring
        linarith
      have h2 : (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) ≤ 1 / ((r : ℝ) * (M : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hrM : 0 < (r : ℝ) * (M : ℝ) := mul_pos hrpos hMpos
        nlinarith
      exact h1.trans h2
    have hcop_z : Int.gcd (c : ℤ) r = 1 := by simpa using hx'.2.2.2.2
    have hS_raw := hSP M r (c : ℤ) (2 * β) hM2 hx'.1 (by omega) hcop_z h2β
    have harg_eq : ((c : ℤ) : ℝ) / (r : ℝ) + 2 * β = (c : ℝ) / (r : ℝ) + 2 * β := by push_cast; ring
    rw [harg_eq] at hS_raw
    have h1_le : (r : ℝ) ≤ (r : ℝ) * (1 + (M : ℝ) ^ 2 * |2 * β|) := by
      have : 0 ≤ (M : ℝ) ^ 2 * |2 * β| := by positivity
      nlinarith
    have hrpow_le : ((r : ℝ) * (1 + (M : ℝ) ^ 2 * |2 * β|)) ^ (-θ) ≤ (r : ℝ) ^ (-θ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hrpos.le, ← one_div, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hrpos θ)
        (Real.rpow_le_rpow hrpos.le h1_le hθ0.le)
    have hS_le : ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖ ≤ B_q := by
      calc ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖
          ≤ C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |2 * β|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
              (Real.log (M : ℝ)) ^ C₂ := hS_raw
        _ ≤ C₁ * (M : ℝ) * (2 * (q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂ := by
            have h1 := hrpow_le.trans hqr_pow
            gcongr
        _ ≤ C₁ * (M : ℝ) * (2 * (q : ℝ) ^ (-θ) + 2 * (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂ := by
            have : (M : ℝ) ^ (-δ) ≤ 2 * (M : ℝ) ^ (-δ) := by
              have := Real.rpow_nonneg hMpos.le (-δ); linarith
            gcongr
        _ = B_q := by dsimp only [B_q]; ring
    have hdiff_le : ‖P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2‖ ≤ errQ N q a β := by
      have hcent : arcCenter r c j = (a : ℝ) / (q : ℝ) := hrp.2.2.2.2.2.2.2.1
      rw [hcent]
      set P := P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)
      set Ma := M_arc_fn W_fn N q β
      have hfac : P ^ 2 - Ma ^ 2 = (P - Ma) * ((P - Ma) + 2 * Ma) := by ring
      have htri : ‖P ^ 2 - Ma ^ 2‖ ≤ ‖P - Ma‖ * (‖P - Ma‖ + 2 * ‖Ma‖) := by
        rw [hfac, norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans_eq ?_) (norm_nonneg _)
        rw [norm_mul, Complex.norm_ofNat]
      unfold errQ
      linarith [htri]
    rw [norm_mul, norm_mul, norm_e, mul_one]
    calc ‖P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2‖ *
          ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖
        ≤ errQ N q a β * B_q := mul_le_mul hdiff_le hS_le (norm_nonneg _) (by unfold errQ; positivity)
      _ = B_q * errQ N q a β := mul_comm ..
  have hcont_err : Continuous (fun β : ℝ => errQ N q a β) := by
    have hP : Continuous (fun β : ℝ => P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)) :=
      (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
    have hM := M_arc_continuous W_fn N q
    unfold errQ
    exact ((continuous_norm.comp (hP.sub hM)).pow 2).add
      ((continuous_const.mul (continuous_norm.comp hM)).mul (continuous_norm.comp (hP.sub hM)))
  have hcont_L : Continuous (fun β : ℝ =>
      (P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) := by
    have hP : Continuous (fun β : ℝ => P_sum W_fn N (arcCenter r c j + β)) :=
      (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
    have hM := M_arc_continuous W_fn N q
    have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * (arcCenter r c j + β))) :=
      e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hS : Continuous (fun β : ℝ => S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
      (S_P_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id))
    exact (((hP.pow 2).sub (hM.pow 2)).mul hE).mul hS
  unfold termSP
  change ‖intervalIntegral (fun β : ℝ =>
      (P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
      (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume‖ ≤
    B_q * intervalIntegral (fun β : ℝ => errQ N q a β) (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume
  calc ‖intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c j + β)) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume‖
      ≤ intervalIntegral (fun β : ℝ =>
          ‖(P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c j + β)) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖)
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ intervalIntegral (fun β : ℝ => B_q * errQ N q a β)
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume :=
        intervalIntegral.integral_mono_on (by linarith) ((continuous_norm.comp hcont_L).intervalIntegrable _ _)
          ((continuous_const.mul hcont_err).intervalIntegrable _ _) hpt
    _ = B_q * intervalIntegral (fun β : ℝ => errQ N q a β)
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ B_q * intervalIntegral (fun β : ℝ => errQ N q a β)
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume := by
        refine mul_le_mul_of_nonneg_left ?_ hBq_nn
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
          (hcont_err.intervalIntegrable _ _)
        exact Filter.Eventually.of_forall fun β => by unfold errQ; positivity

private lemma per_q_repl_err_SP {θ δ C₁ C₂ C_gal : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hCgal : 0 < C_gal)
    {N M R₀ q : ℕ} (hN2 : 2 ≤ N) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (h8MN : 8 * M ^ 2 ≤ N) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * R₀)
    (hGalQ : intervalIntegral (fun β : ℝ =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
        (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume ≤
      C_gal * (q : ℝ) * radQ M R₀ q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a => termSP C₁ C₂ θ δ N M R₀ (q, a)) ≤
    ((C₁ * C_gal / 2) * (Real.log (M : ℝ)) ^ C₂ * ((R₀ : ℝ) / (M : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) *
      ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) +
    (2 * C₁ * Real.sqrt C_gal * (Real.log (M : ℝ)) ^ C₂ * (N : ℝ) * Real.log (N : ℝ) * Real.sqrt (R₀ : ℝ)) *
      (((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) / Real.sqrt (Nat.totient q : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hrad0 : 0 ≤ radQ M R₀ q := by unfold radQ; positivity
  have hrad_half : radQ M R₀ q ≤ 1 / 2 := by
    unfold radQ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    nlinarith
  set S_a := (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)
  set B_q : ℝ := 2 * C₁ * (M : ℝ) * ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂
  have hBq_nn : 0 ≤ B_q := by dsimp only [B_q]; positivity
  have hsum_eq :
      Finset.sum S_a (fun a => termSP C₁ C₂ θ δ N M R₀ (q, a)) =
      B_q * (intervalIntegral (fun β =>
        Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume +
        Finset.sum S_a (fun a =>
          2 * intervalIntegral (fun β => ‖M_arc_fn W_fn N q β‖ *
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume)) := by
    unfold termSP
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    have hquad_int :
        intervalIntegral (fun β =>
          Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume =
        Finset.sum S_a (fun a =>
          intervalIntegral (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) := by
      refine int_finset_sum S_a fun a _ => ?_
      have hP : Continuous (fun β : ℝ => P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)) :=
        (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
      exact ((continuous_norm.comp (hP.sub (M_arc_continuous W_fn N q))).pow 2).intervalIntegrable _ _
    rw [hquad_int, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hP : Continuous (fun β : ℝ => P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)) :=
      (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
    have hM := M_arc_continuous W_fn N q
    have hC1 : Continuous (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) :=
      (continuous_norm.comp (hP.sub hM)).pow 2
    have hC2' : Continuous (fun β => 2 * ‖M_arc_fn W_fn N q β‖ *
        ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖) :=
      (continuous_const.mul (continuous_norm.comp hM)).mul (continuous_norm.comp (hP.sub hM))
    have hC3 : Continuous (fun β => ‖M_arc_fn W_fn N q β‖ *
        ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖) :=
      (continuous_norm.comp hM).mul (continuous_norm.comp (hP.sub hM))
    unfold errQ
    rw [intervalIntegral.integral_add (hC1.intervalIntegrable _ _) (hC2'.intervalIntegrable _ _)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => by ring
  have hIquad_le :
      intervalIntegral (fun β =>
        Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
        (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume ≤
      (C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc _ ≤ C_gal * (q : ℝ) * radQ M R₀ q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hGalQ
      _ = (C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          unfold radQ; field_simp [hqpos.ne', hMpos.ne']
  have hIcross_le :
      Finset.sum S_a (fun a =>
        2 * intervalIntegral (fun β => ‖M_arc_fn W_fn N q β‖ *
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) ≤
      Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ) * Real.sqrt (R₀ : ℝ) /
        ((M : ℝ) * Real.sqrt (Nat.totient q : ℝ))) := by
    have hcs_a : ∀ a ∈ S_a,
        intervalIntegral (fun β => ‖M_arc_fn W_fn N q β‖ *
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume ≤
        Real.sqrt (intervalIntegral (fun β => ‖M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) *
          Real.sqrt (intervalIntegral (fun β =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) := by
      intro a _
      have hP : Continuous (fun β : ℝ => P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)) :=
        (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
      exact integral_mul_le_sqrt_mul_sqrt (by linarith)
        (fun β => ‖M_arc_fn W_fn N q β‖)
        (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)
        (continuous_norm.comp (M_arc_continuous W_fn N q))
        (continuous_norm.comp (hP.sub (M_arc_continuous W_fn N q)))
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    set A0 := Real.sqrt (intervalIntegral (fun β => ‖M_arc_fn W_fn N q β‖ ^ 2)
      (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume)
    have hMarc_le : A0 ≤ Real.sqrt ((N : ℝ) / (Nat.totient q : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (parseval_Marc_le N q hq1 (radQ M R₀ q) hrad0 hrad_half)
    have hsum_cs :
        (Finset.sum S_a (fun a => Real.sqrt (intervalIntegral (fun β =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume))) ^ 2 ≤
        (S_a.card : ℝ) *
          Finset.sum S_a (fun a => intervalIntegral (fun β =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S_a (fun _ => (1 : ℝ)) (fun a =>
        Real.sqrt (intervalIntegral (fun β =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume))
      have hsq : ∀ a ∈ S_a,
          (Real.sqrt (intervalIntegral (fun β =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume)) ^ 2 =
          intervalIntegral (fun β =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume := by
        intro a _
        refine Real.sq_sqrt (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _)
      simpa [Finset.sum_const, nsmul_eq_mul, Finset.sum_congr rfl hsq] using h
    have hcard_Sa : (S_a.card : ℝ) = (Nat.totient q : ℝ) := by
      exact_mod_cast card_coprime_Icc q hq1
    have hsum_quad_eq :
        Finset.sum S_a (fun a => intervalIntegral (fun β =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) =
        intervalIntegral (fun β =>
          Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume := by
      symm
      refine int_finset_sum S_a fun a _ => ?_
      have hP : Continuous (fun β : ℝ => P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)) :=
        (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
      exact ((continuous_norm.comp (hP.sub (M_arc_continuous W_fn N q))).pow 2).intervalIntegrable _ _
    have hsum_sqrt_le :
        Finset.sum S_a (fun a => Real.sqrt (intervalIntegral (fun β =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
          (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume)) ≤
        Real.sqrt ((Nat.totient q : ℝ) *
          ((C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
      have hsq1 :
          (Finset.sum S_a (fun a => Real.sqrt (intervalIntegral (fun β =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume))) ^ 2 ≤
          (Nat.totient q : ℝ) *
            ((C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        calc (Finset.sum S_a (fun a => Real.sqrt (intervalIntegral (fun β =>
                ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
                (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume))) ^ 2
            ≤ (S_a.card : ℝ) * Finset.sum S_a (fun a => intervalIntegral (fun β =>
                ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
                (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) := hsum_cs
          _ = (Nat.totient q : ℝ) * intervalIntegral (fun β =>
                Finset.sum S_a (fun a =>
                  ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
                (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume := by
              rw [hcard_Sa, hsum_quad_eq]
          _ ≤ (Nat.totient q : ℝ) * ((C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hIquad_le hphipos.le
      exact Real.le_sqrt_of_sq_le hsq1
    have hprod_simp :
        2 * Real.sqrt ((N : ℝ) / (Nat.totient q : ℝ) ^ 2) *
          Real.sqrt ((Nat.totient q : ℝ) *
            ((C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) =
        Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ) * Real.sqrt (R₀ : ℝ) /
          ((M : ℝ) * Real.sqrt (Nat.totient q : ℝ))) := by
      rw [Real.sqrt_div (Nat.cast_nonneg N), Real.sqrt_sq hphipos.le,
        Real.sqrt_mul hphipos.le, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_div hCgal.le, Real.sqrt_div hR₀pos.le,
        Real.sqrt_sq hMpos.le, Real.sqrt_sq hlogN_nn]
      have hsq4 : Real.sqrt 4 = 2 := by norm_num
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
      have hsqphi : Real.sqrt (Nat.totient q : ℝ) * Real.sqrt (Nat.totient q : ℝ) = (Nat.totient q : ℝ) :=
        Real.mul_self_sqrt hphipos.le
      have hne1 : Real.sqrt (Nat.totient q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphipos).ne'
      rw [hsq4]
      field_simp [hphipos.ne', hne1, hMpos.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hphipos.le]; ring
    calc Finset.sum S_a (fun a => 2 * intervalIntegral _ (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume)
        ≤ Finset.sum S_a (fun a => 2 * (A0 * Real.sqrt (intervalIntegral (fun β =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume))) :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hcs_a a ha) (by norm_num)
      _ = 2 * A0 * Finset.sum S_a (fun a => Real.sqrt (intervalIntegral (fun β =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume)) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ ≤ 2 * Real.sqrt ((N : ℝ) / (Nat.totient q : ℝ) ^ 2) *
            Real.sqrt ((Nat.totient q : ℝ) *
              ((C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMarc_le (by norm_num)) hsum_sqrt_le
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
      _ = _ := hprod_simp
  rw [hsum_eq]
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hIquad_le hIcross_le) hBq_nn
  calc B_q * _ ≤ B_q * ((C_gal / 4) * ((R₀ : ℝ) / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ) * Real.sqrt (R₀ : ℝ) /
          ((M : ℝ) * Real.sqrt (Nat.totient q : ℝ)))) := hcomb
    _ = ((C₁ * C_gal / 2) * (Real.log (M : ℝ)) ^ C₂ * ((R₀ : ℝ) / (M : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) *
          ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) +
        (2 * C₁ * Real.sqrt C_gal * (Real.log (M : ℝ)) ^ C₂ * (N : ℝ) * Real.log (N : ℝ) * Real.sqrt (R₀ : ℝ)) *
          (((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) / Real.sqrt (Nat.totient q : ℝ)) := by
        dsimp only [B_q]
        field_simp [hMpos.ne', (Real.sqrt_pos.mpr hphipos).ne']; ring

lemma major_arc_replacement_error_SP {φ : ℝ → ℝ} {θ δ C₁ C₂ C_gal K_s : ℝ}
    (hθ0 : 0 < θ) (hθ12 : θ ≤ 1 / 2) (hδ0 : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hCgal : 0 < C_gal) (hKs : 1 ≤ K_s)
    (hTotSqrt : ∀ q : ℕ, 1 ≤ q → 1 / Real.sqrt (Nat.totient q : ℝ) ≤ K_s * (q : ℝ) ^ (-(1 / 2 : ℝ) + θ / 4))
    (hSP : ∀ (M r : ℕ) (c : ℤ) (η : ℝ), 2 ≤ M → 1 ≤ r → r ≤ M → Int.gcd c r = 1 →
      |η| ≤ 1 / ((r : ℝ) * (M : ℝ)) →
      ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + η)‖ ≤
        C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |η|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
          (Real.log (M : ℝ)) ^ C₂)
    {N M R₀ : ℕ} (hN2 : 2 ≤ N) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) (h8MN : 8 * M ^ 2 ≤ N)
    (hGalN : ∀ (q : ℕ) (Δ : ℝ), 1 ≤ q → q ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
        (-Δ) Δ MeasureTheory.volume ≤
      C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    ‖Finset.sum (Finset.Icc 1 R₀) (fun r =>
      Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₁ β ^ 2) *
              e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₂ β ^ 2) *
              e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad MeasureTheory.volume))‖ ≤
      (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
        ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
        ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) *
        (N : ℝ) * Real.log (N : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let qaSet : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (2 * R₀)).biUnion fun q =>
      ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a => (q, a)
  have htri1 :
      ‖Finset.sum (Finset.Icc 1 R₀) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₁ β ^ 2) *
                e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₂ β ^ 2) *
                e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-rad) rad MeasureTheory.volume))‖ ≤
      Finset.sum (arcIndex R₀) (fun x => termSP C₁ C₂ θ δ N M R₀ (arcRed x)) := by
    rw [sum_arcIndex_nested]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    have hsplit_pair :
        intervalIntegral (fun β : ℝ =>
          ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              M_arc_fn W_fn N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2) *
              e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              M_arc_fn W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2) *
              e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume =
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N (arcCenter r c 0 + β) ^ 2 -
            M_arc_fn W_fn N (arcRed (r, c, 0)).1 β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c 0 + β)) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume +
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N (arcCenter r c 1 + β) ^ 2 -
            M_arc_fn W_fn N (arcRed (r, c, 1)).1 β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c 1 + β)) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume := by
      have h0mem : (r, c, (0 : Fin 2)) ∈ arcIndex R₀ := by
        rw [mem_arcIndex]; exact ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
          (Finset.mem_filter.mp hc).2⟩
      have h1mem : (r, c, (1 : Fin 2)) ∈ arcIndex R₀ := by
        rw [mem_arcIndex]; exact ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
          (Finset.mem_filter.mp hc).2⟩
      have hq0 : (arcRed (r, c, (0 : Fin 2))).1 = (2 * r) / Nat.gcd c (2 * r) :=
        (arcRed_props h0mem).2.2.2.2.2.2.2.2
      have hq1 : (arcRed (r, c, (1 : Fin 2))).1 = (2 * r) / Nat.gcd (c + r) (2 * r) :=
        (arcRed_props h1mem).2.2.2.2.2.2.2.2
      have hc0 : arcCenter r c 0 = (c : ℝ) / (2 * (r : ℝ)) := by simp [arcCenter]
      have hc1 : arcCenter r c 1 = ((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) := by simp [arcCenter]
      have hC0 : Continuous (fun β : ℝ =>
          (P_sum W_fn N (arcCenter r c 0 + β) ^ 2 -
            M_arc_fn W_fn N (arcRed (r, c, 0)).1 β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c 0 + β)) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
        (((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).pow 2).sub
          ((M_arc_continuous W_fn N _).pow 2)).mul
          (e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).mul
          ((S_P_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id)))
      have hC1 : Continuous (fun β : ℝ =>
          (P_sum W_fn N (arcCenter r c 1 + β) ^ 2 -
            M_arc_fn W_fn N (arcRed (r, c, 1)).1 β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c 1 + β)) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
        (((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).pow 2).sub
          ((M_arc_continuous W_fn N _).pow 2)).mul
          (e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).mul
          ((S_P_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id)))
      rw [← intervalIntegral.integral_add (hC0.intervalIntegrable _ _) (hC1.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun β _ => ?_
      rw [hq0, hq1, hc0, hc1]; ring
    rw [hsplit_pair]
    have h0mem : (r, c, (0 : Fin 2)) ∈ arcIndex R₀ := by
      rw [mem_arcIndex]; exact ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
        (Finset.mem_filter.mp hc).2⟩
    have h1mem : (r, c, (1 : Fin 2)) ∈ arcIndex R₀ := by
      rw [mem_arcIndex]; exact ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
        (Finset.mem_filter.mp hc).2⟩
    have hle0 := single_arc_repl_err_SP (N := N) hθ0 hθ12 hδ0 hC₁ hC₂ hSP hR₀ h10 h0mem
    have hle1 := single_arc_repl_err_SP (N := N) hθ0 hθ12 hδ0 hC₁ hC₂ hSP hR₀ h10 h1mem
    dsimp only at hle0 hle1
    exact (norm_add_le _ _).trans (add_le_add hle0 hle1)
  have himage_sub : (arcIndex R₀).image arcRed ⊆ qaSet := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨x, hx, rfl⟩
    have hrp := arcRed_props hx
    dsimp only [qaSet]
    rw [Finset.mem_biUnion]
    exact ⟨(arcRed x).1, Finset.mem_Icc.mpr ⟨hrp.1, hrp.2.1⟩,
      Finset.mem_image.mpr ⟨(arcRed x).2,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.2.2.1, hrp.2.2.2.1⟩, hrp.2.2.2.2.1⟩,
        by ext <;> rfl⟩⟩
  have hterm_nn : ∀ p ∈ qaSet, 0 ≤ termSP C₁ C₂ θ δ N M R₀ p := fun p _ => by
    unfold termSP
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ?_ fun _ _ => by unfold errQ; positivity)
    unfold radQ; linarith [show (0 : ℝ) ≤ (R₀ : ℝ) / (4 * (p.1 : ℝ) * (M : ℝ) ^ 2) by positivity]
  have hsum_img : Finset.sum (arcIndex R₀) (fun x => termSP C₁ C₂ θ δ N M R₀ (arcRed x)) ≤
      Finset.sum qaSet (fun p => termSP C₁ C₂ θ δ N M R₀ p) := by
    rw [← Finset.sum_image (fun x hx y hy heq => arcRed_injOn hx hy heq)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himage_sub fun p hp _ => hterm_nn p hp
  have hqa_split :
      Finset.sum qaSet (fun p => termSP C₁ C₂ θ δ N M R₀ p) =
      Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          termSP C₁ C₂ θ δ N M R₀ (q, a))) := by
    dsimp only [qaSet]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => congrArg Prod.snd h)]
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_image] at hz₁ hz₂
      rcases hz₁ with ⟨_, _, rfl⟩
      rcases hz₂ with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hper_q : ∀ q ∈ Finset.Icc 1 (2 * R₀),
      Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
        (fun a => termSP C₁ C₂ θ δ N M R₀ (q, a)) ≤
      ((C₁ * C_gal / 2) * (Real.log (M : ℝ)) ^ C₂ * ((R₀ : ℝ) / (M : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) *
        ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) +
      (2 * C₁ * Real.sqrt C_gal * (Real.log (M : ℝ)) ^ C₂ * (N : ℝ) * Real.log (N : ℝ) * Real.sqrt (R₀ : ℝ)) *
        (K_s * ((q : ℝ) ^ (-1 / 2 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (q : ℝ) ^ (-1 / 2 + θ / 4))) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hΔ1 : 1 / (N : ℝ) ≤ radQ M R₀ q := by
      unfold radQ
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 4 * (q : ℝ) * (M : ℝ) ^ 2 ≤ 8 * (R₀ : ℝ) * (M : ℝ) ^ 2 := by
        have hqR : (q : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hq2
        nlinarith [sq_nonneg (M : ℝ)]
      have h2 : 8 * (M : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h8MN
      calc (1 : ℝ) * (4 * (q : ℝ) * (M : ℝ) ^ 2) = 4 * (q : ℝ) * (M : ℝ) ^ 2 := one_mul _
        _ ≤ 8 * (R₀ : ℝ) * (M : ℝ) ^ 2 := h1
        _ = (R₀ : ℝ) * (8 * (M : ℝ) ^ 2) := by ring
        _ ≤ (R₀ : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h2 hR₀pos.le
    have hΔ2 : radQ M R₀ q ≤ 1 / (2 * (q : ℝ)) := by
      unfold radQ
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      calc (R₀ : ℝ) * (2 * (q : ℝ)) ≤ ((M : ℝ) / 10) * (2 * (q : ℝ)) := by gcongr; linarith
        _ = (q : ℝ) * (M : ℝ) / 5 := by ring
        _ ≤ (q : ℝ) * ((M : ℝ) * (M : ℝ)) / 5 := by
            gcongr; exact le_mul_of_one_le_right (by positivity) hM1R
        _ ≤ 1 * (4 * (q : ℝ) * (M : ℝ) ^ 2) := by
            rw [← sq]; linarith [show 0 ≤ (q : ℝ) * (M : ℝ) ^ 2 by positivity]
    have hpq := per_q_repl_err_SP (θ := θ) (δ := δ) hC₁ hC₂ hCgal hN2 hR₀ h10 h8MN hq1 hq2
      (hGalN q (radQ M R₀ q) hq1 hq2 hΔ1 hΔ2)
    have htot := hTotSqrt q hq1
    have hinv_le : ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) / Real.sqrt (Nat.totient q : ℝ) ≤
        K_s * ((q : ℝ) ^ (-1 / 2 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (q : ℝ) ^ (-1 / 2 + θ / 4)) := by
      have h1 : ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) / Real.sqrt (Nat.totient q : ℝ) ≤
          ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (K_s * (q : ℝ) ^ (-(1 / 2 : ℝ) + θ / 4)) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left htot (by positivity)
      have h2 : (q : ℝ) ^ (-θ) * (q : ℝ) ^ (-(1 / 2 : ℝ) + θ / 4) = (q : ℝ) ^ (-1 / 2 - 3 * θ / 4) := by
        rw [← Real.rpow_add hqpos]; congr 1; ring
      have h3 : (q : ℝ) ^ (-(1 / 2 : ℝ) + θ / 4) = (q : ℝ) ^ (-1 / 2 + θ / 4) := by
        congr 1; ring
      calc _ ≤ ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (K_s * (q : ℝ) ^ (-(1 / 2 : ℝ) + θ / 4)) := h1
        _ = K_s * ((q : ℝ) ^ (-θ) * (q : ℝ) ^ (-(1 / 2 : ℝ) + θ / 4) +
              (M : ℝ) ^ (-δ) * (q : ℝ) ^ (-(1 / 2 : ℝ) + θ / 4)) := by ring
        _ = K_s * ((q : ℝ) ^ (-1 / 2 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (q : ℝ) ^ (-1 / 2 + θ / 4)) := by
            rw [h2, h3]
    calc _ ≤ _ := hpq
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv_le (by positivity))
  have hsum_q1 : ∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-θ) ≤ 4 * (R₀ : ℝ) ^ (1 - θ) := by
    have hrw : ∀ q : ℕ, (q : ℝ) ^ (-θ) = (q : ℝ) ^ (-1 + (1 - θ)) := fun q => by
      congr 1; ring
    simp_rw [hrw]
    have hsum := sum_rpow_neg_one_add (α := 1 - θ) (by linarith) (by linarith) (2 * R₀)
    have h1θ_le : (1 / (1 - θ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2pow : ((2 * R₀ : ℕ) : ℝ) ^ (1 - θ) ≤ 2 * (R₀ : ℝ) ^ (1 - θ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg R₀)]
      have h21 : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - θ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h21 (Real.rpow_nonneg (Nat.cast_nonneg R₀) _)
    calc ∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-1 + (1 - θ))
        ≤ (1 / (1 - θ)) * ((2 * R₀ : ℕ) : ℝ) ^ (1 - θ) := hsum
      _ ≤ 2 * (2 * (R₀ : ℝ) ^ (1 - θ)) := mul_le_mul h1θ_le h2pow (by positivity) (by norm_num)
      _ = 4 * (R₀ : ℝ) ^ (1 - θ) := by ring
  have hsum_q2 : ∑ q ∈ Finset.Icc 1 (2 * R₀), (M : ℝ) ^ (-δ) = 2 * (R₀ : ℝ) * (M : ℝ) ^ (-δ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have : 2 * R₀ + 1 - 1 = 2 * R₀ := by omega
    rw [this]; push_cast; ring
  have hsum_q3 : ∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-1 / 2 - 3 * θ / 4) ≤
      16 * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) := by
    have hrw : ∀ q : ℕ, (q : ℝ) ^ (-1 / 2 - 3 * θ / 4) = (q : ℝ) ^ (-1 + (1 / 2 - 3 * θ / 4)) := fun q => by
      congr 1; ring
    simp_rw [hrw]
    have hsum := sum_rpow_neg_one_add (α := 1 / 2 - 3 * θ / 4) (by linarith) (by linarith) (2 * R₀)
    have hc_le : (1 / (1 / 2 - 3 * θ / 4) : ℝ) ≤ 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2pow : ((2 * R₀ : ℕ) : ℝ) ^ (1 / 2 - 3 * θ / 4) ≤ 2 * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg R₀)]
      have h21 : (2 : ℝ) ^ (1 / 2 - 3 * θ / 4) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 - 3 * θ / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h21 (Real.rpow_nonneg (Nat.cast_nonneg R₀) _)
    calc ∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-1 + (1 / 2 - 3 * θ / 4))
        ≤ (1 / (1 / 2 - 3 * θ / 4)) * ((2 * R₀ : ℕ) : ℝ) ^ (1 / 2 - 3 * θ / 4) := hsum
      _ ≤ 8 * (2 * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4)) := mul_le_mul hc_le h2pow (by positivity) (by norm_num)
      _ = 16 * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) := by ring
  have hsum_q4 : ∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-1 / 2 + θ / 4) ≤
      4 * (R₀ : ℝ) ^ (1 / 2 + θ / 4) := by
    have hrw : ∀ q : ℕ, (q : ℝ) ^ (-1 / 2 + θ / 4) = (q : ℝ) ^ (-1 + (1 / 2 + θ / 4)) := fun q => by
      congr 1; ring
    simp_rw [hrw]
    have hsum := sum_rpow_neg_one_add (α := 1 / 2 + θ / 4) (by linarith) (by linarith) (2 * R₀)
    have hc_le : (1 / (1 / 2 + θ / 4) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2pow : ((2 * R₀ : ℕ) : ℝ) ^ (1 / 2 + θ / 4) ≤ 2 * (R₀ : ℝ) ^ (1 / 2 + θ / 4) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg R₀)]
      have h21 : (2 : ℝ) ^ (1 / 2 + θ / 4) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 + θ / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h21 (Real.rpow_nonneg (Nat.cast_nonneg R₀) _)
    calc ∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-1 + (1 / 2 + θ / 4))
        ≤ (1 / (1 / 2 + θ / 4)) * ((2 * R₀ : ℕ) : ℝ) ^ (1 / 2 + θ / 4) := hsum
      _ ≤ 2 * (2 * (R₀ : ℝ) ^ (1 / 2 + θ / 4)) := mul_le_mul hc_le h2pow (by positivity) (by norm_num)
      _ = 4 * (R₀ : ℝ) ^ (1 / 2 + θ / 4) := by ring
  set A₁ : ℝ := (C₁ * C_gal / 2) * (Real.log (M : ℝ)) ^ C₂ * ((R₀ : ℝ) / (M : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  set A₂ : ℝ := 2 * C₁ * Real.sqrt C_gal * (Real.log (M : ℝ)) ^ C₂ * (N : ℝ) * Real.log (N : ℝ) * Real.sqrt (R₀ : ℝ)
  have hA₁_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hquad_pow : (R₀ : ℝ) * (R₀ : ℝ) ^ (1 - θ) = (R₀ : ℝ) ^ (2 - θ) := by
    calc (R₀ : ℝ) * (R₀ : ℝ) ^ (1 - θ) = (R₀ : ℝ) ^ (1 : ℝ) * (R₀ : ℝ) ^ (1 - θ) := by rw [Real.rpow_one]
      _ = (R₀ : ℝ) ^ (1 + (1 - θ)) := (Real.rpow_add hR₀pos ..).symm
      _ = (R₀ : ℝ) ^ (2 - θ) := by congr 1; ring
  have hcross_pow1 : Real.sqrt (R₀ : ℝ) * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) = (R₀ : ℝ) ^ (1 - 3 * θ / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR₀pos]; congr 1; ring
  have hcross_pow2 : Real.sqrt (R₀ : ℝ) * (R₀ : ℝ) ^ (1 / 2 + θ / 4) = (R₀ : ℝ) ^ (1 + θ / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR₀pos]; congr 1; ring
  calc ‖Finset.sum (Finset.Icc 1 R₀) _‖
      ≤ Finset.sum (arcIndex R₀) (fun x => termSP C₁ C₂ θ δ N M R₀ (arcRed x)) := htri1
    _ ≤ Finset.sum qaSet (fun p => termSP C₁ C₂ θ δ N M R₀ p) := hsum_img
    _ = Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
          Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
            termSP C₁ C₂ θ δ N M R₀ (q, a))) := hqa_split
    _ ≤ Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
          A₁ * ((q : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) +
          A₂ * (K_s * ((q : ℝ) ^ (-1 / 2 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (q : ℝ) ^ (-1 / 2 + θ / 4)))) :=
        Finset.sum_le_sum hper_q
    _ = A₁ * ((∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-θ)) +
            ∑ q ∈ Finset.Icc 1 (2 * R₀), (M : ℝ) ^ (-δ)) +
          A₂ * K_s * ((∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-1 / 2 - 3 * θ / 4)) +
            (M : ℝ) ^ (-δ) * ∑ q ∈ Finset.Icc 1 (2 * R₀), (q : ℝ) ^ (-1 / 2 + θ / 4)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ A₁ * (4 * (R₀ : ℝ) ^ (1 - θ) + 2 * (R₀ : ℝ) * (M : ℝ) ^ (-δ)) +
          A₂ * K_s * (16 * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) +
            (M : ℝ) ^ (-δ) * (4 * (R₀ : ℝ) ^ (1 / 2 + θ / 4))) := by
        rw [hsum_q2]
        have ha := add_le_add hsum_q1 (le_rfl : 2 * (R₀ : ℝ) * (M : ℝ) ^ (-δ) ≤ _)
        have hb := add_le_add hsum_q3 (mul_le_mul_of_nonneg_left hsum_q4 (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ (-δ)))
        exact add_le_add (mul_le_mul_of_nonneg_left ha hA₁_nn) (mul_le_mul_of_nonneg_left hb (by positivity))
    _ ≤ A₁ * (4 * ((R₀ : ℝ) ^ (1 - θ) + (R₀ : ℝ) * (M : ℝ) ^ (-δ))) +
          A₂ * K_s * (16 * ((R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) +
            (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 / 2 + θ / 4))) := by
        have h1 : 2 * (R₀ : ℝ) * (M : ℝ) ^ (-δ) ≤ 4 * (R₀ : ℝ) * (M : ℝ) ^ (-δ) := by
          have : 0 ≤ (R₀ : ℝ) * (M : ℝ) ^ (-δ) := by positivity
          linarith
        have h2 : (M : ℝ) ^ (-δ) * (4 * (R₀ : ℝ) ^ (1 / 2 + θ / 4)) ≤
            16 * ((M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 / 2 + θ / 4)) := by
          have : 0 ≤ (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 / 2 + θ / 4) := by positivity
          linarith
        have h3 : 4 * (R₀ : ℝ) ^ (1 - θ) + 2 * (R₀ : ℝ) * (M : ℝ) ^ (-δ) ≤
            4 * ((R₀ : ℝ) ^ (1 - θ) + (R₀ : ℝ) * (M : ℝ) ^ (-δ)) := by linarith [h1]
        have h4 : 16 * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (4 * (R₀ : ℝ) ^ (1 / 2 + θ / 4)) ≤
            16 * ((R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 / 2 + θ / 4)) := by linarith [h2]
        exact add_le_add (mul_le_mul_of_nonneg_left h3 hA₁_nn) (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
          ((R₀ : ℝ) * (R₀ : ℝ) ^ (1 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) *
          (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
        (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
          (Real.sqrt (R₀ : ℝ) * (R₀ : ℝ) ^ (1 / 2 - 3 * θ / 4) +
            (M : ℝ) ^ (-δ) * (Real.sqrt (R₀ : ℝ) * (R₀ : ℝ) ^ (1 / 2 + θ / 4))) *
          (N : ℝ) * Real.log (N : ℝ) := by
        dsimp only [A₁, A₂]; ring
    _ = _ := by rw [hquad_pow, hcross_pow1, hcross_pow2]

/-! ## Section 4: Asymptotic parameter regime and main assembly -/

private lemma rpow_eventually_log_bound (a : ℝ) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ a ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
  have ht := (tendsto_log_rpow_div_rpow a (1 / 20 : ℝ) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 16] with N hlt h16
  have hNpos : (0 : ℝ) < (N : ℝ) ^ (1 / 20 : ℝ) := by positivity
  exact ((div_lt_one hNpos).mp hlt).le

private lemma ev_tail_bound_lemma {θ δ C₁ C₂ K_tot cW cφ γ ε α_exp β_exp ε₀ : ℝ}
    (hθ0 : 0 < θ) (hθ12 : θ ≤ 1 / 2) (hδpos : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hK_tot : 0 < K_tot) (hcW : 0 < cW) (hcφ : 0 < cφ) (hε : 0 < ε)
    (hε₀_pos : 0 < ε₀) (hε₀_1 : ε₀ ≤ 1) (hγ_52 : 5 / 2 ≤ γ) (hδγ : 1 ≤ δ * γ)
    (hα_def : α_exp = 1 / θ + ε₀ / 3) (hβ_def : β_exp = (2 * C₂ + 2) / θ) :
    ∀ᶠ N : ℕ in atTop,
      (4 * K_tot * C₁ / θ) *
        ((((Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2)) *
        ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂) ≤ cW * cφ / 36 := by
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  have hlog_pow_tend : ∀ a b : ℝ, 0 < b →
      Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ a / (Real.log (N : ℝ)) ^ b) atTop (𝓝 0) :=
    fun a b hb => (tendsto_log_rpow_div_rpow a b hb).comp ht_log
  have hα_pos : 0 < α_exp := by rw [hα_def]; positivity
  have h1 : Tendsto (fun N : ℕ =>
      (4 * K_tot * C₁ / θ) * ((Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) * 1 +
        2 ^ δ * (2 ^ (θ / 2)) * ((γ + ε) ^ C₂) * (Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)))
      atTop (𝓝 0) := by
    have ha : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp ht_ll
    have hb : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ))
        atTop (𝓝 0) := hlog_pow_tend C₂ (5 / 12) (by norm_num)
    have hc := ((ha.mul_const (1 : ℝ)).add (hb.const_mul (2 ^ δ * (2 ^ (θ / 2)) * ((γ + ε) ^ C₂)))).const_mul
      (4 * K_tot * C₁ / θ)
    simpa only [zero_mul, mul_zero, add_zero, mul_div_assoc] using hc
  have hev_ll_gt : ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (Real.log (N : ℝ)) ^ α_exp ≥ 1 ∧
      (γ + ε) * Real.log (Real.log (N : ℝ)) ≤ 2 * (Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) := by
    have ht_ll_gt := ht_ll.eventually (eventually_ge_atTop (max 2 (2 * |Real.log (1 / 2 : ℝ)| + 2)))
    have ht_La := ((tendsto_rpow_atTop hα_pos).comp ht_log).eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)), ht_ll_gt, ht_La] with N hL16 hll hLa
    dsimp only [Function.comp_apply] at hll hLa
    have hll2 : 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left ..).trans hll
    have hlog12 : |Real.log (1 / 2 : ℝ)| ≤ (Real.log (Real.log (N : ℝ))) / 2 := by
      linarith [(le_max_right ..).trans hll]
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hlogM : Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε)) =
        Real.log (1 / 2 : ℝ) + (γ + ε) * Real.log (Real.log (N : ℝ)) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLpos _).ne', Real.log_rpow hLpos]
    have hlin : (γ + ε) * Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε)) := by
      rw [hlogM]
      have hlo : -((Real.log (Real.log (N : ℝ))) / 2) ≤ Real.log (1 / 2 : ℝ) := (abs_le.mp hlog12).1
      have hγε : (5 / 2 : ℝ) ≤ γ + ε := by linarith
      nlinarith only [hlo, hγε, hll2]
    exact ⟨hll2, hLa, hlin⟩
  have hev_lim := h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cW * cφ / (36 * (2 ^ (C₂ + 1) + 1))))
  filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)), hev_ll_gt, hev_lim]
    with N hL16 ⟨hll2, hLa, hlin⟩ hlim
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hMlog_pos : 0 < Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε)) := by
    have : 0 < (γ + ε) * Real.log (Real.log (N : ℝ)) := by positivity
    linarith
  have hterm1 : ((Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) *
      ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ ≤
      2 ^ (C₂ + 1) * (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) := by
    have hrpow_eq : ((Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) =
        (Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ (-(C₂ + 1)) := by
      rw [← Real.rpow_mul hMlog_pos.le]
      congr 1; rw [hβ_def]; field_simp [hθ0.ne']
    have hpow_le : (Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ (-(C₂ + 1)) ≤
        (((γ + ε) * Real.log (Real.log (N : ℝ))) / 2) ^ (-(C₂ + 1)) := by
      rw [Real.rpow_neg hMlog_pos.le, Real.rpow_neg (by positivity), ← one_div, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    have hcalc : (((γ + ε) * Real.log (Real.log (N : ℝ))) / 2) ^ (-(C₂ + 1)) *
        ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ =
        2 ^ (C₂ + 1) * (γ + ε) ^ (-1 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num),
        inv_div, div_eq_mul_inv, Real.mul_rpow (by positivity) hll_pos.le,
        Real.mul_rpow (by positivity) hll_pos.le]
      have h1 : (γ + ε) ^ C₂ * ((γ + ε) ^ (C₂ + 1))⁻¹ = (γ + ε) ^ (-1 : ℝ) := by
        rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
      have h2 : (Real.log (Real.log (N : ℝ))) ^ C₂ * ((Real.log (Real.log (N : ℝ))) ^ (C₂ + 1))⁻¹ =
          (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) := by
        rw [← Real.rpow_neg hll_pos.le, ← Real.rpow_add hll_pos]; congr 1; ring
      calc (2 : ℝ) ^ (C₂ + 1) * ((γ + ε) ^ (C₂ + 1) * (Real.log (Real.log (N : ℝ))) ^ (C₂ + 1))⁻¹ *
            ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂)
          = (2 : ℝ) ^ (C₂ + 1) * ((γ + ε) ^ C₂ * ((γ + ε) ^ (C₂ + 1))⁻¹) *
            ((Real.log (Real.log (N : ℝ))) ^ C₂ * ((Real.log (Real.log (N : ℝ))) ^ (C₂ + 1))⁻¹) := by
              rw [mul_inv]; ring
        _ = _ := by rw [h1, h2]
    have hγε1 : (γ + ε) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, inv_le_one_iff₀]; right; linarith
    rw [hrpow_eq]
    calc _ ≤ (((γ + ε) * Real.log (Real.log (N : ℝ))) / 2) ^ (-(C₂ + 1)) *
          ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = 2 ^ (C₂ + 1) * (γ + ε) ^ (-1 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) := hcalc
      _ ≤ 2 ^ (C₂ + 1) * 1 * (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) := by gcongr
      _ = _ := by ring
  have hterm2 : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
      ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ ≤
      2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
        ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)) := by
    have hMneg : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) ≤
        2 ^ δ * (Real.log (N : ℝ)) ^ (-1 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le,
        show (1 / 2 : ℝ) ^ (-δ) = 2 ^ δ by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by positivity)
      nlinarith only [hδγ, hδpos, hε]
    have hRpos : ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2) ≤
        2 ^ (θ / 2) * (Real.log (N : ℝ)) ^ (7 / 12 : ℝ) := by
      have h1 : (Real.log (N : ℝ)) ^ α_exp + 1 ≤ 2 * (Real.log (N : ℝ)) ^ α_exp := by linarith only [hLa]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ θ / 2)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16]) ?_) (by positivity))
      have h1a : α_exp * (θ / 2) = 1 / 2 + θ * ε₀ / 6 := by
        rw [hα_def]; field_simp [hθ0.ne']; ring
      have h1b : θ * ε₀ / 6 ≤ 1 / 12 := by nlinarith only [hθ0, hθ12, hε₀_pos, hε₀_1]
      linarith only [h1a, h1b]
    have hL512 : (Real.log (N : ℝ)) ^ (-1 : ℝ) * (Real.log (N : ℝ)) ^ (7 / 12 : ℝ) =
        1 / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ) := by
      rw [← Real.rpow_add hLpos, show (-1 : ℝ) + 7 / 12 = -(5 / 12 : ℝ) by norm_num,
        Real.rpow_neg hLpos.le, one_div]
    have h12_le : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
        ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2) ≤
        (2 ^ δ * (Real.log (N : ℝ)) ^ (-1 : ℝ)) * (2 ^ (θ / 2) * (Real.log (N : ℝ)) ^ (7 / 12 : ℝ)) :=
      mul_le_mul hMneg hRpos (by positivity) (by positivity)
    calc
      _ ≤ ((2 ^ δ * (Real.log (N : ℝ)) ^ (-1 : ℝ)) * (2 ^ (θ / 2) * (Real.log (N : ℝ)) ^ (7 / 12 : ℝ))) *
            ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂) := by
          rw [← Real.mul_rpow (by positivity) hll_pos.le]
          exact mul_le_mul_of_nonneg_right h12_le (by positivity)
      _ = 2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
            ((Real.log (N : ℝ)) ^ (-1 : ℝ) * (Real.log (N : ℝ)) ^ (7 / 12 : ℝ)) *
            (Real.log (Real.log (N : ℝ))) ^ C₂ := by ring
      _ = _ := by rw [hL512]; ring
  calc (4 * K_tot * C₁ / θ) *
        ((((Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2)) *
        ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂)
      ≤ (4 * K_tot * C₁ / θ) *
        (2 ^ (C₂ + 1) * (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) +
          2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
            ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [add_mul]; exact add_le_add hterm1 hterm2
    _ ≤ (2 ^ (C₂ + 1) + 1) * ((4 * K_tot * C₁ / θ) *
          ((Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) * 1 +
            2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂ /
              (Real.log (N : ℝ)) ^ (5 / 12 : ℝ))) := by
        have h1 : 0 ≤ (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) := by positivity
        have h2 : 0 ≤ 2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
            ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)) := by positivity
        have h3 : (1 : ℝ) ≤ 2 ^ (C₂ + 1) := Real.one_le_rpow (by norm_num) (by positivity)
        have hK0 : 0 ≤ 4 * K_tot * C₁ / θ := by positivity
        have hadd : 2 ^ (C₂ + 1) * (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) +
            2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
              ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)) ≤
            (2 ^ (C₂ + 1) + 1) * ((Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) * 1 +
              2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
                ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ))) := by
          nlinarith only [h1, h2, h3]
        calc (4 * K_tot * C₁ / θ) * (2 ^ (C₂ + 1) * (Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) +
              2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
                ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)))
            ≤ (4 * K_tot * C₁ / θ) * ((2 ^ (C₂ + 1) + 1) *
                ((Real.log (Real.log (N : ℝ))) ^ (-1 : ℝ) * 1 +
                  2 ^ δ * 2 ^ (θ / 2) * (γ + ε) ^ C₂ *
                    ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hadd hK0
          _ = _ := by ring
    _ ≤ (2 ^ (C₂ + 1) + 1) * (cW * cφ / (36 * (2 ^ (C₂ + 1) + 1))) := by
        refine mul_le_mul_of_nonneg_left hlim.le (by positivity)
    _ = cW * cφ / 36 := by field_simp [show (2 : ℝ) ^ (C₂ + 1) + 1 ≠ 0 by positivity]

private lemma ev_minor_lemma {θ δ C₁ C₂ cW cφ γ ε α_exp ε₀ : ℝ}
    (hθ0 : 0 < θ) (hδpos : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hcW : 0 < cW) (hcφ : 0 < cφ) (hε : 0 < ε) (hε₀_pos : 0 < ε₀) (hγ_52 : 5 / 2 ≤ γ) (hδγ : 1 ≤ δ * γ)
    (hα_def : α_exp = 1 / θ + ε₀ / 3) :
    ∀ᶠ N : ℕ in atTop,
      (2 * C₁) * (((Real.log (N : ℝ)) ^ α_exp / 4) ^ (-θ) +
        ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
        ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ * Real.log (N : ℝ) ≤ cW * cφ / 36 := by
  have hγpos : 0 < γ := by linarith only [hγ_52]
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  have hlog_pow_tend : ∀ a b : ℝ, 0 < b →
      Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ a / (Real.log (N : ℝ)) ^ b) atTop (𝓝 0) :=
    fun a b hb => (tendsto_log_rpow_div_rpow a b hb).comp ht_log
  have hb1 : 0 < θ * ε₀ / 3 := by positivity
  have hb2 : 0 < δ * ε := by positivity
  have ht1 := hlog_pow_tend C₂ (θ * ε₀ / 3) hb1
  have ht2 := hlog_pow_tend C₂ (δ * ε) hb2
  have hK_lim : Tendsto (fun N : ℕ =>
      2 * C₁ * (γ + ε) ^ C₂ * (4 ^ θ * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (θ * ε₀ / 3)) +
        2 ^ δ * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (δ * ε)))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((ht1.const_mul (4 ^ θ)).add (ht2.const_mul (2 ^ δ))).const_mul (2 * C₁ * (γ + ε) ^ C₂)
  have hK_ev := hK_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cW * cφ / 36))
  filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)),
    ht_ll.eventually (eventually_ge_atTop (2 : ℝ)), hK_ev] with N hL16 hll2 hlim
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hR0_term : ((Real.log (N : ℝ)) ^ α_exp / 4) ^ (-θ) * Real.log (N : ℝ) =
      4 ^ θ / (Real.log (N : ℝ)) ^ (θ * ε₀ / 3) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hLpos.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv, inv_inv]
    have hexp : α_exp * -θ + 1 = -(θ * ε₀ / 3) := by
      rw [hα_def]; field_simp [hθ0.ne']; ring
    calc ((Real.log (N : ℝ)) ^ (α_exp * -θ) * 4 ^ θ) * Real.log (N : ℝ)
        = 4 ^ θ * ((Real.log (N : ℝ)) ^ (α_exp * -θ) * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 4 ^ θ * (Real.log (N : ℝ)) ^ (α_exp * -θ + 1) := by rw [← Real.rpow_add hLpos]
      _ = 4 ^ θ * (Real.log (N : ℝ)) ^ (-(θ * ε₀ / 3)) := by rw [hexp]
      _ = 4 ^ θ / (Real.log (N : ℝ)) ^ (θ * ε₀ / 3) := by rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
  have hM_term : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) * Real.log (N : ℝ) ≤
      2 ^ δ / (Real.log (N : ℝ)) ^ (δ * ε) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le,
      show (1 / 2 : ℝ) ^ (-δ) = 2 ^ δ by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]
    have hexp : (γ + ε) * -δ + 1 ≤ -(δ * ε) := by nlinarith only [hδγ]
    calc 2 ^ δ * (Real.log (N : ℝ)) ^ ((γ + ε) * -δ) * Real.log (N : ℝ)
        = 2 ^ δ * ((Real.log (N : ℝ)) ^ ((γ + ε) * -δ) * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 2 ^ δ * (Real.log (N : ℝ)) ^ ((γ + ε) * -δ + 1) := by rw [← Real.rpow_add hLpos]
      _ ≤ 2 ^ δ * (Real.log (N : ℝ)) ^ (-(δ * ε)) := by
          gcongr; linarith
      _ = 2 ^ δ / (Real.log (N : ℝ)) ^ (δ * ε) := by rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
  have hcomb : (((Real.log (N : ℝ)) ^ α_exp / 4) ^ (-θ) +
      ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) * Real.log (N : ℝ) ≤
      4 ^ θ / (Real.log (N : ℝ)) ^ (θ * ε₀ / 3) + 2 ^ δ / (Real.log (N : ℝ)) ^ (δ * ε) := by
    rw [add_mul]; exact add_le_add hR0_term.le hM_term
  calc (2 * C₁) * (((Real.log (N : ℝ)) ^ α_exp / 4) ^ (-θ) +
        ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
        ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ * Real.log (N : ℝ)
      = (2 * C₁) * ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂) *
          ((((Real.log (N : ℝ)) ^ α_exp / 4) ^ (-θ) +
            ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) * Real.log (N : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hll_pos.le]; ring
    _ ≤ (2 * C₁) * ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂) *
          (4 ^ θ / (Real.log (N : ℝ)) ^ (θ * ε₀ / 3) + 2 ^ δ / (Real.log (N : ℝ)) ^ (δ * ε)) := by
        gcongr
    _ = 2 * C₁ * (γ + ε) ^ C₂ *
          (4 ^ θ * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (θ * ε₀ / 3)) +
            2 ^ δ * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (δ * ε))) := by ring
    _ ≤ cW * cφ / 36 := hlim.le

private lemma ev_repl_lemma {θ δ C₁ C₂ C_gal K_s cW cφ γ ε α_exp ε₀ : ℝ}
    (hθ0 : 0 < θ) (hθ12 : θ ≤ 1 / 2) (hδ0 : 1 / 5 < δ) (hδpos : 0 < δ)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hCgal : 0 < C_gal) (hK_s : 1 ≤ K_s)
    (hcW : 0 < cW) (hcφ : 0 < cφ) (hε : 0 < ε) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ε)
    (hγ_1 : 1 / θ + 1 / 2 ≤ γ) (hγ_52 : 5 / 2 ≤ γ) (hδγ : 1 ≤ δ * γ)
    (hα_def : α_exp = 1 / θ + ε₀ / 3) :
    ∀ᶠ N : ℕ in atTop,
      (2 * C₁ * C_gal) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
        (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
          ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
        (Real.log (N : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 +
      (32 * C₁ * Real.sqrt C_gal * K_s) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
        (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) *
        Real.log (N : ℝ) / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ≤ cW * cφ / 36 := by
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  have hlog_pow_tend : ∀ a b : ℝ, 0 < b →
      Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ a / (Real.log (N : ℝ)) ^ b) atTop (𝓝 0) :=
    fun a b hb => (tendsto_log_rpow_div_rpow a b hb).comp ht_log
  have hα_pos : 0 < α_exp := by rw [hα_def]; positivity
  have hb_q1 : 0 < 2 * (γ + ε) - (2 - θ) * α_exp - 2 := by
    have h1 : 2 / θ + 1 ≤ 2 * γ := by
      rw [show (2 : ℝ) / θ = 2 * (1 / θ) by ring]; linarith only [hγ_1]
    have h2 : (2 - θ) * α_exp = 2 / θ - 1 + (2 - θ) * ε₀ / 3 := by
      rw [hα_def]; field_simp [hθ0.ne']
    have h3 : (2 - θ) * ε₀ / 3 < 2 * ε := by nlinarith only [hθ0, hθ12, hε₀_pos, hε₀_le]
    linarith only [h1, h2, h3]
  have hb_q2 : 0 < (2 + δ) * (γ + ε) - 2 * α_exp - 2 := by
    have h1 : 2 / θ + 1 ≤ 2 * γ := by
      rw [show (2 : ℝ) / θ = 2 * (1 / θ) by ring]; linarith only [hγ_1]
    have h2 : 2 * α_exp = 2 / θ + 2 * ε₀ / 3 := by rw [hα_def]; ring
    have h3 : 2 * ε₀ / 3 < (2 + δ) * ε := by nlinarith only [hδ0, hε₀_pos, hε₀_le]
    linarith only [h1, h2, h3, hδγ]
  have hb_c1 : 0 < (γ + ε) - (1 - 3 * θ / 4) * α_exp - 1 := by
    have h1 : (1 - 3 * θ / 4) * α_exp = 1 / θ - 3 / 4 + (1 - 3 * θ / 4) * ε₀ / 3 := by
      rw [hα_def]; field_simp [hθ0.ne']
    have h2 : (1 - 3 * θ / 4) * ε₀ / 3 ≤ ε / 3 := by nlinarith only [hθ0, hθ12, hε₀_pos, hε₀_le]
    linarith only [hγ_1, h1, h2, hε]
  have hb_c2 : 0 < (1 + δ) * (γ + ε) - (1 + θ / 4) * α_exp - 1 := by
    have h1 : (1 + θ / 4) * α_exp = 1 / θ + 1 / 4 + (1 + θ / 4) * ε₀ / 3 := by
      rw [hα_def]; field_simp [hθ0.ne']
    have h2 : (1 + θ / 4) * ε₀ / 3 ≤ 3 * ε / 8 := by nlinarith only [hθ0, hθ12, hε₀_pos, hε₀_le]
    nlinarith only [hγ_1, h1, h2, hδγ, hδpos, hε]
  have ht_q1 := hlog_pow_tend C₂ _ hb_q1
  have ht_q2 := hlog_pow_tend C₂ _ hb_q2
  have ht_c1 := hlog_pow_tend C₂ _ hb_c1
  have ht_c2 := hlog_pow_tend C₂ _ hb_c2
  set Kq1 : ℝ := (2 * C₁ * C_gal) * (γ + ε) ^ C₂ * 4 * (2 : ℝ) ^ (2 - θ)
  set Kq2 : ℝ := (2 * C₁ * C_gal) * (γ + ε) ^ C₂ * 4 * 4 * (2 : ℝ) ^ δ
  set Kc1 : ℝ := (32 * C₁ * Real.sqrt C_gal * K_s) * (γ + ε) ^ C₂ * 2 * (2 : ℝ) ^ (1 - 3 * θ / 4)
  set Kc2 : ℝ := (32 * C₁ * Real.sqrt C_gal * K_s) * (γ + ε) ^ C₂ * 2 * (2 : ℝ) ^ (1 + θ / 4) * (2 : ℝ) ^ δ
  have hsum_lim : Tendsto (fun N : ℕ =>
      Kq1 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (2 * (γ + ε) - (2 - θ) * α_exp - 2)) +
      Kq2 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ ((2 + δ) * (γ + ε) - 2 * α_exp - 2)) +
      Kc1 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ ((γ + ε) - (1 - 3 * θ / 4) * α_exp - 1)) +
      Kc2 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ ((1 + δ) * (γ + ε) - (1 + θ / 4) * α_exp - 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (((ht_q1.const_mul Kq1).add (ht_q2.const_mul Kq2)).add (ht_c1.const_mul Kc1)).add
      (ht_c2.const_mul Kc2)
  have ht_La := ((tendsto_rpow_atTop hα_pos).comp ht_log).eventually (eventually_ge_atTop (1 : ℝ))
  have hsum_ev := hsum_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cW * cφ / 36))
  filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)),
    ht_ll.eventually (eventually_ge_atTop (2 : ℝ)), ht_La, hsum_ev] with N hL16 hll2 hLa hlim
  dsimp only [Function.comp_apply] at hLa
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hR_le : (Real.log (N : ℝ)) ^ α_exp + 1 ≤ 2 * (Real.log (N : ℝ)) ^ α_exp := by linarith
  have hMneg : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) =
      2 ^ δ * (Real.log (N : ℝ)) ^ (-(δ * (γ + ε))) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le,
      show (1 / 2 : ℝ) ^ (-δ) = 2 ^ δ by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]
    ring_nf
  have hRpow : ∀ p : ℝ, 0 ≤ p →
      ((Real.log (N : ℝ)) ^ α_exp + 1) ^ p ≤ 2 ^ p * (Real.log (N : ℝ)) ^ (p * α_exp) := by
    intro p hp
    calc ((Real.log (N : ℝ)) ^ α_exp + 1) ^ p ≤ (2 * (Real.log (N : ℝ)) ^ α_exp) ^ p :=
          Real.rpow_le_rpow (by positivity) hR_le hp
      _ = 2 ^ p * (Real.log (N : ℝ)) ^ (p * α_exp) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le, mul_comm α_exp p]
  have hq1_bound : ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) * (Real.log (N : ℝ)) ^ 2 /
      ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 ≤
      4 * 2 ^ (2 - θ) / (Real.log (N : ℝ)) ^ (2 * (γ + ε) - (2 - θ) * α_exp - 2) := by
    have hpow2 : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 =
        (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (2 * (γ + ε)) := by
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (γ + ε)) 2, ← Real.rpow_mul hLpos.le]
      ring_nf
    rw [hpow2]
    calc
      _ ≤ (2 ^ (2 - θ) * (Real.log (N : ℝ)) ^ ((2 - θ) * α_exp)) * (Real.log (N : ℝ)) ^ 2 /
            ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (2 * (γ + ε))) := by
          gcongr; exact hRpow (2 - θ) (by linarith)
      _ = 4 * 2 ^ (2 - θ) * ((Real.log (N : ℝ)) ^ ((2 - θ) * α_exp) * (Real.log (N : ℝ)) ^ (2 : ℝ) /
            (Real.log (N : ℝ)) ^ (2 * (γ + ε))) := by rw [Real.rpow_two]; ring
      _ = 4 * 2 ^ (2 - θ) / (Real.log (N : ℝ)) ^ (2 * (γ + ε) - (2 - θ) * α_exp - 2) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_sub hLpos, div_eq_mul_inv (4 * 2 ^ (2 - θ)),
            ← Real.rpow_neg hLpos.le]
          congr 2; ring
  have hq2_bound : ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 *
      ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) * (Real.log (N : ℝ)) ^ 2 /
      ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 ≤
      4 * 4 * 2 ^ δ / (Real.log (N : ℝ)) ^ ((2 + δ) * (γ + ε) - 2 * α_exp - 2) := by
    have hpow2 : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 =
        (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (2 * (γ + ε)) := by
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (γ + ε)) 2, ← Real.rpow_mul hLpos.le]
      ring_nf
    rw [hpow2, hMneg]
    have hR2 : ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ (2 * α_exp) := by
      have h := hRpow 2 (by norm_num)
      simpa only [Real.rpow_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h
    calc
      _ ≤ (4 * (Real.log (N : ℝ)) ^ (2 * α_exp)) * (2 ^ δ * (Real.log (N : ℝ)) ^ (-(δ * (γ + ε)))) *
            (Real.log (N : ℝ)) ^ 2 / ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (2 * (γ + ε))) := by
          gcongr
      _ = 4 * 4 * 2 ^ δ * (((Real.log (N : ℝ)) ^ (2 * α_exp) * (Real.log (N : ℝ)) ^ (2 : ℝ)) /
            ((Real.log (N : ℝ)) ^ (2 * (γ + ε)) * (Real.log (N : ℝ)) ^ (δ * (γ + ε)))) := by
          rw [Real.rpow_two, Real.rpow_neg (by positivity)]
          field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
      _ = 4 * 4 * 2 ^ δ / (Real.log (N : ℝ)) ^ ((2 + δ) * (γ + ε) - 2 * α_exp - 2) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_sub hLpos,
            div_eq_mul_inv (4 * 4 * 2 ^ δ), ← Real.rpow_neg hLpos.le]
          congr 2; ring
  have hc1_bound : ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) * Real.log (N : ℝ) /
      ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ≤
      2 * 2 ^ (1 - 3 * θ / 4) / (Real.log (N : ℝ)) ^ ((γ + ε) - (1 - 3 * θ / 4) * α_exp - 1) := by
    calc
      _ ≤ (2 ^ (1 - 3 * θ / 4) * (Real.log (N : ℝ)) ^ ((1 - 3 * θ / 4) * α_exp)) * Real.log (N : ℝ) /
            ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) := by
          gcongr; exact hRpow (1 - 3 * θ / 4) (by linarith)
      _ = 2 * 2 ^ (1 - 3 * θ / 4) *
            ((Real.log (N : ℝ)) ^ ((1 - 3 * θ / 4) * α_exp) * (Real.log (N : ℝ)) ^ (1 : ℝ) /
              (Real.log (N : ℝ)) ^ (γ + ε)) := by rw [Real.rpow_one]; ring
      _ = 2 * 2 ^ (1 - 3 * θ / 4) / (Real.log (N : ℝ)) ^ ((γ + ε) - (1 - 3 * θ / 4) * α_exp - 1) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_sub hLpos,
            div_eq_mul_inv (2 * 2 ^ (1 - 3 * θ / 4)), ← Real.rpow_neg hLpos.le]
          congr 2; ring
  have hc2_bound : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
      ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4) * Real.log (N : ℝ) /
      ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ≤
      2 * 2 ^ (1 + θ / 4) * 2 ^ δ /
        (Real.log (N : ℝ)) ^ ((1 + δ) * (γ + ε) - (1 + θ / 4) * α_exp - 1) := by
    rw [hMneg]
    calc
      _ ≤ (2 ^ δ * (Real.log (N : ℝ)) ^ (-(δ * (γ + ε)))) *
            (2 ^ (1 + θ / 4) * (Real.log (N : ℝ)) ^ ((1 + θ / 4) * α_exp)) * Real.log (N : ℝ) /
            ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) := by
          gcongr; exact hRpow (1 + θ / 4) (by linarith)
      _ = 2 * 2 ^ (1 + θ / 4) * 2 ^ δ *
            (((Real.log (N : ℝ)) ^ ((1 + θ / 4) * α_exp) * (Real.log (N : ℝ)) ^ (1 : ℝ)) /
              ((Real.log (N : ℝ)) ^ (γ + ε) * (Real.log (N : ℝ)) ^ (δ * (γ + ε)))) := by
          rw [Real.rpow_one, Real.rpow_neg (by positivity)]
          field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
      _ = 2 * 2 ^ (1 + θ / 4) * 2 ^ δ /
            (Real.log (N : ℝ)) ^ ((1 + δ) * (γ + ε) - (1 + θ / 4) * α_exp - 1) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_sub hLpos,
            div_eq_mul_inv (2 * 2 ^ (1 + θ / 4) * 2 ^ δ), ← Real.rpow_neg hLpos.le]
          congr 2; ring
  have hlogM_split : ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ =
      (γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂ := Real.mul_rpow (by positivity) hll_pos.le
  calc
    _ ≤ (2 * C₁ * C_gal) * ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂) *
          (4 * 2 ^ (2 - θ) / (Real.log (N : ℝ)) ^ (2 * (γ + ε) - (2 - θ) * α_exp - 2) +
            4 * 4 * 2 ^ δ / (Real.log (N : ℝ)) ^ ((2 + δ) * (γ + ε) - 2 * α_exp - 2)) +
          (32 * C₁ * Real.sqrt C_gal * K_s) * ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂) *
          (2 * 2 ^ (1 - 3 * θ / 4) / (Real.log (N : ℝ)) ^ ((γ + ε) - (1 - 3 * θ / 4) * α_exp - 1) +
            2 * 2 ^ (1 + θ / 4) * 2 ^ δ /
              (Real.log (N : ℝ)) ^ ((1 + δ) * (γ + ε) - (1 + θ / 4) * α_exp - 1)) := by
          have hq_sum : (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
              ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
              (Real.log (N : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 ≤
              4 * 2 ^ (2 - θ) / (Real.log (N : ℝ)) ^ (2 * (γ + ε) - (2 - θ) * α_exp - 2) +
              4 * 4 * 2 ^ δ / (Real.log (N : ℝ)) ^ ((2 + δ) * (γ + ε) - 2 * α_exp - 2) := by
            rw [add_mul, add_div]; exact add_le_add hq1_bound hq2_bound
          have hc_sum : (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
              ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
                ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) *
              Real.log (N : ℝ) / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ≤
              2 * 2 ^ (1 - 3 * θ / 4) / (Real.log (N : ℝ)) ^ ((γ + ε) - (1 - 3 * θ / 4) * α_exp - 1) +
              2 * 2 ^ (1 + θ / 4) * 2 ^ δ /
                (Real.log (N : ℝ)) ^ ((1 + δ) * (γ + ε) - (1 + θ / 4) * α_exp - 1) := by
            rw [add_mul, add_div]; exact add_le_add hc1_bound hc2_bound
          have hrew : (2 * C₁ * C_gal) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
                (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
                  ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
                (Real.log (N : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 +
              (32 * C₁ * Real.sqrt C_gal * K_s) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
                (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
                  ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
                    ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) *
                Real.log (N : ℝ) / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) =
              ((2 * C₁ * C_gal) * ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂)) *
                ((((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
                  ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
                  (Real.log (N : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2) +
              ((32 * C₁ * Real.sqrt C_gal * K_s) * ((γ + ε) ^ C₂ * (Real.log (Real.log (N : ℝ))) ^ C₂)) *
                ((((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
                  ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
                    ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) *
                  Real.log (N : ℝ) / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) := by
            rw [hlogM_split]; ring
          rw [hrew]
          exact add_le_add (mul_le_mul_of_nonneg_left hq_sum (by positivity))
            (mul_le_mul_of_nonneg_left hc_sum (by positivity))
    _ = Kq1 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ (2 * (γ + ε) - (2 - θ) * α_exp - 2)) +
        Kq2 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ ((2 + δ) * (γ + ε) - 2 * α_exp - 2)) +
        Kc1 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ ((γ + ε) - (1 - 3 * θ / 4) * α_exp - 1)) +
        Kc2 * ((Real.log (Real.log (N : ℝ))) ^ C₂ / (Real.log (N : ℝ)) ^ ((1 + δ) * (γ + ε) - (1 + θ / 4) * α_exp - 1)) := by
        dsimp only [Kq1, Kq2, Kc1, Kc2]; ring
    _ ≤ cW * cφ / 36 := hlim.le

private lemma ev_N_bounds_lemma {γ ε α_exp : ℝ} {X_pp N_gal N₁ N₂_s N_P : ℕ}
    (hε : 0 < ε) (hα_pos : 0 < α_exp) (hγ_52 : 5 / 2 ≤ γ) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) ∧
      ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 4 ≤ (N : ℝ) ∧
      ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      5 * (2 * ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 2) < (N : ℝ) ∧
      8 * ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 ≤ (N : ℝ) ∧
      (2 * ((Real.log (N : ℝ)) ^ α_exp + 1)) ^ 4 ≤ (N : ℝ) ∧
      2 * (X_pp : ℝ) ≤ (N : ℝ) ∧
      max (N_gal : ℝ) (max (N₁ : ℝ) (max (N₂_s : ℝ) (max (N_P : ℝ) 10000))) ≤ (N : ℝ) := by
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have heps_ev := ((tendsto_rpow_neg_atTop hε).comp ht_log).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)),
    rpow_eventually_log_bound (4 * (γ + ε)),
    rpow_eventually_log_bound (4 * α_exp),
    heps_ev,
    eventually_ge_atTop (max 20000 (max (2 * X_pp) (max N_gal (max N₁ (max N₂_s N_P)))))]
    with N hL16 hLg4 hLa4 heps hNmax
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hN20000 : 20000 ≤ N := (le_max_left ..).trans hNmax
  have hN10000 : 10000 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN15_le_1 : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 5 : ℝ) ≤ 1)
  have hL4_le : ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 4 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 : ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 4 = (Real.log (N : ℝ)) ^ (4 * (γ + ε)) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hLpos.le]; congr 1; ring
    rw [h1]
    exact hLg4.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hL4_le_N : ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 4 ≤ (N : ℝ) := hL4_le.trans hN15_le_1
  have hM2_le : ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL4_le_N (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h1 : (((Real.log (N : ℝ)) ^ (γ + ε)) ^ (4 : ℕ)) ^ (1 / 2 : ℝ) = ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 2]
      congr 1; norm_num
    rwa [h1] at h
  have hM_ge_52 : (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) := by
    have h1 : (Real.log (N : ℝ)) ^ (5 / 2 + ε) ≤ (Real.log (N : ℝ)) ^ (γ + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16]) (by linarith only [hγ_52])
    have h2 : (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) = (Real.log (N : ℝ)) ^ (-ε) * (Real.log (N : ℝ)) ^ (5 / 2 + ε) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    calc (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)
        = (Real.log (N : ℝ)) ^ (-ε) * (Real.log (N : ℝ)) ^ (5 / 2 + ε) := h2
      _ ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (5 / 2 + ε) :=
          mul_le_mul_of_nonneg_right heps.le (by positivity)
      _ ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h10sqrt_lt_N : 10 * (N : ℝ) ^ (1 / 2 : ℝ) < (N : ℝ) := by
    have h1 : (100 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hlt : (100 : ℝ) ^ 2 < (N : ℝ) := by
        have : (100 : ℝ) ^ 2 = 10000 := by norm_num
        have hN2 : (20000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20000
        linarith
      have h2 := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 2)
      have h3 : ((100 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 100 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [h3] at h2
    have hsqN : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith only [h1, hsqN, show (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have h2R0_pow4 : (2 * ((Real.log (N : ℝ)) ^ α_exp + 1)) ^ 4 ≤ (N : ℝ) := by
    have hLa1 : 1 ≤ (Real.log (N : ℝ)) ^ α_exp :=
      Real.one_le_rpow (by linarith) hα_pos.le
    have h1 : (2 * ((Real.log (N : ℝ)) ^ α_exp + 1)) ^ 4 ≤ 256 * ((Real.log (N : ℝ)) ^ (4 * α_exp)) := by
      have h2 : 2 * ((Real.log (N : ℝ)) ^ α_exp + 1) ≤ 4 * (Real.log (N : ℝ)) ^ α_exp := by linarith
      calc (2 * ((Real.log (N : ℝ)) ^ α_exp + 1)) ^ 4
          ≤ (4 * (Real.log (N : ℝ)) ^ α_exp) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
        _ = 256 * ((Real.log (N : ℝ)) ^ α_exp) ^ 4 := by ring
        _ = 256 * (Real.log (N : ℝ)) ^ (4 * α_exp) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hLpos.le]; ring_nf
    have h256 : 256 * (N : ℝ) ^ (1 / 20 : ℝ) ≤ (N : ℝ) := by
      have hN_1920 : (256 : ℝ) ≤ (N : ℝ) ^ (19 / 20 : ℝ) := by
        have h19a : (256 : ℝ) ≤ (20000 : ℝ) ^ (19 / 20 : ℝ) := by
          have hpow : (256 : ℝ) ^ 20 ≤ (20000 : ℝ) ^ 19 := by norm_num
          have h20r := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
          have hL20 : ((256 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 256 := by
            rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity)]; norm_num
          have hR20 : ((20000 : ℝ) ^ (19 : ℕ)) ^ (1 / 20 : ℝ) = (20000 : ℝ) ^ (19 / 20 : ℝ) := by
            rw [← Real.rpow_natCast _ 19, ← Real.rpow_mul (by positivity)]; norm_num
          rwa [hL20, hR20] at h20r
        have h19 : (20000 : ℝ) ^ (19 / 20 : ℝ) ≤ (N : ℝ) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN20000) (by norm_num)
        exact h19a.trans h19
      calc (256 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)
          ≤ (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_right hN_1920 (by positivity)
        _ = (N : ℝ) := by
            rw [← Real.rpow_add hNpos, show (19 / 20 : ℝ) + 1 / 20 = 1 by norm_num, Real.rpow_one]
    exact h1.trans ((mul_le_mul_of_nonneg_left hLa4 (by norm_num)).trans h256)
  refine ⟨hM_ge_52, hL4_le_N, hM2_le, ?_, ?_, h2R0_pow4, ?_, ?_⟩
  · linarith only [hM2_le, h10sqrt_lt_N]
  · linarith only [hM2_le, h10sqrt_lt_N, show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) by positivity]
  · exact_mod_cast ((le_max_left ..).trans (le_max_right ..)).trans hNmax
  · have hrest : max N_gal (max N₁ (max N₂_s N_P)) ≤ N :=
      ((le_max_right ..).trans (le_max_right ..)).trans hNmax
    have hNgal' : (N_gal : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left ..).trans hrest
    have hN1' : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((le_max_left ..).trans (le_max_right ..)).trans hrest
    have hN2s' : (N₂_s : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hrest
    have hNP' : (N_P : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hrest
    exact max_le hNgal' (max_le hN1' (max_le hN2s' (max_le hNP' (by exact_mod_cast hN10000))))

private lemma ev_head_repl_pp_lemma {C_grh Kφ0 Kφ1 cφ cW KW0 KW1 KW2 C₁_s C₂_s γ ε β_exp : ℝ}
    (hCgrh : 0 ≤ C_grh) (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1) (hcφ : 0 < cφ) (hcW : 0 < cW)
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hC₁s : 0 < C₁_s) (hC₂s : 0 < C₂_s)
    (hε : 0 < ε) (hγ_52 : 5 / 2 ≤ γ) (hβ_nn : 0 ≤ β_exp) :
    ∀ᶠ N : ℕ in atTop,
      (∀ (M R₁ : ℕ),
        (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) ≤ (M : ℝ) →
        (M : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε) →
        16 ≤ M → 1 ≤ R₁ →
        (R₁ : ℝ) ≤ max (85000000 : ℝ) (((γ + ε) ^ β_exp + 1) * (Real.log (Real.log (N : ℝ))) ^ β_exp + 1) →
        2 * (R₁ : ℝ) * (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) +
          4 * Kφ0 * (R₁ : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2 ≤ (cφ / 4) * (M : ℝ) ∧
        (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) *
          (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) + KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) ≤
          (cW * cφ / 12) * ((M : ℝ) * (N : ℝ))) ∧
      (∀ (M : ℕ),
        (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) ≤ (M : ℝ) →
        (M : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε) →
        16 ≤ M →
        (Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ) *
          Real.sqrt (Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ))) * Real.sqrt (C₂_s * (M : ℝ)) ≤
          (cW * cφ / 24) * ((M : ℝ) * (N : ℝ))) := by
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  have hlog_pow_tend : ∀ a b : ℝ, 0 < b →
      Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ a / (Real.log (N : ℝ)) ^ b) atTop (𝓝 0) :=
    fun a b hb => (tendsto_log_rpow_div_rpow a b hb).comp ht_log
  let C_R1 : ℝ := 85000000 + ((γ + ε) ^ β_exp + 1) + 1
  have hCR1 : 0 < C_R1 := by dsimp only [C_R1]; positivity
  have ht_R1_L : Tendsto (fun N : ℕ => 2 * C_R1 * (Real.log (Real.log (N : ℝ))) ^ β_exp / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero, mul_div_assoc] using
      (hlog_pow_tend β_exp 1 (by norm_num)).const_mul (2 * C_R1)
  have hb_h1 : 0 < (γ + ε) / 2 := by positivity
  have ht_head1 : Tendsto (fun N : ℕ =>
      2 * C_R1 * Real.sqrt 2 * Kφ1 * (C_grh + 1) * (γ + ε + 1) ^ 2 *
        ((Real.log (Real.log (N : ℝ))) ^ (β_exp + 2) / (Real.log (N : ℝ)) ^ ((γ + ε) / 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hlog_pow_tend (β_exp + 2) ((γ + ε) / 2) hb_h1).const_mul
        (2 * C_R1 * Real.sqrt 2 * Kφ1 * (C_grh + 1) * (γ + ε + 1) ^ 2)
  have ht_head2 : Tendsto (fun N : ℕ =>
      8 * Kφ0 * C_R1 ^ 2 * (γ + ε) ^ 2 *
        ((Real.log (Real.log (N : ℝ))) ^ (2 * β_exp + 2) / (Real.log (N : ℝ)) ^ (γ + ε)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hlog_pow_tend (2 * β_exp + 2) (γ + ε) (by positivity)).const_mul
        (8 * Kφ0 * C_R1 ^ 2 * (γ + ε) ^ 2)
  have ht_pp : Tendsto (fun N : ℕ =>
      (Kφ0 + 1) * C₁_s * Real.sqrt (2 * C₂_s) * 2 ^ (1 / 4 : ℝ) * (γ + ε) ^ (3 / 2 : ℝ) *
        ((Real.log (Real.log (N : ℝ))) ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ ((γ + ε) / 4)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hlog_pow_tend (3 / 2) ((γ + ε) / 4) (by positivity)).const_mul
        ((Kφ0 + 1) * C₁_s * Real.sqrt (2 * C₂_s) * 2 ^ (1 / 4 : ℝ) * (γ + ε) ^ (3 / 2 : ℝ))
  have ht_N_repl1 : Tendsto (fun N : ℕ =>
      8 * Kφ0 * KW0 * KW1 * C_R1 * ((N : ℝ) ^ (1 / 20 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(9 / 20 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 20)).comp tendsto_natCast_atTop_atTop
    have hconv : (fun N : ℕ => 8 * Kφ0 * KW0 * KW1 * C_R1 * ((N : ℝ) ^ (1 / 20 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) =ᶠ[atTop]
        (fun N : ℕ => 8 * Kφ0 * KW0 * KW1 * C_R1 * (N : ℝ) ^ (-(9 / 20 : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [← Real.rpow_sub hNpos]; norm_num
    rw [tendsto_congr' hconv]
    simpa only [mul_zero] using hsub.const_mul (8 * Kφ0 * KW0 * KW1 * C_R1)
  have ht_N_repl2 : Tendsto (fun N : ℕ =>
      (4 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((N : ℝ) ^ (-(13 / 20 : ℝ)))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(13 / 20 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hsub.const_mul (4 * Kφ0 * KW2 ^ 2 * 512 / 384)
  have hev_R1L := ht_R1_L.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev_hd1 := ht_head1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cφ / 8))
  have hev_hd2 := ht_head2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cφ / 8))
  have hev_nr1 := ht_N_repl1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cW * cφ / 24))
  have hev_nr2 := ht_N_repl2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cW * cφ / 24))
  have hev_pp16 := ht_pp.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cW * cφ / 24))
  filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)),
    ht_ll.eventually (eventually_ge_atTop (2 : ℝ)),
    rpow_eventually_log_bound (γ + ε),
    rpow_eventually_log_bound 1,
    hev_R1L, hev_hd1, hev_hd2, hev_nr1, hev_nr2, hev_pp16,
    eventually_ge_atTop 16]
    with N hL16 hll2 hM_N20 hL_N20 hR1L hhd1 hhd2 hnr1 hnr2 hpp16 hN16
  rw [Real.rpow_one] at hL_N20
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hll_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by linarith
  have hR1_ub_le : max (85000000 : ℝ) (((γ + ε) ^ β_exp + 1) * (Real.log (Real.log (N : ℝ))) ^ β_exp + 1) ≤
      C_R1 * (Real.log (Real.log (N : ℝ))) ^ β_exp := by
    dsimp only [C_R1]
    have hbp1 : 1 ≤ (Real.log (Real.log (N : ℝ))) ^ β_exp := Real.one_le_rpow hll_ge1 hβ_nn
    have hγεnn : 0 ≤ (γ + ε) ^ β_exp := by positivity
    refine max_le (by nlinarith only [hbp1, hγεnn]) ?_
    nlinarith only [hbp1, hγεnn]
  have h2R1_le_L : 2 * max (85000000 : ℝ) (((γ + ε) ^ β_exp + 1) * (Real.log (Real.log (N : ℝ))) ^ β_exp + 1) ≤
      Real.log (N : ℝ) := by
    have h1 : 2 * C_R1 * (Real.log (Real.log (N : ℝ))) ^ β_exp ≤ Real.log (N : ℝ) :=
      ((div_lt_one hLpos).mp hR1L).le
    linarith only [hR1_ub_le, h1]
  have hR1_N20 : max (85000000 : ℝ) (((γ + ε) ^ β_exp + 1) * (Real.log (Real.log (N : ℝ))) ^ β_exp + 1) ≤
      (N : ℝ) ^ (1 / 20 : ℝ) := by
    have h0 : (0 : ℝ) ≤ max (85000000 : ℝ) (((γ + ε) ^ β_exp + 1) * (Real.log (Real.log (N : ℝ))) ^ β_exp + 1) := by
      positivity
    linarith only [h2R1_le_L, hL_N20, h0]
  constructor
  · intro M R₁ hMlo hMhi hM16 hR1_1 hR1
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hR1pos : (0 : ℝ) < (R₁ : ℝ) := Nat.cast_pos.mpr hR1_1
    have hR1_C : (R₁ : ℝ) ≤ C_R1 * (Real.log (Real.log (N : ℝ))) ^ β_exp := hR1.trans hR1_ub_le
    have hlogM_le : Real.log (M : ℝ) ≤ (γ + ε) * Real.log (Real.log (N : ℝ)) := by
      calc Real.log (M : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ (γ + ε)) := Real.log_le_log hMpos hMhi
        _ = (γ + ε) * Real.log (Real.log (N : ℝ)) := Real.log_rpow hLpos _
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have h2R1M_le : 2 * (R₁ : ℝ) * (M : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε + 1) := by
      have h1 : 2 * (R₁ : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hR1, h2R1_le_L]
      calc 2 * (R₁ : ℝ) * (M : ℝ)
          ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) :=
            mul_le_mul h1 hMhi hMpos.le hLpos.le
        _ = (Real.log (N : ℝ)) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) := by rw [Real.rpow_one]
        _ = (Real.log (N : ℝ)) ^ (γ + ε + 1) := by rw [← Real.rpow_add hLpos, add_comm]
    have hlog2R1M_le : Real.log (2 * (R₁ : ℝ) * (M : ℝ)) ≤ (γ + ε + 1) * Real.log (Real.log (N : ℝ)) := by
      calc Real.log (2 * (R₁ : ℝ) * (M : ℝ))
          ≤ Real.log ((Real.log (N : ℝ)) ^ (γ + ε + 1)) := Real.log_le_log (by positivity) h2R1M_le
        _ = (γ + ε + 1) * Real.log (Real.log (N : ℝ)) := Real.log_rpow hLpos _
    have hlog2R1M_nn : 0 ≤ Real.log (2 * (R₁ : ℝ) * (M : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1r : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR1_1
      have h1m : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      nlinarith only [h1r, h1m]
    have hterm_hd1 : 2 * (R₁ : ℝ) * (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) ≤
        (cφ / 8) * (M : ℝ) := by
      have hsqrtM : Real.sqrt (M : ℝ) / (M : ℝ) ≤ Real.sqrt 2 / (Real.log (N : ℝ)) ^ ((γ + ε) / 2) := by
        have h1 : Real.sqrt (M : ℝ) / (M : ℝ) = 1 / Real.sqrt (M : ℝ) := by
          have hne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
          rw [div_eq_div_iff hMpos.ne' hne, one_mul, Real.mul_self_sqrt hMpos.le]
        have hsqM : Real.sqrt ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ≤ Real.sqrt (M : ℝ) :=
          Real.sqrt_le_sqrt hMlo
        have hsqL : Real.sqrt ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) =
            (Real.log (N : ℝ)) ^ ((γ + ε) / 2) / Real.sqrt 2 := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one,
            one_div_mul_eq_div, Real.sqrt_eq_rpow ((Real.log (N : ℝ)) ^ (γ + ε)),
            ← Real.rpow_mul hLpos.le]
          congr 2; ring
        calc Real.sqrt (M : ℝ) / (M : ℝ)
            = 1 / Real.sqrt (M : ℝ) := h1
          _ ≤ 1 / ((Real.log (N : ℝ)) ^ ((γ + ε) / 2) / Real.sqrt 2) := by
              rw [← hsqL]; exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqM
          _ = Real.sqrt 2 / (Real.log (N : ℝ)) ^ ((γ + ε) / 2) := one_div_div ..
      have hpow_ll : (Real.log (Real.log (N : ℝ))) ^ β_exp * (Real.log (Real.log (N : ℝ))) ^ 2 =
          (Real.log (Real.log (N : ℝ))) ^ (β_exp + 2) := by
        rw [← Real.rpow_two (Real.log (Real.log (N : ℝ))), ← Real.rpow_add hll_pos]
      rw [← div_le_iff₀ hMpos]
      calc 2 * (R₁ : ℝ) * (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) / (M : ℝ)
          = 2 * (R₁ : ℝ) * Kφ1 * (C_grh + 1) * (Real.sqrt (M : ℝ) / (M : ℝ)) *
              (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2 := by ring
        _ ≤ 2 * (C_R1 * (Real.log (Real.log (N : ℝ))) ^ β_exp) * Kφ1 * (C_grh + 1) *
              (Real.sqrt 2 / (Real.log (N : ℝ)) ^ ((γ + ε) / 2)) *
              ((γ + ε + 1) * Real.log (Real.log (N : ℝ))) ^ 2 := by
            gcongr
        _ = 2 * C_R1 * Real.sqrt 2 * Kφ1 * (C_grh + 1) * (γ + ε + 1) ^ 2 *
              ((Real.log (Real.log (N : ℝ))) ^ β_exp * (Real.log (Real.log (N : ℝ))) ^ 2 /
                (Real.log (N : ℝ)) ^ ((γ + ε) / 2)) := by ring
        _ = 2 * C_R1 * Real.sqrt 2 * Kφ1 * (C_grh + 1) * (γ + ε + 1) ^ 2 *
              ((Real.log (Real.log (N : ℝ))) ^ (β_exp + 2) / (Real.log (N : ℝ)) ^ ((γ + ε) / 2)) := by
            rw [hpow_ll]
        _ ≤ cφ / 8 := hhd1.le
    have hterm_hd2 : 4 * Kφ0 * (R₁ : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2 ≤ (cφ / 8) * (M : ℝ) := by
      have hpow_ll : ((Real.log (Real.log (N : ℝ))) ^ β_exp) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 2 =
          (Real.log (Real.log (N : ℝ))) ^ (2 * β_exp + 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hll_pos.le, ← Real.rpow_two (Real.log (Real.log (N : ℝ))),
          ← Real.rpow_add hll_pos]
        congr 1; ring
      rw [← div_le_iff₀ hMpos]
      calc 4 * Kφ0 * (R₁ : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2 / (M : ℝ)
          ≤ 4 * Kφ0 * (C_R1 * (Real.log (Real.log (N : ℝ))) ^ β_exp) ^ 2 *
              ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) := by
            gcongr
        _ = 8 * Kφ0 * C_R1 ^ 2 * (γ + ε) ^ 2 *
              (((Real.log (Real.log (N : ℝ))) ^ β_exp) ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 2 /
                (Real.log (N : ℝ)) ^ (γ + ε)) := by ring
        _ = 8 * Kφ0 * C_R1 ^ 2 * (γ + ε) ^ 2 *
              ((Real.log (Real.log (N : ℝ))) ^ (2 * β_exp + 2) / (Real.log (N : ℝ)) ^ (γ + ε)) := by
            rw [hpow_ll]
        _ ≤ cφ / 8 := hhd2.le
    have hR1_N20' : (R₁ : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := hR1.trans hR1_N20
    have hM_N20' : (M : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := hMhi.trans hM_N20
    have hrepl_1 : (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) := by
      have h1 : 8 * Kφ0 * KW0 * KW1 * (R₁ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤
          8 * Kφ0 * KW0 * KW1 * C_R1 * (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hRC : (R₁ : ℝ) ≤ C_R1 * (N : ℝ) ^ (1 / 20 : ℝ) := by
          have hC1 : (1 : ℝ) ≤ C_R1 := by dsimp only [C_R1]; linarith only [show 0 ≤ (γ + ε) ^ β_exp by positivity]
          calc (R₁ : ℝ) ≤ 1 * (N : ℝ) ^ (1 / 20 : ℝ) := by simpa only [one_mul] using hR1_N20'
            _ ≤ C_R1 * (N : ℝ) ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right hC1 (by positivity)
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRC (by positivity : 0 ≤ 8 * Kφ0 * KW0 * KW1))
            (by positivity : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ))
      have h2 : 8 * Kφ0 * KW0 * KW1 * C_R1 * (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤
          (cW * cφ / 24) * (N : ℝ) := by
        rw [← div_le_iff₀ hNpos]
        have hsqN : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hne : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        calc 8 * Kφ0 * KW0 * KW1 * C_R1 * (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
            = 8 * Kφ0 * KW0 * KW1 * C_R1 * (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) /
                ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by rw [hsqN]
          _ = 8 * Kφ0 * KW0 * KW1 * C_R1 * ((N : ℝ) ^ (1 / 20 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [mul_div_mul_right _ _ hne, mul_div_assoc]
          _ ≤ cW * cφ / 24 := hnr1.le
      calc (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))
          = (M : ℝ) * (8 * Kφ0 * KW0 * KW1 * (R₁ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (M : ℝ) * ((cW * cφ / 24) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hMpos.le
        _ = (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) := by ring
    have hrepl_2 : (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) * (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) ≤
        (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) := by
      have hRM6 : (R₁ : ℝ) * (M : ℝ) ^ 6 ≤ (N : ℝ) ^ (7 / 20 : ℝ) := by
        calc (R₁ : ℝ) * (M : ℝ) ^ 6
            ≤ (N : ℝ) ^ (1 / 20 : ℝ) * ((N : ℝ) ^ (1 / 20 : ℝ)) ^ 6 := by gcongr
          _ = (N : ℝ) ^ (7 / 20 : ℝ) := by
              rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
              norm_num
      have hN_sub : (N : ℝ) ^ (7 / 20 : ℝ) / (N : ℝ) ^ 3 ≤ (N : ℝ) ^ (-(13 / 20 : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_sub hNpos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have h1 : (4 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((R₁ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 2) ≤
          (cW * cφ / 24) * (N : ℝ) := by
        rw [← div_le_iff₀ hNpos]
        calc (4 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((R₁ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 2) / (N : ℝ)
            = (4 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((R₁ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 3) := by ring
          _ ≤ (4 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((N : ℝ) ^ (7 / 20 : ℝ) / (N : ℝ) ^ 3) := by gcongr
          _ ≤ (4 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(13 / 20 : ℝ)) := by gcongr
          _ ≤ cW * cφ / 24 := hnr2.le
      calc (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) * (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))
          = (M : ℝ) * ((4 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((R₁ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 2)) := by ring
        _ ≤ (M : ℝ) * ((cW * cφ / 24) * (N : ℝ)) := mul_le_mul_of_nonneg_left h1 hMpos.le
        _ = (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) := by ring
    refine ⟨?_, ?_⟩
    · calc 2 * (R₁ : ℝ) * _ + 4 * Kφ0 * (R₁ : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2
          ≤ (cφ / 8) * (M : ℝ) + (cφ / 8) * (M : ℝ) := add_le_add hterm_hd1 hterm_hd2
        _ = (cφ / 4) * (M : ℝ) := by ring
    · calc (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) *
            (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) + KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))
          = (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) +
            (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) * (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) := by ring
        _ ≤ (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) + (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) :=
            (add_le_add hrepl_1 hrepl_2)
        _ = (cW * cφ / 12) * ((M : ℝ) * (N : ℝ)) := by ring
  · intro M hMlo hMhi hM16
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlogM_le : Real.log (M : ℝ) ≤ (γ + ε) * Real.log (Real.log (N : ℝ)) := by
      calc Real.log (M : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ (γ + ε)) := Real.log_le_log hMpos hMhi
        _ = (γ + ε) * Real.log (Real.log (N : ℝ)) := Real.log_rpow hLpos _
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hsqrt_prod : Real.sqrt (Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ))) * Real.sqrt (C₂_s * (M : ℝ)) =
        Real.sqrt (2 * C₂_s) * (M : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Real.log (M : ℝ)) := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_mul hC₂s.le,
        Real.sqrt_eq_rpow (Real.sqrt (M : ℝ)), Real.sqrt_eq_rpow (M : ℝ),
        ← Real.rpow_mul hMpos.le]
      have hM34 : (M : ℝ) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hMpos]; congr 1; norm_num
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc (M : ℝ) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * (Real.sqrt 2 * Real.sqrt (Real.log (M : ℝ))) *
            (Real.sqrt C₂_s * (M : ℝ) ^ (1 / 2 : ℝ))
          = (Real.sqrt 2 * Real.sqrt C₂_s) *
              ((M : ℝ) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) *
              Real.sqrt (Real.log (M : ℝ)) := by ring
        _ = _ := by rw [hM34]
    have hdivM : Real.log (M : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Real.log (M : ℝ))) / (M : ℝ) =
        (Real.log (M : ℝ)) ^ (3 / 2 : ℝ) / (M : ℝ) ^ (1 / 4 : ℝ) := by
      have hL32 : Real.log (M : ℝ) * Real.sqrt (Real.log (M : ℝ)) = (Real.log (M : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ (1 / 2 : ℝ)
            = (Real.log (M : ℝ)) ^ (1 : ℝ) * (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log (M : ℝ)) ^ (3 / 2 : ℝ) := by
              by_cases h0 : Real.log (M : ℝ) = 0
              · simp [h0]
              · rw [← Real.rpow_add (lt_of_le_of_ne hlogM_nn (Ne.symm h0))]; norm_num
      have hM14 : (M : ℝ) ^ (3 / 4 : ℝ) / (M : ℝ) = 1 / (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_eq_iff hMpos.ne', one_div_mul_eq_div,
          eq_div_iff (by positivity : (M : ℝ) ^ (1 / 4 : ℝ) ≠ 0),
          ← Real.rpow_add hMpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
      calc Real.log (M : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Real.log (M : ℝ))) / (M : ℝ)
          = (Real.log (M : ℝ) * Real.sqrt (Real.log (M : ℝ))) * ((M : ℝ) ^ (3 / 4 : ℝ) / (M : ℝ)) := by ring
        _ = (Real.log (M : ℝ)) ^ (3 / 2 : ℝ) * (1 / (M : ℝ) ^ (1 / 4 : ℝ)) := by rw [hL32, hM14]
        _ = _ := by rw [mul_one_div]
    have hM14_lo : (Real.log (N : ℝ)) ^ ((γ + ε) / 4) / 2 ^ (1 / 4 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hMlo (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le,
        one_div, Real.inv_rpow (by norm_num), ← div_eq_inv_mul] at h
      rwa [show (γ + ε) / 4 = (γ + ε) * (1 / 4 : ℝ) by ring]
    have hL32_le : (Real.log (M : ℝ)) ^ (3 / 2 : ℝ) ≤
        (γ + ε) ^ (3 / 2 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (3 / 2 : ℝ) := by
      calc (Real.log (M : ℝ)) ^ (3 / 2 : ℝ)
          ≤ ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hlogM_nn hlogM_le (by norm_num)
        _ = (γ + ε) ^ (3 / 2 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) hll_pos.le
    rw [← div_le_iff₀ (mul_pos hMpos hNpos)]
    calc (Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ) *
          Real.sqrt (Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ))) * Real.sqrt (C₂_s * (M : ℝ)) /
          ((M : ℝ) * (N : ℝ))
        = (Kφ0 + 1) * C₁_s * Real.sqrt (2 * C₂_s) *
            (Real.log (M : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Real.log (M : ℝ))) / (M : ℝ)) := by
          rw [mul_assoc ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)), hsqrt_prod]
          field_simp [hMpos.ne', hNpos.ne']
      _ = (Kφ0 + 1) * C₁_s * Real.sqrt (2 * C₂_s) * ((Real.log (M : ℝ)) ^ (3 / 2 : ℝ) / (M : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hdivM]
      _ ≤ (Kφ0 + 1) * C₁_s * Real.sqrt (2 * C₂_s) *
            (((γ + ε) ^ (3 / 2 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (3 / 2 : ℝ)) /
              ((Real.log (N : ℝ)) ^ ((γ + ε) / 4) / 2 ^ (1 / 4 : ℝ))) := by
          gcongr
      _ = (Kφ0 + 1) * C₁_s * Real.sqrt (2 * C₂_s) * 2 ^ (1 / 4 : ℝ) * (γ + ε) ^ (3 / 2 : ℝ) *
            ((Real.log (Real.log (N : ℝ))) ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ ((γ + ε) / 4)) := by
          rw [div_div_eq_mul_div]; ring
      _ ≤ cW * cφ / 24 := hpp16.le

private lemma pp_card_bound_lemma (M : ℕ) (hM16 : 16 ≤ M) :
    (((Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)).card : ℝ) ≤
      Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ)) := by
  have h1 : (((Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)).card : ℝ) ≤
      (Nat.sqrt M : ℝ) * (Nat.log 2 M : ℝ) := by
    exact_mod_cast proper_prime_power_card_le M (by omega)
  have hsqM : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le M)
  have hlog2M : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (M : ℝ) := by
    have h2p : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlg := Real.log_le_log (by positivity) h2p
    rw [Real.log_pow] at hlg
    have hlg2 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [hlg, hlg2, show (0 : ℝ) ≤ (Nat.log 2 M : ℝ) from Nat.cast_nonneg _]
  exact h1.trans (mul_le_mul hsqM hlog2M (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

private lemma tail_coef_bound_lemma {θ δ C₁ C₂ K_tot cW cφ γ ε α_exp β_exp : ℝ} {N M R₁ R₀ : ℕ}
    (hθ0 : 0 < θ) (hδpos : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hK_tot : 0 < K_tot)
    (hcW : 0 < cW) (hcφ : 0 < cφ) (hε : 0 < ε) (hγ_52 : 5 / 2 ≤ γ) (hβ_nn : 0 ≤ β_exp)
    (hL16 : 16 ≤ Real.log (N : ℝ)) (hMpos : 0 < (M : ℝ)) (hNpos : 0 < (N : ℝ)) (hM16 : 16 ≤ M)
    (hM_lo : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) ≤ (M : ℝ))
    (hlogM_le_ll : Real.log (M : ℝ) ≤ (γ + ε) * Real.log (Real.log (N : ℝ)))
    (hR₀_hi : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ α_exp + 1)
    (hR₁_ceil : (⌈(Real.log (M : ℝ)) ^ β_exp⌉₊ : ℝ) ≤ (R₁ : ℝ))
    (htail_ev : (4 * K_tot * C₁ / θ) *
      ((((Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) +
        ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
          ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2)) *
      ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂) ≤ cW * cφ / 36) :
    4 * K_tot * C₁ / θ * ((R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2)) *
      (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) ≤ (cW * cφ / 36) * ((M : ℝ) * (N : ℝ)) := by
  have hLpos : 0 < Real.log (N : ℝ) := by linarith only [hL16]
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith only [hL16])
  have hR₁_logM : (Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp ≤ (R₁ : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) hM_lo
    have h2 : (Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp ≤ (Real.log (M : ℝ)) ^ β_exp :=
      Real.rpow_le_rpow (Real.log_nonneg (by
        have h2le : (2 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) := by
          have hpow_le := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16] : (1 : ℝ) ≤ Real.log (N : ℝ))
            (by linarith only [hγ_52, hε] : (5 / 2 : ℝ) ≤ γ + ε))
          have h16_52 : (16 : ℝ) ^ (5 / 2 : ℝ) ≥ 4 := by norm_num
          have h16p := Real.rpow_le_rpow (by norm_num) hL16 (by norm_num : (0 : ℝ) ≤ 5 / 2)
          linarith only [hpow_le, h16_52, h16p]
        linarith only [h2le, hM_lo])) h1 hβ_nn
    exact h2.trans ((Nat.le_ceil _).trans hR₁_ceil)
  have hR1_pow : (R₁ : ℝ) ^ (-(θ / 2)) ≤
      ((Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) := by
    have hpos1 : 0 < (Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp := by
      refine Real.rpow_pos_of_pos (Real.log_pos ?_) _
      have h16pow : (16 : ℝ) ^ (5 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε) := by
        exact le_trans (Real.rpow_le_rpow (by norm_num) hL16 (by norm_num : (0 : ℝ) ≤ 5 / 2))
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16]) (by linarith only [hγ_52, hε]))
      have h1024 : (16 : ℝ) ^ (5 / 2 : ℝ) = 1024 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h16pow, h1024]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos1.le, ← one_div, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hpos1 _)
      (Real.rpow_le_rpow hpos1.le hR₁_logM (by positivity))
  have hM_neg_δ : (M : ℝ) ^ (-δ) ≤ ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) := by
    rw [Real.rpow_neg hMpos.le, Real.rpow_neg (by positivity), ← one_div, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hM_lo hδpos.le)
  have hR0_pos_θ : (R₀ : ℝ) ^ (θ / 2) ≤ ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hR₀_hi (by positivity)
  have hlogM_C2 : (Real.log (M : ℝ)) ^ C₂ ≤ ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ :=
    Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) hlogM_le_ll hC₂
  have hcoef_le : (4 * K_tot * C₁ / θ) * ((R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2)) *
        (Real.log (M : ℝ)) ^ C₂ ≤ cW * cφ / 36 := by
    have hmid : (R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2) ≤
        ((Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2) :=
      (add_le_add hR1_pow (mul_le_mul hM_neg_δ hR0_pos_θ (by positivity) (by positivity)))
    have hmul1 : ((R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2)) * (Real.log (M : ℝ)) ^ C₂ ≤
        (((Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2)) *
          ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ := by
      have hmid_nn : 0 ≤ ((Real.log ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2) :=
        (add_nonneg (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))).trans hmid
      exact mul_le_mul hmid hlogM_C2
        (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) C₂) hmid_nn
    calc (4 * K_tot * C₁ / θ) * ((R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2)) *
          (Real.log (M : ℝ)) ^ C₂
        = (4 * K_tot * C₁ / θ) *
            (((R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2)) * (Real.log (M : ℝ)) ^ C₂) := by ring
      _ ≤ (4 * K_tot * C₁ / θ) *
            ((((Real.log (1 / 2 * (Real.log (N : ℝ)) ^ (γ + ε))) ^ β_exp) ^ (-(θ / 2)) +
              ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
                ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (θ / 2)) *
            ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂) :=
          mul_le_mul_of_nonneg_left hmul1 (by positivity)
      _ ≤ cW * cφ / 36 := htail_ev
  exact mul_le_mul_of_nonneg_right hcoef_le (by positivity)

private lemma repl_coef_bound_lemma {θ δ C₁ C₂ C_gal K_s cW cφ γ ε α_exp : ℝ} {N M R₀ : ℕ}
    (hθ0 : 0 < θ) (hθ12 : θ ≤ 1 / 2) (hδpos : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hCgal : 0 < C_gal) (hK_s : 1 ≤ K_s) (hcW : 0 < cW) (hcφ : 0 < cφ) (hε : 0 < ε)
    (hL16 : 16 ≤ Real.log (N : ℝ)) (hMpos : 0 < (M : ℝ)) (hNpos : 0 < (N : ℝ)) (hM16 : 16 ≤ M)
    (hγpos : 0 < γ)
    (hM_lo : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) ≤ (M : ℝ))
    (hlogM_le_ll : Real.log (M : ℝ) ≤ (γ + ε) * Real.log (Real.log (N : ℝ)))
    (hR₀_hi : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ α_exp + 1)
    (hrepl_ev :
      (2 * C₁ * C_gal) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
        (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
          ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
        (Real.log (N : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 +
      (32 * C₁ * Real.sqrt C_gal * K_s) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
        (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) *
        Real.log (N : ℝ) / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ≤ cW * cφ / 36) :
    (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
      ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) *
      (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
    (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
      ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) *
      (N : ℝ) * Real.log (N : ℝ) ≤ (cW * cφ / 36) * ((M : ℝ) * (N : ℝ)) := by
  have hLpos : 0 < Real.log (N : ℝ) := by linarith only [hL16]
  have hcoef_le :
      (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
        ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) *
        (Real.log (N : ℝ)) ^ 2 / (M : ℝ) ^ 2 +
      (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
        ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) *
        Real.log (N : ℝ) / (M : ℝ) ≤ cW * cφ / 36 := by
    have hM_neg_δ : (M : ℝ) ^ (-δ) ≤ ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) := by
      rw [Real.rpow_neg hMpos.le, Real.rpow_neg (by positivity), ← one_div, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hM_lo hδpos.le)
    have hlogM_C2 : (Real.log (M : ℝ)) ^ C₂ ≤ ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ :=
      Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) hlogM_le_ll hC₂
    have hM2_lo' : ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_lo 2
    have hR0_2θ : (R₀ : ℝ) ^ (2 - θ) ≤ ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hR₀_hi (by linarith only [hθ12])
    have hR0_2 : (R₀ : ℝ) ^ 2 ≤ ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hR₀_hi 2
    have hR0_c1 : (R₀ : ℝ) ^ (1 - 3 * θ / 4) ≤ ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hR₀_hi (by linarith only [hθ12])
    have hR0_c2 : (R₀ : ℝ) ^ (1 + θ / 4) ≤ ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hR₀_hi (by linarith only [hθ0])
    have hq_num : (R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ) ≤
        ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
          ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) :=
      (add_le_add hR0_2θ (mul_le_mul hR0_2 hM_neg_δ (by positivity) (by positivity)))
    have hc_num : (R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4) ≤
        ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4) :=
      (add_le_add hR0_c1 (mul_le_mul hM_neg_δ hR0_c2 (by positivity) (by positivity)))
    have hlogN_sq : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by positivity
    have hL_nn : 0 ≤ Real.log (N : ℝ) := by linarith only [hL16]
    have hge_nn : 0 ≤ ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ :=
      Real.rpow_nonneg (mul_nonneg (add_nonneg hγpos.le hε.le) (Real.log_nonneg (by linarith only [hL16]))) C₂
    have hterm_q :
        (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
          ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) ^ 2 ≤
        (2 * C₁ * C_gal) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
          (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
            ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
          (Real.log (N : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 := by
      have h1 : (Real.log (M : ℝ)) ^ C₂ * ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) ≤
          ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
            (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
              ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) :=
        mul_le_mul hlogM_C2 hq_num
          (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hMpos.le _)))
          hge_nn
      have hnum :
          (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
            ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) * (Real.log (N : ℝ)) ^ 2 ≤
          (2 * C₁ * C_gal) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
            (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (2 - θ) +
              ((Real.log (N : ℝ)) ^ α_exp + 1) ^ 2 * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
            (Real.log (N : ℝ)) ^ 2 := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C₁ * C_gal by positivity)) hlogN_sq
      have hLHS_nn : 0 ≤ (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
          ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) * (Real.log (N : ℝ)) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) C₂))
          (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hMpos.le _))))
          hlogN_sq
      have hden_pos : 0 < ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 :=
        sq_pos_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _))
      calc (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
            ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) ^ 2
          ≤ (2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
              ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) * (Real.log (N : ℝ)) ^ 2 /
              ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 :=
            div_le_div_of_nonneg_left hLHS_nn hden_pos hM2_lo'
        _ ≤ _ := div_le_div_of_nonneg_right hnum hden_pos.le
    have hterm_c :
        (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
          ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) *
          Real.log (N : ℝ) / (M : ℝ) ≤
        (32 * C₁ * Real.sqrt C_gal * K_s) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
          (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
            ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
              ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) *
          Real.log (N : ℝ) / ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) := by
      have h1 : (Real.log (M : ℝ)) ^ C₂ *
            ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) ≤
          ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
            (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
              ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
                ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) :=
        mul_le_mul hlogM_C2 hc_num
          (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (mul_nonneg (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
          hge_nn
      have hnum :
          (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
            ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) *
            Real.log (N : ℝ) ≤
          (32 * C₁ * Real.sqrt C_gal * K_s) * ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ *
            (((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 - 3 * θ / 4) +
              ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) *
                ((Real.log (N : ℝ)) ^ α_exp + 1) ^ (1 + θ / 4)) *
            Real.log (N : ℝ) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * C₁ * Real.sqrt C_gal * K_s by positivity)) hL_nn
      have hLHS_nn : 0 ≤ (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
          ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) * Real.log (N : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) C₂))
          (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (mul_nonneg (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
          hL_nn
      have hden_pos : 0 < (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _)
      calc (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
            ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) * Real.log (N : ℝ) / (M : ℝ)
          ≤ (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
              ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) * Real.log (N : ℝ) /
              ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) :=
            div_le_div_of_nonneg_left hLHS_nn hden_pos hM_lo
        _ ≤ _ := div_le_div_of_nonneg_right hnum hden_pos.le
    exact (add_le_add hterm_q hterm_c).trans hrepl_ev
  calc
    _ = ((2 * C₁ * C_gal) * (Real.log (M : ℝ)) ^ C₂ *
              ((R₀ : ℝ) ^ (2 - θ) + (R₀ : ℝ) ^ 2 * (M : ℝ) ^ (-δ)) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) ^ 2 +
            (32 * C₁ * Real.sqrt C_gal * K_s) * (Real.log (M : ℝ)) ^ C₂ *
              ((R₀ : ℝ) ^ (1 - 3 * θ / 4) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (1 + θ / 4)) *
              Real.log (N : ℝ) / (M : ℝ)) * ((M : ℝ) * (N : ℝ)) := by
          field_simp [hMpos.ne']
    _ ≤ (cW * cφ / 36) * ((M : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef_le (by positivity)

open Classical in
lemma main_bridge_with_gallagher (hGalProp : GallagherMajorArcGrhProp)
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (φ : ℝ → ℝ) (θ δ C₁ C₂ : ℝ)
    (hφ_smooth : ∀ j : ℕ, ContDiff ℝ j φ)
    (hφ_nn : ∀ x : ℝ, 0 ≤ φ x)
    (hφ_supp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφ_pos : 0 < φ (3 / 4 : ℝ))
    (hθ0 : 0 < θ) (hθ12 : θ ≤ 1 / 2) (hδ0 : 1 / 5 < δ) (hδ12 : δ ≤ 1 / 2)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hSP : ∀ (M r : ℕ) (c : ℤ) (η : ℝ), 2 ≤ M → 1 ≤ r → r ≤ M → Int.gcd c r = 1 →
      |η| ≤ 1 / ((r : ℝ) * (M : ℝ)) →
      ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + η)‖ ≤
        C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |η|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
          (Real.log (M : ℝ)) ^ C₂)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let γ : ℝ := max (1 / θ + 1 / 2) (1 / δ)
      let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (γ + ε)⌋₊
      let P := (Finset.Icc 1 M).filter Nat.Prime
      c₀ * (P.card : ℝ) ≤
        ((P.filter (fun l => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 2)).card : ℝ) := by
  have hGRH_prog := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨C_grh, hCgrh, hGrh⟩ := hGRH_prog
  obtain ⟨M_cnt, hM_cnt16, hCard⟩ := card_primes_bounds_of_grh hCgrh hGrh
  have hLam_exists : ∃ M_lam : ℕ, 16 ≤ M_lam ∧ ∀ M : ℕ, M_lam ≤ M →
      ∑ m ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt m ≤ 2 * (M : ℝ) := by
    have hcomp := (tendsto_log_rpow_div_rpow 2 (1 / 2 : ℝ) (by norm_num)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
    have heq : (fun x : ℝ => C_grh * ((Real.log (2 * x)) ^ 2 / x ^ (1 / 2 : ℝ))) =ᶠ[atTop]
        (fun x : ℝ => (C_grh * (2 : ℝ) ^ (1 / 2 : ℝ)) *
          ((Real.log (2 * x)) ^ (2 : ℝ) / (2 * x) ^ (1 / 2 : ℝ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Real.rpow_two]
      rw [Real.mul_rpow (by norm_num) hx.le]
      have hne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have ht1 : Tendsto (fun x : ℝ => C_grh * ((Real.log (2 * x)) ^ 2 / x ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      rw [tendsto_congr' heq]
      simpa using hcomp.const_mul (C_grh * (2 : ℝ) ^ (1 / 2 : ℝ))
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    refine ⟨⌈X₁⌉₊ + 16, by omega, fun M hM => ?_⟩
    have hM16 : 16 ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMX : X₁ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈X₁⌉₊ ≤ M))
    have hbd := hX₁ (M : ℝ) hMX
    have hmul := mul_le_mul_of_nonneg_right hbd.le hMpos.le
    have hsq : (M : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hMpos.le]
    have hCgrh_le : C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 ≤ (M : ℝ) := by
      have hne : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have hdiv : (M : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (M : ℝ) := by
        rw [div_eq_iff hne]; exact hsq.symm.trans (mul_comm _ _)
      calc C_grh * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2
          = C_grh * ((Real.log (2 * (M : ℝ))) ^ 2 / (M : ℝ) ^ (1 / 2 : ℝ)) * (M : ℝ) := by
            rw [← hdiv]; ring
        _ ≤ 1 * (M : ℝ) := hmul
        _ = (M : ℝ) := one_mul _
    have hgrh1 := hGrh 1 1 M (by omega) (Nat.coprime_one_right 1) (by omega)
    have hpsi_eq : ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k % 1 = 1 % 1),
        ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt k := by
      rw [← sum_vonMangoldt_ap_eq]
      congr 1; ext m; simp [Nat.mod_one]
    rw [hpsi_eq, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hgrh1
    linarith [(abs_le.mp hgrh1).2]
  obtain ⟨M_lam, hM_lam16, hLam_bound⟩ := hLam_exists
  obtain ⟨C_gal, hCgal, N_gal, hN_gal, hGal⟩ :=
    hGalProp hGRH W_fn W_fn_contDiff W_fn_nonneg W_fn_support
  obtain ⟨cW, hcW, N₁, hN₁, hJ0⟩ :=
    J0_lower (W_fn_contDiff 0).continuous W_fn_nonneg W_fn_half_pos
  have hφ_supp01 : Function.support φ ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(hφ_supp hx).1], (hφ_supp hx).2⟩
  obtain ⟨cφ, hcφ, Mφ, hMφ, hΦ⟩ := sum_phi_lower (hφ_smooth 0).continuous hφ_nn hφ_pos
  obtain ⟨Kφ0, Kφ1, _, hKφ0, hKφ1, _, hφbdd, hφlip, _⟩ := bump_bounds hφ_smooth hφ_supp01
  have hW_supp01 : Function.support W_fn ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(W_fn_support hx).1], by linarith [(W_fn_support hx).2]⟩
  obtain ⟨KW0, KW1, KW2, hKW0, hKW1, hKW2, hWbdd, hWlip, hW2nd⟩ := bump_bounds W_fn_contDiff hW_supp01
  obtain ⟨K_tot, hK_tot, hTot⟩ := totient_inv_rpow_le (θ / 2) (by positivity)
  obtain ⟨K_s, hK_s, hTotSqrt⟩ := inv_sqrt_totient_le_rpow (θ / 4) (by positivity)
  obtain ⟨X_pp, hX_pp, hSelberg⟩ := primePairs_mul_log_sq_le
  obtain ⟨C₂_s, hC₂s, N₂_s, hN₂s, hSingL2⟩ := sum_singular_sq_le
  obtain ⟨C_P, hC_P, N_P, hN_P, hPrimeSingL2⟩ := sum_primes_singular_sq_le hGRH
  let C₁_s : ℝ := 4 * 4114 * (KW0 ^ 2 + 1)
  have hC₁s : 0 < C₁_s := by dsimp only [C₁_s]; positivity
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left ..
  have hε₀_1 : ε₀ ≤ 1 := min_le_right ..
  set γ : ℝ := max (1 / θ + 1 / 2) (1 / δ)
  have hγ_1 : 1 / θ + 1 / 2 ≤ γ := le_max_left ..
  have hγ_2 : 1 / δ ≤ γ := le_max_right ..
  have hγ_52 : 5 / 2 ≤ γ := by
    have : 2 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
    linarith
  have hδpos : 0 < δ := by linarith
  have hδγ : 1 ≤ δ * γ := by
    have := mul_le_mul_of_nonneg_left hγ_2 hδpos.le
    rwa [mul_one_div_cancel hδpos.ne'] at this
  let c₀ : ℝ := (cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) ^ 2 / (4 * C_P)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  -- Asymptotic inequalities in L = Real.log (N : ℝ)
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  set α_exp : ℝ := 1 / θ + ε₀ / 3
  set β_exp : ℝ := (2 * C₂ + 2) / θ
  have hα_pos : 0 < α_exp := by positivity
  have hβ_nn : 0 ≤ β_exp := by positivity
  have hA_M_lo : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) ≤ (⌊(Real.log (N : ℝ)) ^ (γ + ε)⌋₊ : ℝ) ∧
      (Real.log (N : ℝ)) ^ (γ + ε) - 1 ≤ (⌊(Real.log (N : ℝ)) ^ (γ + ε)⌋₊ : ℝ) ∧
      (⌊(Real.log (N : ℝ)) ^ (γ + ε)⌋₊ : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε) := by
    filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < γ + ε)).comp ht_log |>.eventually
      (eventually_ge_atTop (2 : ℝ))] with N hL2
    dsimp only [Function.comp_apply] at hL2
    have h1 := Nat.sub_one_lt_floor ((Real.log (N : ℝ)) ^ (γ + ε))
    have h2 := Nat.floor_le (by positivity : 0 ≤ (Real.log (N : ℝ)) ^ (γ + ε))
    exact ⟨by linarith, h1.le, h2⟩
  have hev_base : ∀ᶠ N : ℕ in atTop,
      (16 : ℝ) ≤ Real.log (N : ℝ) ∧
      (max ((M_cnt : ℝ)) (max (Mφ : ℝ) (max (M_lam : ℝ) 16))) ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) ∧
      (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε) / 2 := by
    have h1 := ((tendsto_rpow_atTop (by positivity : 0 < γ + ε)).comp ht_log).eventually
      (eventually_ge_atTop (2 * max (M_cnt : ℝ) (max (Mφ : ℝ) (max (M_lam : ℝ) 16)) + 2))
    filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)), h1] with N hL16 hM
    dsimp only [Function.comp_apply] at hM
    refine ⟨hL16, by linarith, ?_⟩
    have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
    have h52 : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε) / 2 := by
      have h12 : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε - 1) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h2 : (Real.log (N : ℝ)) ^ (γ + ε) = (Real.log (N : ℝ)) ^ (γ + ε - 1) * Real.log (N : ℝ) := by
        rw [← Real.rpow_add_one (by linarith : Real.log (N : ℝ) ≠ 0)]; congr 1; ring
      nlinarith only [hL16, h12, h2, show (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ (γ + ε - 1) by positivity]
    exact h52
  -- Key log/power limit helper: (log L)^a / L^b → 0 as N → ∞
  have hlog_pow_tend : ∀ a b : ℝ, 0 < b →
      Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ a / (Real.log (N : ℝ)) ^ b) atTop (𝓝 0) :=
    fun a b hb => (tendsto_log_rpow_div_rpow a b hb).comp ht_log
  -- 10 R₀ ≤ M and R₁ ≤ R₀ and tail term small
  have hev_R0_M : ∀ᶠ N : ℕ in atTop,
      10 * ((Real.log (N : ℝ)) ^ α_exp + 1) ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) := by
    have hgap : 0 < (γ + ε) - α_exp := by dsimp only [α_exp]; linarith
    have ht := (tendsto_rpow_neg_atTop hgap).comp ht_log
    have hlt := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40))
    filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)), hlt,
      ((tendsto_rpow_atTop (by positivity : 0 < γ + ε)).comp ht_log).eventually (eventually_ge_atTop (40 : ℝ))]
      with N hL16 hrat hM40
    dsimp only [Function.comp_apply] at hrat hM40
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hrat.le (Real.rpow_nonneg hLpos.le (γ + ε))
    have heq : (Real.log (N : ℝ)) ^ (-((γ + ε) - α_exp)) * (Real.log (N : ℝ)) ^ (γ + ε) =
        (Real.log (N : ℝ)) ^ α_exp := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    rw [heq] at hmul
    linarith
  have hev_R1_R0 : ∀ᶠ N : ℕ in atTop,
      (max (85000000 : ℝ) (((γ + ε) ^ β_exp + 1) * (Real.log (Real.log (N : ℝ))) ^ β_exp + 1)) ≤
        (Real.log (N : ℝ)) ^ α_exp := by
    have h1 := ((tendsto_rpow_atTop hα_pos).comp ht_log).eventually (eventually_ge_atTop (85000000 : ℝ))
    have h2lim : Tendsto (fun N : ℕ =>
        ((γ + ε) ^ β_exp + 1) * ((Real.log (Real.log (N : ℝ))) ^ β_exp / (Real.log (N : ℝ)) ^ α_exp))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hlog_pow_tend β_exp α_exp hα_pos).const_mul ((γ + ε) ^ β_exp + 1)
    have h2 := h2lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h3 := ((tendsto_rpow_atTop hα_pos).comp ht_log).eventually (eventually_ge_atTop (2 : ℝ))
    filter_upwards [ht_log.eventually (eventually_ge_atTop (16 : ℝ)), h1, h2, h3] with N hL16 h85 hrat hR2
    dsimp only [Function.comp_apply] at h85 hR2
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hrat.le (Real.rpow_nonneg hLpos.le α_exp)
    have heq : ((γ + ε) ^ β_exp + 1) * ((Real.log (Real.log (N : ℝ))) ^ β_exp / (Real.log (N : ℝ)) ^ α_exp) *
          (Real.log (N : ℝ)) ^ α_exp =
        ((γ + ε) ^ β_exp + 1) * (Real.log (Real.log (N : ℝ))) ^ β_exp := by
      field_simp [(Real.rpow_pos_of_pos hLpos α_exp).ne']
    rw [heq] at hmul
    exact max_le h85 (by linarith)
  have hev_tail_bound := ev_tail_bound_lemma hθ0 hθ12 hδpos hC₁ hC₂ (by linarith only [hK_tot]) hcW hcφ hε
    hε₀_pos hε₀_1 hγ_52 hδγ rfl rfl
  have hev_minor := ev_minor_lemma hθ0 hδpos hC₁ hC₂ hcW hcφ hε hε₀_pos hγ_52 hδγ rfl
  have hev_repl := ev_repl_lemma hθ0 hθ12 hδ0 hδpos hC₁ hC₂ hCgal hK_s hcW hcφ hε
    hε₀_pos hε₀_le hγ_1 hγ_52 hδγ rfl
  have hev_N_bounds := ev_N_bounds_lemma (X_pp := X_pp) (N_gal := N_gal) (N₁ := N₁)
    (N₂_s := N₂_s) (N_P := N_P) hε hα_pos hγ_52
  set R₁_ub : ℝ → ℝ := fun L =>
    max (85000000 : ℝ) (((γ + ε) ^ β_exp + 1) * (Real.log L) ^ β_exp + 1)
  have hev_head_repl_pp := ev_head_repl_pp_lemma (C_grh := C_grh) (Kφ0 := Kφ0) (Kφ1 := Kφ1)
    (KW0 := KW0) (KW1 := KW1) (KW2 := KW2)
    hCgrh.le (by positivity) (by positivity) hcφ hcW (by positivity) (by positivity) (by positivity)
    hC₁s hC₂s hε hγ_52 hβ_nn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hA_M_lo.and (hev_base.and (hev_R0_M.and (hev_R1_R0.and
      (hev_tail_bound.and (hev_minor.and (hev_repl.and (hev_N_bounds.and hev_head_repl_pp))))))))
  refine ⟨c₀, hc₀, max N₀ 20000, fun N hN hEven => ?_⟩
  intro γ M P
  obtain ⟨⟨hM_lo, _, hM_hi⟩, ⟨hL16, hM_maxbase, hLsqrt_M⟩, hR0M_ev, hR1R0_ev,
    htail_ev, hminor_ev, hrepl_ev, ⟨hM_52, hL4_N, hM2_sqrt, h5M2_N, h8M2_N, h2R0_4, h2Xpp_N, hN_max⟩,
    ⟨hHeadRepl_ev, hPP_ev⟩⟩ := hN₀ N ((le_max_left ..).trans hN)
  have hN10000 : 10000 ≤ N := by
    have : 20000 ≤ N := (le_max_right ..).trans hN; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have : (1 : ℝ) < Real.log (N : ℝ) := by linarith
    exact Real.log_pos this
  set R₀ : ℕ := ⌈(Real.log (N : ℝ)) ^ α_exp⌉₊
  set R₁ : ℕ := max 85000000 ⌈(Real.log (M : ℝ)) ^ β_exp⌉₊
  have hM_ge_base : max M_cnt (max Mφ (max M_lam 16)) ≤ M := by
    have : (max M_cnt (max Mφ (max M_lam 16)) : ℝ) ≤ (M : ℝ) := by
      calc (max M_cnt (max Mφ (max M_lam 16)) : ℝ)
          = max (M_cnt : ℝ) (max (Mφ : ℝ) (max (M_lam : ℝ) 16)) := by push_cast; rfl
        _ ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε) := hM_maxbase
        _ ≤ (M : ℝ) := hM_lo
    exact_mod_cast this
  have hM_cnt : M_cnt ≤ M := (le_max_left ..).trans hM_ge_base
  have hM_phi : Mφ ≤ M := ((le_max_left ..).trans (le_max_right ..)).trans hM_ge_base
  have hM_lam : M_lam ≤ M := ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hM_ge_base
  have hM16 : 16 ≤ M := ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hM_ge_base
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR₀_lo : (Real.log (N : ℝ)) ^ α_exp ≤ (R₀ : ℝ) := Nat.le_ceil _
  have hR₀_hi : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ α_exp + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hR₀4 : 4 ≤ R₀ := by
    have h1 : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ α_exp := by
      have h2θ : (2 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith only [hθ12]
      have h2α : (2 : ℝ) ≤ α_exp := by dsimp only [α_exp]; linarith only [h2θ, hε₀_pos]
      calc (4 : ℝ) ≤ 16 ^ (2 : ℝ) := by norm_num
        _ ≤ (Real.log (N : ℝ)) ^ α_exp := by
            exact le_trans (Real.rpow_le_rpow (by norm_num) hL16 (by norm_num))
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16]) h2α)
    exact_mod_cast (h1.trans hR₀_lo)
  have h10R₀M : 10 * R₀ ≤ M := by
    have : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by linarith only [hR₀_hi, hR0M_ev, hM_lo]
    exact_mod_cast this
  have hR₁_85 : 85000000 ≤ R₁ := le_max_left ..
  have hlogM_le_ll : Real.log (M : ℝ) ≤ (γ + ε) * Real.log (Real.log (N : ℝ)) := by
    calc Real.log (M : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ (γ + ε)) := Real.log_le_log hMpos hM_hi
      _ = (γ + ε) * Real.log (Real.log (N : ℝ)) := Real.log_rpow hLpos _
  have hR₁_ub : (R₁ : ℝ) ≤ R₁_ub (Real.log (N : ℝ)) := by
    dsimp only [R₁, R₁_ub]
    push_cast
    refine max_le (le_max_left ..) ?_
    refine le_max_of_le_right ?_
    have h1 : (⌈(Real.log (M : ℝ)) ^ β_exp⌉₊ : ℝ) ≤ (Real.log (M : ℝ)) ^ β_exp + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (Real.log (M : ℝ)) ^ β_exp ≤ ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ β_exp :=
      Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) hlogM_le_ll hβ_nn
    have h3 : ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ β_exp =
        (γ + ε) ^ β_exp * (Real.log (Real.log (N : ℝ))) ^ β_exp :=
      Real.mul_rpow (by positivity) hll_pos.le
    have hllβ_nn : 0 ≤ (Real.log (Real.log (N : ℝ))) ^ β_exp := by positivity
    nlinarith only [h1, h2, h3, hllβ_nn]
  have hR₁R₀ : R₁ ≤ R₀ := by
    have : (R₁ : ℝ) ≤ (R₀ : ℝ) := hR₁_ub.trans (hR1R0_ev.trans hR₀_lo)
    exact_mod_cast this
  have hM4_N : (M : ℝ) ^ 4 ≤ (N : ℝ) := (pow_le_pow_left₀ hMpos.le hM_hi 4).trans hL4_N
  have hM2_sqrt_N : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    (pow_le_pow_left₀ hMpos.le hM_hi 2).trans hM2_sqrt
  have h5M2_lt : 5 * (2 * M ^ 2) < N := by
    have : 5 * (2 * (M : ℝ) ^ 2) < (N : ℝ) := by
      have hsq : (M : ℝ) ^ 2 ≤ ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 := pow_le_pow_left₀ hMpos.le hM_hi 2
      linarith only [hsq, h5M2_N]
    exact_mod_cast this
  have h8MN : 8 * M ^ 2 ≤ N := by
    have : 8 * (M : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hsq : (M : ℝ) ^ 2 ≤ ((Real.log (N : ℝ)) ^ (γ + ε)) ^ 2 := pow_le_pow_left₀ hMpos.le hM_hi 2
      linarith only [hsq, h8M2_N]
    exact_mod_cast this
  have hM_52' : (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) ≤ (M : ℝ) := hM_52.trans hM_lo
  have h2R0_4' : (2 * (R₀ : ℝ)) ^ 4 ≤ (N : ℝ) := by
    have h1 : (2 * (R₀ : ℝ)) ^ 4 ≤ (2 * ((Real.log (N : ℝ)) ^ α_exp + 1)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hR₀_hi]) 4
    exact h1.trans h2R0_4
  obtain ⟨K, hKeq⟩ := even_iff_two_dvd.mp hEven
  have hKeq' : N = 2 * K := hKeq
  have hM2K : M ^ 2 ≤ K := by omega
  have hN_gal' : N_gal ≤ N := by exact_mod_cast (le_max_left ..).trans hN_max
  have hN1' : N₁ ≤ N := by exact_mod_cast ((le_max_left ..).trans (le_max_right ..)).trans hN_max
  have hN2s' : N₂_s ≤ N := by
    exact_mod_cast ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hN_max
  have hNP' : N_P ≤ N := by
    exact_mod_cast (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hN_max)))
  have hΛ_le : ∑ m ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt m ≤ 2 * (M : ℝ) :=
    hLam_bound M hM_lam
  have ⟨hHeadErr, hReplErr⟩ := hHeadRepl_ev M R₁ hM_lo hM_hi hM16 (by omega) hR₁_ub
  have hHeadMain := major_arc_head_lower hKφ0 hKφ1 hcW hcφ hCgrh (hφ_smooth 0).continuous
    hφ_nn hφ_supp hφbdd hφlip hGrh hKW0 hKW1 hKW2 hWbdd hWlip hW2nd
    (by omega) hKeq' (by omega) hR₁_85 hR₁R₀ h10R₀M hM2K hM2_sqrt_N h5M2_lt
    (hJ0 N hN1') (hΦ M hM_phi) hΛ_le hHeadErr hReplErr
  have hTailMain_raw := major_arc_tail_bound hθ0 hθ12 hδpos hC₁ hC₂ hK_tot hTot
    (fun M r c η hM hr hrM hcop hη => hSP M r c η hM hr hrM hcop hη)
    (by omega : 2 ≤ N) (by omega : 2 ≤ M) h10R₀M (by omega : 1 ≤ R₁) hR₁R₀
  have hTailMain_le := hTailMain_raw.trans (tail_coef_bound_lemma hθ0 hδpos hC₁ hC₂
    (by linarith only [hK_tot]) hcW hcφ hε hγ_52 hβ_nn hL16 hMpos hNpos hM16 hM_lo hlogM_le_ll
    hR₀_hi (by exact_mod_cast le_max_right 85000000 ⌈(Real.log (M : ℝ)) ^ β_exp⌉₊) htail_ev)
  have hMinorErr_le : ‖∫ α in Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
        ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2,
      P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)‖ ≤
      (cW * cφ / 36) * ((M : ℝ) * (N : ℝ)) := by
    have hraw := minor_integral_bound_SP hθ0 hδpos hC₁ hC₂
      (fun M r c η hM hr hrM hcop hη => hSP M r c η hM hr hrM hcop hη)
      (by omega : 2 ≤ N) hR₀4 h10R₀M
    refine hraw.trans ?_
    have hR0_neg : ((R₀ : ℝ) / 4) ^ (-θ) ≤ ((Real.log (N : ℝ)) ^ α_exp / 4) ^ (-θ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← one_div, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by linarith) hθ0.le)
    have hM_neg_δ : (M : ℝ) ^ (-δ) ≤ ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ) := by
      rw [Real.rpow_neg hMpos.le, Real.rpow_neg (by positivity), ← one_div, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hM_lo hδpos.le)
    have hlogM_C2 : (Real.log (M : ℝ)) ^ C₂ ≤ ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ :=
      Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) hlogM_le_ll hC₂
    have hcoef_le : (2 * C₁) * (((R₀ : ℝ) / 4) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂ *
          Real.log (N : ℝ) ≤ cW * cφ / 36 := by
      calc
        _ ≤ (2 * C₁) * (((Real.log (N : ℝ)) ^ α_exp / 4) ^ (-θ) +
              ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (γ + ε)) ^ (-δ)) *
              ((γ + ε) * Real.log (Real.log (N : ℝ))) ^ C₂ * Real.log (N : ℝ) := by gcongr
        _ ≤ cW * cφ / 36 := hminor_ev
    exact mul_le_mul_of_nonneg_right hcoef_le (by positivity)
  have hGalN : ∀ (q : ℕ) (Δ : ℝ), 1 ≤ q → q ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
        (-Δ) Δ MeasureTheory.volume ≤
      C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro q Δ hq1 hq2 hΔ1 hΔ2
    have hq4 : q ^ 4 ≤ N := by
      have : (q : ℝ) ^ 4 ≤ (N : ℝ) := by
        calc (q : ℝ) ^ 4 ≤ (2 * (R₀ : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq2) 4
          _ ≤ (N : ℝ) := h2R0_4'
      exact_mod_cast this
    exact hGal N q Δ hN_gal' hq1 hq4 hΔ1 hΔ2
  have hReplErr_raw := major_arc_replacement_error_SP hθ0 hθ12 hδpos hC₁ hC₂ hCgal hK_s hTotSqrt
    (fun M r c η hM hr hrM hcop hη => hSP M r c η hM hr hrM hcop hη)
    (by omega : 2 ≤ N) (by omega : 1 ≤ R₀) h10R₀M h8MN hGalN
  have hReplErr_le := hReplErr_raw.trans (repl_coef_bound_lemma hθ0 hθ12 hδpos hC₁ hC₂ hCgal hK_s
    hcW hcφ hε hL16 hMpos hNpos hM16 (by linarith only [hγ_52]) hM_lo hlogM_le_ll hR₀_hi hrepl_ev)
  have hsum_lower : (cW * cφ / 12) * ((M : ℝ) * (N : ℝ)) ≤
      Finset.sum (Finset.Icc 1 M) (fun m =>
        (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2)) := by
    rw [← circle_identity_SP φ N M (by omega : 2 * M ^ 2 < N),
      circle_split_four_SP (φ := φ) (by omega : 1 ≤ R₁) hR₁R₀ h10R₀M]
    simp only [Complex.add_re]
    have hre1 := neg_le.mp (((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hTailMain_le)
    have hre2 := neg_le.mp (((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hReplErr_le)
    have hre3 : -((cW * cφ / 36) * ((M : ℝ) * (N : ℝ))) ≤
        (∫ α in Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
          ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2,
          P_sum W_fn N α ^ 2 * S_P_fn φ M (2 * α) * e (-(N : ℝ) * α)).re :=
      neg_le.mp (((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hMinorErr_le)
    calc (cW * cφ / 12) * ((M : ℝ) * (N : ℝ))
        = (cW * cφ / 6) * ((M : ℝ) * (N : ℝ)) +
            -((cW * cφ / 36) * ((M : ℝ) * (N : ℝ))) +
            -((cW * cφ / 36) * ((M : ℝ) * (N : ℝ))) +
            -((cW * cφ / 36) * ((M : ℝ) * (N : ℝ))) := by ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add hHeadMain hre1) hre2) hre3
  -- Split Icc 1 M into primes P, proper prime powers PP, and non-prime-powers
  let PP := (Finset.Icc 1 M).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)
  let NP := (Finset.Icc 1 M).filter (fun m => ¬ IsPrimePow m)
  have hpart : Finset.Icc 1 M = (P ∪ PP) ∪ NP := by
    ext m; simp only [P, PP, NP, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      by_cases hpp : IsPrimePow m
      · by_cases hp : Nat.Prime m
        · exact Or.inl (Or.inl ⟨hm, hp⟩)
        · exact Or.inl (Or.inr ⟨hm, hpp, hp⟩)
      · exact Or.inr ⟨hm, hpp⟩
    · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
  have hd1 : Disjoint P PP := by
    rw [Finset.disjoint_left]; intro m h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hd2 : Disjoint (P ∪ PP) NP := by
    rw [Finset.disjoint_left]; intro m h1 h2
    have hnp := (Finset.mem_filter.mp h2).2
    rw [Finset.mem_union] at h1
    rcases h1 with hp | hpp
    · exact hnp (Finset.mem_filter.mp hp).2.isPrimePow
    · exact hnp (Finset.mem_filter.mp hpp).2.1
  have hNP_zero : ∑ m ∈ NP, (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) *
      R_W_fn W_fn N (N - 2 * m ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hm).2, mul_zero, zero_mul]
  have hsplit_sum :
      Finset.sum (Finset.Icc 1 M) (fun m =>
        (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2)) =
      ∑ m ∈ P, (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2) +
      ∑ m ∈ PP, (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2) := by
    conv_lhs => rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, hNP_zero, add_zero]
  have hPP_bound :
      ∑ m ∈ PP, (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2) ≤
      (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) := by
    have hsieve_all : ∀ m ∈ Finset.Icc 1 M,
        0 ≤ CentralSelberg.singular (N - 2 * m ^ 2) ∧
        R_W_fn W_fn N (N - 2 * m ^ 2) ≤ C₁_s * (N : ℝ) * CentralSelberg.singular (N - 2 * m ^ 2) := by
      intro m hm
      exact sieve_conjunct_bound hKW0 W_fn_nonneg hWbdd (by omega) (by exact_mod_cast h2Xpp_N) hKeq' h5M2_lt
        hSelberg m hm
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hterm_PP : ∀ m ∈ PP,
        (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2) ≤
        ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) * CentralSelberg.singular (N - 2 * m ^ 2) := by
      intro m hm
      have hmI := (Finset.mem_filter.mp hm).1
      have hm_le_M : m ≤ M := (Finset.mem_Icc.mp hmI).2
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hmI).1
      have hφ_le : φ ((m : ℝ) / (M : ℝ)) ≤ Kφ0 + 1 := by
        linarith only [(abs_le.mp (hφbdd ((m : ℝ) / (M : ℝ)))).2]
      have hΛ_le_M : ArithmeticFunction.vonMangoldt m ≤ Real.log (M : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hm_pos) (by exact_mod_cast hm_le_M))
      have hφΛ_le : φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m ≤ (Kφ0 + 1) * Real.log (M : ℝ) :=
        mul_le_mul hφ_le hΛ_le_M ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      have hRW_nn : 0 ≤ R_W_fn W_fn N (N - 2 * m ^ 2) := by
        unfold R_W_fn
        exact Finset.sum_nonneg fun p _ => mul_nonneg
          (mul_nonneg (W_fn_nonneg _) (by unfold θw; split_ifs <;> positivity))
          (mul_nonneg (W_fn_nonneg _) (by unfold θw; split_ifs <;> positivity))
      calc (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2)
          ≤ ((Kφ0 + 1) * Real.log (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2) :=
            mul_le_mul_of_nonneg_right hφΛ_le hRW_nn
        _ ≤ ((Kφ0 + 1) * Real.log (M : ℝ)) * (C₁_s * (N : ℝ) * CentralSelberg.singular (N - 2 * m ^ 2)) :=
            mul_le_mul_of_nonneg_left (hsieve_all m hmI).2 (by positivity)
        _ = ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) * CentralSelberg.singular (N - 2 * m ^ 2) := by ring
    have hcs_PP : (∑ m ∈ PP, CentralSelberg.singular (N - 2 * m ^ 2)) ^ 2 ≤
        (PP.card : ℝ) * ∑ m ∈ PP, (CentralSelberg.singular (N - 2 * m ^ 2)) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq PP (fun _ => (1 : ℝ)) (fun m => CentralSelberg.singular (N - 2 * m ^ 2))
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hPP_card : (PP.card : ℝ) ≤ Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ)) :=
      pp_card_bound_lemma M hM16
    have hL2_PP : ∑ m ∈ PP, (CentralSelberg.singular (N - 2 * m ^ 2)) ^ 2 ≤ C₂_s * (M : ℝ) := by
      have hM2_L2 : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) := by
        have h1 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_two (Real.log (N : ℝ))]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL16]) (by norm_num)
        exact h1.trans hM_52'
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => sq_nonneg _).trans
        (hSingL2 N M hN2s' hEven hM2_L2 hM4_N)
    have hsum_sing_PP : ∑ m ∈ PP, CentralSelberg.singular (N - 2 * m ^ 2) ≤
        Real.sqrt (Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ))) * Real.sqrt (C₂_s * (M : ℝ)) := by
      have hsq1 : (∑ m ∈ PP, CentralSelberg.singular (N - 2 * m ^ 2)) ^ 2 ≤
          (Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ))) * (C₂_s * (M : ℝ)) :=
        hcs_PP.trans (mul_le_mul hPP_card hL2_PP (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      exact (Real.le_sqrt_of_sq_le hsq1).trans_eq
        (Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hlogM_nn)) (C₂_s * (M : ℝ)))
    calc ∑ m ∈ PP, (φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) * R_W_fn W_fn N (N - 2 * m ^ 2)
        ≤ ∑ m ∈ PP, ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) * CentralSelberg.singular (N - 2 * m ^ 2) :=
          Finset.sum_le_sum hterm_PP
      _ = ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) * ∑ m ∈ PP, CentralSelberg.singular (N - 2 * m ^ 2) :=
          (Finset.mul_sum ..).symm
      _ ≤ ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) *
            (Real.sqrt (Real.sqrt (M : ℝ) * (2 * Real.log (M : ℝ))) * Real.sqrt (C₂_s * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_sing_PP (by positivity)
      _ ≤ (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) := by
            rw [← mul_assoc]; exact hPP_ev M hM_lo hM_hi hM16
  have hP_sum_ge : (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) ≤
      ∑ l ∈ P, (φ ((l : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt l) * R_W_fn W_fn N (N - 2 * l ^ 2) := by
    linarith only [hsum_lower, hsplit_sum, hPP_bound]
  -- Restrict to P_rep := {l ∈ P | ∃ p₁ p₂ prime, N = p₁ + p₂ + 2 * l^2}
  let P_rep := P.filter (fun l => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 2)
  have hRW_zero : ∀ l ∈ P, l ∉ P_rep → R_W_fn W_fn N (N - 2 * l ^ 2) = 0 := by
    intro l hl hnot
    have hlM : l ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
    have hl2 : 2 * l ^ 2 < N := by
      have : l ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hlM 2
      omega
    unfold R_W_fn
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_range] at hp
    by_cases hp1 : Nat.Prime p
    · by_cases hp2 : Nat.Prime (N - 2 * l ^ 2 - p)
      · exfalso; apply hnot
        refine Finset.mem_filter.mpr ⟨hl, p, N - 2 * l ^ 2 - p, hp1, hp2, by omega⟩
      · simp [θw, hp2]
    · simp [θw, hp1]
  have hP_to_Prep :
      ∑ l ∈ P, (φ ((l : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt l) * R_W_fn W_fn N (N - 2 * l ^ 2) =
      ∑ l ∈ P_rep, (φ ((l : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt l) * R_W_fn W_fn N (N - 2 * l ^ 2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset ..) fun l hl hnot => ?_
    rw [hRW_zero l hl hnot, mul_zero]
  rw [hP_to_Prep] at hP_sum_ge
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hPrep_sing_le :
      ∑ l ∈ P_rep, (φ ((l : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt l) * R_W_fn W_fn N (N - 2 * l ^ 2) ≤
      ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) * ∑ l ∈ P_rep, CentralSelberg.singular (N - 2 * l ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hlP := (Finset.mem_filter.mp hl).1
    have hlI := (Finset.mem_filter.mp hlP).1
    have hlM : l ≤ M := (Finset.mem_Icc.mp hlI).2
    have hl_pos : 0 < l := (Finset.mem_Icc.mp hlI).1
    have hφ_le : φ ((l : ℝ) / (M : ℝ)) ≤ Kφ0 + 1 := by linarith only [(abs_le.mp (hφbdd ((l : ℝ) / (M : ℝ)))).2]
    have hΛ_le_M : ArithmeticFunction.vonMangoldt l ≤ Real.log (M : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hl_pos) (by exact_mod_cast hlM))
    have hφΛ_le : φ ((l : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt l ≤ (Kφ0 + 1) * Real.log (M : ℝ) :=
      mul_le_mul hφ_le hΛ_le_M ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    have hRW_nn : 0 ≤ R_W_fn W_fn N (N - 2 * l ^ 2) := by
      unfold R_W_fn
      exact Finset.sum_nonneg fun p _ => mul_nonneg
        (mul_nonneg (W_fn_nonneg _) (by unfold θw; split_ifs <;> positivity))
        (mul_nonneg (W_fn_nonneg _) (by unfold θw; split_ifs <;> positivity))
    have hs := (sieve_conjunct_bound hKW0 W_fn_nonneg hWbdd (by omega) (by exact_mod_cast h2Xpp_N)
      hKeq' h5M2_lt hSelberg l hlI).2
    calc (φ ((l : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt l) * R_W_fn W_fn N (N - 2 * l ^ 2)
        ≤ ((Kφ0 + 1) * Real.log (M : ℝ)) * R_W_fn W_fn N (N - 2 * l ^ 2) :=
          mul_le_mul_of_nonneg_right hφΛ_le hRW_nn
      _ ≤ ((Kφ0 + 1) * Real.log (M : ℝ)) * (C₁_s * (N : ℝ) * CentralSelberg.singular (N - 2 * l ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) * CentralSelberg.singular (N - 2 * l ^ 2) := by ring
  have hsum_sing_ge : (cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) * ((M : ℝ) / Real.log (M : ℝ)) ≤
      ∑ l ∈ P_rep, CentralSelberg.singular (N - 2 * l ^ 2) := by
    have hden_pos : 0 < (Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ) := by positivity
    calc (cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) * ((M : ℝ) / Real.log (M : ℝ))
        = (cW * cφ / 24) * ((M : ℝ) * (N : ℝ)) / ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) := by
          field_simp [hNpos.ne', hlogM_pos.ne']
      _ ≤ (((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) *
            ∑ l ∈ P_rep, CentralSelberg.singular (N - 2 * l ^ 2)) /
            ((Kφ0 + 1) * Real.log (M : ℝ) * C₁_s * (N : ℝ)) :=
          div_le_div_of_nonneg_right (hP_sum_ge.trans hPrep_sing_le) hden_pos.le
      _ = ∑ l ∈ P_rep, CentralSelberg.singular (N - 2 * l ^ 2) :=
          mul_div_cancel_left₀ _ hden_pos.ne'
  have hcs_Prep : (∑ l ∈ P_rep, CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 ≤
      (P_rep.card : ℝ) * ∑ l ∈ P_rep, (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P_rep (fun _ => (1 : ℝ)) (fun l => CentralSelberg.singular (N - 2 * l ^ 2))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hL2_P : ∑ l ∈ P_rep, (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 ≤
      C_P * ((M : ℝ) / Real.log (M : ℝ)) := by
    calc ∑ l ∈ P_rep, (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2
        ≤ ∑ l ∈ P, (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => sq_nonneg _
      _ ≤ C_P * ((M : ℝ) / Real.log (M : ℝ)) := hPrimeSingL2 N M hNP' hEven hM_52' hM4_N
  have hPrep_ge_Mlog : ((cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) ^ 2 / C_P) * ((M : ℝ) / Real.log (M : ℝ)) ≤
      (P_rep.card : ℝ) := by
    have hsq1 : (cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) ^ 2 * ((M : ℝ) / Real.log (M : ℝ)) ^ 2 ≤
        (P_rep.card : ℝ) * (C_P * ((M : ℝ) / Real.log (M : ℝ))) := by
      calc
        _ = ((cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) * ((M : ℝ) / Real.log (M : ℝ))) ^ 2 := by ring
        _ ≤ (∑ l ∈ P_rep, CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum_sing_ge 2
        _ ≤ (P_rep.card : ℝ) * ∑ l ∈ P_rep, (CentralSelberg.singular (N - 2 * l ^ 2)) ^ 2 := hcs_Prep
        _ ≤ (P_rep.card : ℝ) * (C_P * ((M : ℝ) / Real.log (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hL2_P (Nat.cast_nonneg _)
    have hML_pos : 0 < (M : ℝ) / Real.log (M : ℝ) := div_pos hMpos hlogM_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hC_P]
    have hmul_le : ((cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) ^ 2 * ((M : ℝ) / Real.log (M : ℝ))) *
        ((M : ℝ) / Real.log (M : ℝ)) ≤ ((P_rep.card : ℝ) * C_P) * ((M : ℝ) / Real.log (M : ℝ)) := by
      calc
        _ = (cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) ^ 2 * ((M : ℝ) / Real.log (M : ℝ)) ^ 2 := by ring
        _ ≤ (P_rep.card : ℝ) * (C_P * ((M : ℝ) / Real.log (M : ℝ))) := hsq1
        _ = ((P_rep.card : ℝ) * C_P) * ((M : ℝ) / Real.log (M : ℝ)) := by ring
    exact le_of_mul_le_mul_right hmul_le hML_pos
  have hP_hi : (P.card : ℝ) ≤ 4 * ((M : ℝ) / Real.log (M : ℝ)) := (hCard M hM_cnt).2
  calc c₀ * (P.card : ℝ) ≤ c₀ * (4 * ((M : ℝ) / Real.log (M : ℝ))) := mul_le_mul_of_nonneg_left hP_hi hc₀.le
    _ = ((cW * cφ / (24 * (Kφ0 + 1) * C₁_s)) ^ 2 / C_P) * ((M : ℝ) / Real.log (M : ℝ)) := by
        dsimp only [c₀]; ring
    _ ≤ (P_rep.card : ℝ) := hPrep_ge_Mlog

end

end Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrhAux

open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrhAux
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.MajorMain

theorem Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (φ : ℝ → ℝ) (θ δ C₁ C₂ : ℝ), (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) → Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 → 0 < φ (3 / 4) → 0 < θ → θ ≤ 1 / 2 → 1 / 5 < δ → δ ≤ 1 / 2 → 0 < C₁ → 0 ≤ C₂ → (∀ (M r : ℕ) (c : ℤ) (η : ℝ), 2 ≤ M → 1 ≤ r → r ≤ M → Int.gcd c r = 1 → |η| ≤ 1 / ((r : ℝ) * (M : ℝ)) → let S_P : ℂ := Finset.sum (Finset.Icc 1 M) (fun n => ((φ ((n : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + η)) : ℝ) : ℂ) * Complex.I)); ‖S_P‖ ≤ C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |η|)) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂) → ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let γ : ℝ := max (1 / θ + 1 / 2) (1 / δ); let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (γ + ε)⌋₊; let P := (Finset.Icc 1 M).filter Nat.Prime; c₀ * (P.card : ℝ) ≤ ((P.filter (fun l => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ 2)).card : ℝ)) := by
  intro hGRH φ θ δ C₁ C₂ hφ_smooth hφ_nn hφ_supp hφ_pos hθ0 hθ12 hδ0 hδ12 hC₁ hC₂ hSP ε hε
  exact main_bridge_with_gallagher Conjectures.Goldbach.SingleNGallagherMajorArcGrh hGRH
    φ θ δ C₁ C₂ hφ_smooth hφ_nn hφ_supp hφ_pos hθ0 hθ12 hδ0 hδ12 hC₁ hC₂
    (fun M r c η hM hr hrM hcop hη => hSP M r c η hM hr hrM hcop hη) ε hε


