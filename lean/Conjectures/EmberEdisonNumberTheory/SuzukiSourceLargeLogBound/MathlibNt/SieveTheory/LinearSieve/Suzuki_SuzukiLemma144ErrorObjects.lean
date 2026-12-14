import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiFiniteContinuousLayersKappaOne
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ErrorObjects (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators
open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

inductive ErrorSign
  | plus
  | minus
  deriving DecidableEq, Repr

namespace ErrorSign

def opposite : ErrorSign → ErrorSign
  | .plus => .minus
  | .minus => .plus

@[simp] theorem opposite_plus : opposite .plus = .minus := rfl
@[simp] theorem opposite_minus : opposite .minus = .plus := rfl

def ofDepth (N : ℕ) : ErrorSign := if Odd N then .plus else .minus

@[simp] theorem ofDepth_of_odd {N : ℕ} (hN : Odd N) : ofDepth N = .plus := by
  simp [ofDepth, hN]

@[simp] theorem ofDepth_of_even {N : ℕ} (hN : Even N) : ofDepth N = .minus := by
  have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr hN
  simp [ofDepth, hnodd]

def epsilon : ErrorSign → ℝ
  | .plus => 1
  | .minus => 0

theorem ofDepth_pred_eq_opposite {N : ℕ} (hN : 1 ≤ N) :
    ofDepth (N - 1) = (ofDepth N).opposite := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hPredOdd : Odd (N - 1) := by
      obtain ⟨k, hk⟩ := hEven
      have hkpos : 0 < k := by omega
      refine ⟨k - 1, ?_⟩
      omega
    simp [ofDepth_of_even hEven, ofDepth_of_odd hPredOdd, opposite]
  · have hPredEven : Even (N - 1) := by
      obtain ⟨k, hk⟩ := hOdd
      refine ⟨k, ?_⟩
      omega
    simp [ofDepth_of_odd hOdd, ofDepth_of_even hPredEven, opposite]

end ErrorSign

structure Section13HatLayers where
  betaHat : ℝ
  Tplus : ℝ → ℝ
  Tminus : ℝ → ℝ

def Section13HatLayers.T (H : Section13HatLayers) : ErrorSign → ℝ → ℝ
  | .plus => H.Tplus
  | .minus => H.Tminus

def Section13HatLayers.kappaHat (_H : Section13HatLayers) : ℝ := 1

noncomputable def errorEnvelope
    (H : Section13HatLayers) (N : ℕ) (D d s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ s *
    s ^ (H.kappaHat - 1 + 1) * H.T (ErrorSign.ofDepth N) s

noncomputable def qD
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ (s - 1) *
    (s - 1) ^ (H.kappaHat - 1 + 1) * H.T sign (s - 1) *
      (s / (s - 1)) ^ Δ

noncomputable def lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t *
    t ^ (H.kappaHat + 1) * H.T sign t

theorem errorEnvelope_odd {N : ℕ} (hN : Odd N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_odd hN,
    Section13HatLayers.T]

theorem errorEnvelope_even {N : ℕ} (hN : Even N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tminus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_even hN,
    Section13HatLayers.T]

theorem equation14_13_source_normalization
    (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N) (x d s : ℝ) :
    errorEnvelope H (N - 1) x d (s - 1) =
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) *
        (s - 1) *
          H.T (ErrorSign.ofDepth N).opposite (s - 1) := by
  unfold errorEnvelope Section13HatLayers.kappaHat
  rw [ErrorSign.ofDepth_pred_eq_opposite hN]
  norm_num [Real.rpow_one]

def Claim14_13PointwisePremise
    (H : Section13HatLayers) (N : ℕ) (D d Δ s x : ℝ) : Prop :=
  errorEnvelope H (N - 1) x d (s - 1) * (Real.log x) ^ (-Δ) ≤
    (Real.log D) ^ (-Δ) * qD H (ErrorSign.ofDepth N).opposite D d Δ s

theorem equation14_14
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    qD H sign D d Δ t * t =
      (1 + t ^ d / Real.log D) ^ (t - 1) *
        (t - 1) ^ (H.kappaHat + 1) * H.T sign (t - 1) *
          (t / (t - 1)) ^ (1 + Δ) := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hratio : 0 < t / (t - 1) := div_pos ht0 htm0
  rw [qD]
  rw [show H.kappaHat - 1 + 1 = H.kappaHat by ring]
  rw [Real.rpow_add htm0, Real.rpow_add hratio]
  rw [Real.rpow_one, Real.rpow_one]
  field_simp

theorem equation14_15
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    lambda H sign D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) =
      qD H sign D d Δ t * t := by
  rw [lambda]
  norm_num
  exact (equation14_14 H sign D d Δ t ht).symm

private lemma errorBase_pos {D d s : ℝ} (hD : 1 < D) (hs : 0 ≤ s) :
    0 < 1 + s ^ d / Real.log D :=
  (add_pos_of_pos_of_nonneg) zero_lt_one
    (div_nonneg (Real.rpow_nonneg hs _) (Real.log_pos hD).le)

theorem errorEnvelope_nonneg
    (H : Section13HatLayers) (N : ℕ) {D d s : ℝ}
    (hD : 1 < D) (hs : 0 ≤ s) (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    0 ≤ errorEnvelope H N D d s := by
  unfold errorEnvelope
  have hbase : 0 ≤ 1 + s ^ d / Real.log D := (errorBase_pos hD hs).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hs _)) hT

theorem lambda_nonneg
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hT : 0 ≤ H.T sign t) :
    0 ≤ lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 ≤ t + ε := add_nonneg ht hε
  have hbase : 0 ≤ 1 + (t + ε) ^ d / Real.log D := (errorBase_pos hD hte).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg ht _)) hT

theorem qD_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d Δ s : ℝ}
    (hD : 1 < D) (hs : 1 < s) (hT : 0 < H.T sign (s - 1)) :
    0 < qD H sign D d Δ s := by
  unfold qD
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsm0 : 0 < s - 1 := sub_pos.mpr hs
  have hbase : 0 < 1 + s ^ d / Real.log D := errorBase_pos hD hs0.le
  exact mul_pos
    (mul_pos
      (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hsm0 _)) hT)
    (Real.rpow_pos_of_pos (div_pos hs0 hsm0) _)

theorem lambda_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 < t) (hT : 0 < H.T sign t) :
    0 < lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 < t + ε := add_pos_of_pos_of_nonneg ht hε
  have hbase : 0 < 1 + (t + ε) ^ d / Real.log D := errorBase_pos hD hte.le
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos ht _)) hT

def Claim14_6_MonotoneLambdaPremise
    (H : Section13HatLayers) (D d σ : ℝ) : Prop :=
  ∀ sign ε, ε = 0 ∨ ε = 1 →
    AntitoneOn (lambda H sign D d ε) (Icc (H.betaHat + sign.epsilon) σ)

def Claim14_6_MonotoneQPremise
    (H : Section13HatLayers) (D d Δ σ : ℝ) : Prop :=
  ∀ sign : ErrorSign,
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t)
      (Ioc (H.betaHat + sign.epsilon) σ)

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
