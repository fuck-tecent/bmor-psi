import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropGrid

/-!
# Eventual Uniform Drop-Environment Proof

Proves `eventually_dropEnv`: for any `0 < η ≤ 1 / 1000`, `DropEnv X η` holds for all
sufficiently large `X`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section EventualDropEnv

private structure DropEnvCtx (X Z₀ : ℕ) (η : ℝ) : Prop where
  hX_10000 : 10000 ≤ X
  hη : 0 < η
  hη_small : η ≤ 1 / 1000
  hX_pos : (0 : ℝ) < (X : ℝ)
  hlogX_big : 1000000000000 / η ≤ Real.log (X : ℝ)
  hlogX_pos : 0 < Real.log (X : ℝ)
  hlog_inv : 1 / Real.log (X : ℝ) ≤ η / 1000000000000
  hgap_ge_Z : ∀ a : ℕ, DropCert.GAP ≤ a → Z₀ ≤ natPowX X a ∧ 10000 ≤ natPowX X a
  hpi_ge : ∀ n : ℕ, natPowX X DropCert.GAP ≤ n →
    (Nat.primeCounting n : ℝ) ≤ (1 + η / 8) * (n : ℝ) / Real.log (n : ℝ)
  hmono : ∀ a b : ℕ, a < b → b ≤ 2 * DropCert.C → natPowX X a < natPowX X b
  hS1 : ∀ y z : ℕ, Z₀ ≤ y → y ≤ z * z →
    siftSum oneWeight y 1 z ≤ (1 + η / 8) * (y : ℝ) / Real.log (y : ℝ)
  hS2 : ∀ y z : ℕ, Z₀ ≤ z → z * z < y → (y : ℝ) ≤ (z : ℝ) ^ (16 : ℕ) →
    siftSum oneWeight y 1 z ≤ (1 + η / 8) * omegaMax * (y : ℝ) / Real.log (z : ℝ)

private lemma dropEnv_prime_inv {X Z₀ : ℕ} {η : ℝ} (ctx : DropEnvCtx X Z₀ η)
    (a0 a1 : ℕ) (ha0 : DropCert.GAP ≤ a0) (hlt : a0 < a1) (ha1 : a1 ≤ DropCert.C) :
    ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), (1 : ℝ) / (p : ℝ) ≤
      (1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by have := ctx.hη; positivity
  have hX_10000 := ctx.hX_10000
  have hη := ctx.hη
  have hη_small := ctx.hη_small
  have hX_pos := ctx.hX_pos
  have hlogX_pos := ctx.hlogX_pos
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv := ctx.hlog_inv
  have hgap_ge_Z := ctx.hgap_ge_Z
  have hpi_ge := ctx.hpi_ge
  have hmono := ctx.hmono
  have hS1 := ctx.hS1
  have hS2 := ctx.hS2
  let A := natPowX X a0 + 1
  let B := natPowX X a1 + 1
  have hAB : A < B := Nat.add_lt_add_right (hmono a0 a1 hlt (by omega)) 1
  have hA10 : 10000 ≤ natPowX X a0 := (hgap_ge_Z a0 ha0).2
  have habel := sum_primeIco_inv_le (A := A) (B := B) (C_pi := 1 + δ) (by omega) hAB
    (by positivity) (fun n hn _ => hpi_ge n (le_trans (natPowX_mono (by omega) ha0) (by omega)))
  have hA_gt : (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ)) < (A : ℝ) := by
    dsimp [A]; push_cast; exact rpow_lt_natPowX_succ X a0
  have hB1_le : ((B - 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((a1 : ℝ) / (DropCert.C : ℝ)) := by
    have : B - 1 = natPowX X a1 := by omega
    rw [this]; exact natPowX_le_rpow X a1
  have ha0_pos : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast (by unfold DropCert.GAP at ha0; omega : 0 < a0)
  have ha1_pos : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast (by unfold DropCert.GAP at ha0; omega : 0 < a1)
  have hlogA_gt : ((a0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) < Real.log (A : ℝ) := by
    rw [← Real.log_rpow hX_pos]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hX_pos _) hA_gt
  have hlogB1_le : Real.log ((B - 1 : ℕ) : ℝ) ≤ ((a1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
    rw [← Real.log_rpow hX_pos]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < B - 1)) hB1_le
  have hlogA_pos : 0 < Real.log (A : ℝ) := lt_trans (by positivity) hlogA_gt
  have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlogA_pos (Real.log_le_log (by exact_mod_cast (by omega : 0 < A))
      (by exact_mod_cast (by omega : A ≤ B - 1)))
  have hloglog : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) ≤
      Real.log ((a1 : ℝ) / (a0 : ℝ)) := by
    have h1 : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) ≤
        Real.log (((a1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) :=
      Real.log_le_log hlogB1_pos hlogB1_le
    have h2 : Real.log (((a0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) ≤
        Real.log (Real.log (A : ℝ)) :=
      Real.log_le_log (by positivity) hlogA_gt.le
    have h3 : Real.log (((a1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) -
        Real.log (((a0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
        Real.log ((a1 : ℝ) / (a0 : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hC_pos.ne', hlogX_pos.ne', ha0_pos.ne']
    linarith
  have hlog_lb : (1 : ℝ) / (2 * (DropCert.C : ℝ)) ≤ Real.log ((a1 : ℝ) / (a0 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (a0 : ℝ) / (a1 : ℝ))
    rw [Real.log_div ha0_pos.ne' ha1_pos.ne'] at h1
    rw [Real.log_div ha1_pos.ne' ha0_pos.ne']
    have h2 : ((a1 : ℝ) - (a0 : ℝ)) / (a1 : ℝ) ≤ Real.log (a1 : ℝ) - Real.log (a0 : ℝ) := by
      have heq : 1 - (a0 : ℝ) / (a1 : ℝ) = ((a1 : ℝ) - (a0 : ℝ)) / (a1 : ℝ) := by
        field_simp [ha1_pos.ne']
      linarith
    have h3 : (1 : ℝ) / (DropCert.C : ℝ) ≤ ((a1 : ℝ) - (a0 : ℝ)) / (a1 : ℝ) := by
      rw [div_le_div_iff₀ hC_pos ha1_pos]
      have hd1 : (1 : ℝ) ≤ (a1 : ℝ) - (a0 : ℝ) := by
        have h1 : (1 : ℝ) + (a0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (by omega : 1 + a0 ≤ a1)
        linarith
      have ha1c : (a1 : ℝ) ≤ (DropCert.C : ℝ) := by exact_mod_cast ha1
      nlinarith only [hd1, ha1c, ha1_pos]
    have h4 : (1 : ℝ) / (2 * (DropCert.C : ℝ)) ≤ 1 / (DropCert.C : ℝ) :=
      one_div_le_one_div_of_le hC_pos (by linarith)
    linarith
  have h1_logB : 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ δ * Real.log ((a1 : ℝ) / (a0 : ℝ)) := by
    have hge : ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤
        Real.log ((B - 1 : ℕ) : ℝ) := by
      have h1 : ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤
          ((a0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast ha0 : (DropCert.GAP : ℝ) ≤ (a0 : ℝ)) hC_pos.le) hlogX_pos.le
      have h2 : Real.log (A : ℝ) ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < A))
          (by exact_mod_cast (by omega : A ≤ B - 1))
      linarith
    have hinv : 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤
        ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (1 / Real.log (X : ℝ)) := by
      have h1 := one_div_le_one_div_of_le (by unfold DropCert.GAP; positivity) hge
      have heq : 1 / (((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
          ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (1 / Real.log (X : ℝ)) := by
        unfold DropCert.GAP DropCert.C; field_simp [hlogX_pos.ne']
      linarith
    have hnum : ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (η / 1000000000000) ≤
        δ * (1 / (2 * (DropCert.C : ℝ))) := by
      dsimp [δ]; unfold DropCert.C DropCert.GAP; linarith
    have hm1 : ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (1 / Real.log (X : ℝ)) ≤
        ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (η / 1000000000000) :=
      mul_le_mul_of_nonneg_left hlog_inv (by unfold DropCert.GAP; positivity)
    have hm2 : δ * (1 / (2 * (DropCert.C : ℝ))) ≤ δ * Real.log ((a1 : ℝ) / (a0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_lb hδ.le
    linarith
  have hratA : Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) ≤ 1 + δ := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have h1 : Real.log ((A : ℝ) + 1) - Real.log (A : ℝ) ≤ 1 / (A : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((A : ℝ) + 1) / (A : ℝ))
      rw [Real.log_div (by positivity) hA_pos.ne'] at h
      have heq : ((A : ℝ) + 1) / (A : ℝ) - 1 = 1 / (A : ℝ) := by field_simp [hA_pos.ne']; ring
      linarith
    have h2 : (1 : ℝ) / (A : ℝ) ≤ 1 := by
      rw [div_le_one hA_pos]; exact_mod_cast (by omega : 1 ≤ A)
    have h3 : 1 / Real.log (A : ℝ) ≤ δ := by
      have hge : ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ Real.log (A : ℝ) := by
        have := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast ha0 : (DropCert.GAP : ℝ) ≤ (a0 : ℝ)) hC_pos.le) hlogX_pos.le
        linarith
      have hinv := one_div_le_one_div_of_le (by unfold DropCert.GAP; positivity) hge
      have heq : 1 / (((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
          ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (1 / Real.log (X : ℝ)) := by
        unfold DropCert.GAP DropCert.C; field_simp [hlogX_pos.ne']
      have hnum : ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (η / 1000000000000) ≤ δ := by
        dsimp [δ]; unfold DropCert.C DropCert.GAP; linarith
      have hm := mul_le_mul_of_nonneg_left hlog_inv (by positivity : (0 : ℝ) ≤ (DropCert.C : ℝ) / (DropCert.GAP : ℝ))
      linarith
    rw [div_le_iff₀ hlogA_pos]
    have h4 : (1 : ℝ) ≤ δ * Real.log (A : ℝ) := (div_le_iff₀ hlogA_pos).mp h3
    linarith
  have hlog_nn : 0 ≤ Real.log ((a1 : ℝ) / (a0 : ℝ)) :=
    Real.log_nonneg ((one_le_div ha0_pos).mpr (by exact_mod_cast hlt.le))
  have hlogA1_nn : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
    linarith)
  have hmid : (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
      (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) ≤
      (1 + δ) * Real.log ((a1 : ℝ) / (a0 : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left hloglog (by positivity))
      (mul_le_mul_of_nonneg_right hratA hlog_nn)
  have htot : (1 + δ) * (1 / Real.log ((B - 1 : ℕ) : ℝ) +
      (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
        (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)))) ≤
      (1 + η) * Real.log ((a1 : ℝ) / (a0 : ℝ)) := by
    have h1 : 1 / Real.log ((B - 1 : ℕ) : ℝ) +
        (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
          (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) ≤
        (1 + 2 * δ) * Real.log ((a1 : ℝ) / (a0 : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + δ)
    have h3 : (1 + δ) * (1 + 2 * δ) ≤ 1 + η := by
      dsimp [δ]; nlinarith only [hη, hη_small]
    have h4 := mul_le_mul_of_nonneg_right h3 hlog_nn
    linarith
  have hlu := logUbN_ge (by unfold DropCert.GAP at ha0; omega : 0 < a0) hlt
  exact le_trans habel (le_trans htot (mul_le_mul_of_nonneg_left hlu (by positivity)))

private lemma dropEnv_prime_invLog {X Z₀ : ℕ} {η : ℝ} (ctx : DropEnvCtx X Z₀ η)
    (a0 a1 : ℕ) (ha0 : DropCert.GAP ≤ a0) (hlt : a0 < a1) (ha1 : a1 ≤ DropCert.C) :
    ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
      (1 + η) * ((DropCert.invDiffN a0 a1 : ℝ) / (DropCert.V : ℝ)) / Real.log (X : ℝ) := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by have := ctx.hη; positivity
  have hX_10000 := ctx.hX_10000
  have hη := ctx.hη
  have hη_small := ctx.hη_small
  have hX_pos := ctx.hX_pos
  have hlogX_pos := ctx.hlogX_pos
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv := ctx.hlog_inv
  have hgap_ge_Z := ctx.hgap_ge_Z
  have hpi_ge := ctx.hpi_ge
  have hmono := ctx.hmono
  have hS1 := ctx.hS1
  have hS2 := ctx.hS2
  let A := natPowX X a0 + 1
  let B := natPowX X a1 + 1
  have hAB : A < B := Nat.add_lt_add_right (hmono a0 a1 hlt (by omega)) 1
  have hA10 : 10000 ≤ natPowX X a0 := (hgap_ge_Z a0 ha0).2
  have hB1_10 : 10000 ≤ natPowX X a1 := (hgap_ge_Z a1 (le_trans ha0 hlt.le)).2
  have habel := sum_primeIco_inv_mul_log_le (A := A) (B := B) (C_pi := 1 + δ) (by omega) hAB
    (by positivity) (fun n hn _ => hpi_ge n (le_trans (natPowX_mono (by omega) ha0) (by omega)))
  have ha0_pos : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast (by unfold DropCert.GAP at ha0; omega : 0 < a0)
  have ha1_pos : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast (by unfold DropCert.GAP at ha0; omega : 0 < a1)
  have hA_gt : (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ)) < (A : ℝ) := by
    dsimp [A]; push_cast; exact rpow_lt_natPowX_succ X a0
  have hlogA_gt : ((a0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) < Real.log (A : ℝ) := by
    rw [← Real.log_rpow hX_pos]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hX_pos _) hA_gt
  have hlogA_pos : 0 < Real.log (A : ℝ) := lt_trans (by positivity) hlogA_gt
  have hB1_eq : B - 1 = natPowX X a1 := by omega
  have hB1_gt : (X : ℝ) ^ ((a1 : ℝ) / (DropCert.C : ℝ)) / 2 ≤ ((B - 1 : ℕ) : ℝ) := by
    rw [hB1_eq]
    have h1 := rpow_lt_natPowX_succ X a1
    have h2 : (10000 : ℝ) ≤ (natPowX X a1 : ℝ) := by exact_mod_cast hB1_10
    linarith
  have hlogB1_ge : ((a1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) - 1 ≤
      Real.log ((B - 1 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hB1_gt
    rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num), Real.log_rpow hX_pos] at h1
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlogA_pos (Real.log_le_log (by exact_mod_cast (by omega : 0 < A))
      (by exact_mod_cast (by omega : A ≤ B - 1)))
  have hdiff_lb : (1 : ℝ) / (DropCert.C : ℝ) ≤
      (DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ) := by
    have heq : (DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ) =
        (DropCert.C : ℝ) * ((a1 : ℝ) - (a0 : ℝ)) / ((a0 : ℝ) * (a1 : ℝ)) := by
      field_simp [ha0_pos.ne', ha1_pos.ne']
    rw [heq, div_le_div_iff₀ hC_pos (mul_pos ha0_pos ha1_pos)]
    have hd1 : (1 : ℝ) ≤ (a1 : ℝ) - (a0 : ℝ) := by
      have h1 : (1 : ℝ) + (a0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (by omega : 1 + a0 ≤ a1)
      linarith
    have ha0c : (a0 : ℝ) ≤ (DropCert.C : ℝ) := by exact_mod_cast (le_trans hlt.le ha1)
    have ha1c : (a1 : ℝ) ≤ (DropCert.C : ℝ) := by exact_mod_cast ha1
    have hmul : (a0 : ℝ) * (a1 : ℝ) ≤ (DropCert.C : ℝ) * (DropCert.C : ℝ) :=
      mul_le_mul ha0c ha1c ha1_pos.le hC_pos.le
    nlinarith only [hd1, hmul, hC_pos]
  have hdiff_nn : 0 ≤ (DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ) :=
    le_trans (by positivity) hdiff_lb
  have hinvA : 1 / Real.log (A : ℝ) ≤ ((DropCert.C : ℝ) / (a0 : ℝ)) / Real.log (X : ℝ) := by
    have h1 := one_div_le_one_div_of_le (by positivity) hlogA_gt.le
    have heq : 1 / (((a0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
        ((DropCert.C : ℝ) / (a0 : ℝ)) / Real.log (X : ℝ) := by
      field_simp [ha0_pos.ne', hC_pos.ne', hlogX_pos.ne']
    linarith
  have hinvB1 : ((DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) -
      (δ / 4) * ((1 : ℝ) / (DropCert.C : ℝ)) / Real.log (X : ℝ) ≤
      1 / Real.log ((B - 1 : ℕ) : ℝ) := by
    have hB1_le : Real.log ((B - 1 : ℕ) : ℝ) ≤ ((a1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
      rw [hB1_eq, ← Real.log_rpow hX_pos]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < natPowX X a1)) (natPowX_le_rpow X a1)
    have hinv := one_div_le_one_div_of_le hlogB1_pos hB1_le
    have heq : 1 / (((a1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
        ((DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) := by
      field_simp [ha1_pos.ne', hC_pos.ne', hlogX_pos.ne']
    have hnn : 0 ≤ (δ / 4) * ((1 : ℝ) / (DropCert.C : ℝ)) / Real.log (X : ℝ) := by positivity
    linarith
  have hinvB1_sq : 1 / (Real.log ((B - 1 : ℕ) : ℝ)) ^ 2 ≤
      δ * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) := by
    have hge : ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤
        Real.log ((B - 1 : ℕ) : ℝ) := by
      have h1 : ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤
          ((a0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast ha0 : (DropCert.GAP : ℝ) ≤ (a0 : ℝ)) hC_pos.le) hlogX_pos.le
      have h2 : Real.log (A : ℝ) ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < A))
          (by exact_mod_cast (by omega : A ≤ B - 1))
      linarith
    have hsq := pow_le_pow_left₀ (by unfold DropCert.GAP; positivity) hge 2
    have hinv := one_div_le_one_div_of_le (by unfold DropCert.GAP; positivity) hsq
    have heq : 1 / (((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) ^ 2 =
        ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) ^ 2 * (1 / Real.log (X : ℝ)) / Real.log (X : ℝ) := by
      unfold DropCert.GAP DropCert.C; field_simp [hlogX_pos.ne']
    have hnum : ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) ^ 2 * (η / 1000000000000) ≤
        δ * (1 / (DropCert.C : ℝ)) := by
      dsimp [δ]; unfold DropCert.C DropCert.GAP; linarith
    have hm1 : ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) ^ 2 * (1 / Real.log (X : ℝ)) ≤
        δ * (1 / (DropCert.C : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hlog_inv (by positivity)) hnum
    have hm2 : δ * (1 / (DropCert.C : ℝ)) ≤
        δ * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiff_lb hδ.le
    have hm3 := div_le_div_of_nonneg_right (le_trans hm1 hm2) hlogX_pos.le
    linarith
  have hfacA : (1 + 1 / Real.log (A : ℝ)) * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2 ≤
      1 + δ := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have h1 : Real.log ((A : ℝ) + 1) - Real.log (A : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((A : ℝ) + 1) / (A : ℝ))
      rw [Real.log_div (by positivity) hA_pos.ne'] at h
      have heq : ((A : ℝ) + 1) / (A : ℝ) - 1 = 1 / (A : ℝ) := by field_simp [hA_pos.ne']; ring
      have hle : (1 : ℝ) / (A : ℝ) ≤ 1 := by rw [div_le_one hA_pos]; exact_mod_cast (by omega : 1 ≤ A)
      linarith
    have hinvA' : 1 / Real.log (A : ℝ) ≤ δ / 4 := by
      have hge : ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ Real.log (A : ℝ) := by
        have := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast ha0 : (DropCert.GAP : ℝ) ≤ (a0 : ℝ)) hC_pos.le) hlogX_pos.le
        linarith
      have hinv := one_div_le_one_div_of_le (by unfold DropCert.GAP; positivity) hge
      have heq : 1 / (((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
          ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (1 / Real.log (X : ℝ)) := by
        unfold DropCert.GAP DropCert.C; field_simp [hlogX_pos.ne']
      have hnum : ((DropCert.C : ℝ) / (DropCert.GAP : ℝ)) * (η / 1000000000000) ≤ δ / 4 := by
        dsimp [δ]; unfold DropCert.C DropCert.GAP; linarith
      exact le_trans hinv (by rw [heq]; exact le_trans (mul_le_mul_of_nonneg_left hlog_inv (by unfold DropCert.GAP; positivity)) hnum)
    have hrat : Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) ≤ 1 + δ / 4 := by
      rw [div_le_iff₀ hlogA_pos]
      have h4 : (1 : ℝ) ≤ (δ / 4) * Real.log (A : ℝ) := (div_le_iff₀ hlogA_pos).mp hinvA'
      linarith
    have hlogA1_nn : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
      linarith)
    have hsq : (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2 ≤ (1 + δ / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrat 2
    have hm := mul_le_mul (by linarith : 1 + 1 / Real.log (A : ℝ) ≤ 1 + δ / 4) hsq
      (sq_nonneg _) (by positivity)
    have hcub : (1 + δ / 4) * (1 + δ / 4) ^ 2 ≤ 1 + δ := by
      have h2 : (1 + δ / 4) ^ 2 ≤ 1 + 3 * δ / 5 := by dsimp [δ]; nlinarith only [hη, hη_small]
      have h3 : (1 + δ / 4) * (1 + δ / 4) ^ 2 ≤ (1 + δ / 4) * (1 + 3 * δ / 5) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      dsimp [δ] at h3 ⊢; nlinarith only [h3, hη, hη_small]
    linarith
  have hdiff_ab_nn : 0 ≤ 1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ) := by
    have h1 : Real.log (A : ℝ) ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < A))
        (by exact_mod_cast (by omega : A ≤ B - 1))
    have := one_div_le_one_div_of_le hlogA_pos h1; linarith
  have hdiff_le : 1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤
      (1 + δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) := by
    have h1 : (δ / 4) * ((1 : ℝ) / (DropCert.C : ℝ)) / Real.log (X : ℝ) ≤
        (δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_lb (by positivity)) hlogX_pos.le
    have heq : ((DropCert.C : ℝ) / (a0 : ℝ)) / Real.log (X : ℝ) -
        ((DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) +
        (δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) =
        (1 + δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) := by
      ring
    linarith
  have hmid : (1 + 1 / Real.log (A : ℝ)) * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2 *
      (1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ)) ≤
      (1 + δ) * (1 + δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) /
        Real.log (X : ℝ) := by
    have hm := mul_le_mul hfacA hdiff_le hdiff_ab_nn (by positivity)
    have heq : (1 + δ) * ((1 + δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) /
          Real.log (X : ℝ)) =
        (1 + δ) * (1 + δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) /
          Real.log (X : ℝ) := by ring
    linarith
  have htot : (1 + δ) * (1 / (Real.log ((B - 1 : ℕ) : ℝ)) ^ 2 +
      (1 + 1 / Real.log (A : ℝ)) * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2 *
        (1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ))) ≤
      (1 + η) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) := by
    have hc : (1 + δ) * (δ + (1 + δ) * (1 + δ / 4)) ≤ 1 + η := by
      have h1 : (1 + δ) * (1 + δ / 4) ≤ 1 + 2 * δ := by dsimp [δ]; nlinarith only [hη, hη_small]
      dsimp [δ] at h1 ⊢; nlinarith only [h1, hη, hη_small]
    have hsum : 1 / (Real.log ((B - 1 : ℕ) : ℝ)) ^ 2 +
        (1 + 1 / Real.log (A : ℝ)) * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2 *
          (1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ)) ≤
        (δ + (1 + δ) * (1 + δ / 4)) *
          ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) := by
      have heq : (δ + (1 + δ) * (1 + δ / 4)) *
            ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) =
          δ * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) +
          (1 + δ) * (1 + δ / 4) * ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) /
            Real.log (X : ℝ) := by ring
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 + δ)
    have hm2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hdiff_nn) hlogX_pos.le
    have heq : (1 + δ) * ((δ + (1 + δ) * (1 + δ / 4)) *
          ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ)) =
        (1 + δ) * (δ + (1 + δ) * (1 + δ / 4)) *
          ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) / Real.log (X : ℝ) := by ring
    linarith
  have hid := invDiffN_ge (by unfold DropCert.GAP at ha0; omega : 0 < a0) hlt
  exact le_trans habel (le_trans htot
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hid (by positivity)) hlogX_pos.le))

private lemma dropEnv_sift_base {X Z₀ : ℕ} {η : ℝ} (ctx : DropEnvCtx X Z₀ η)
    (d d1 b0 b1 p : ℕ) (hd_pos_nat : 0 < d) (hb0 : DropCert.GAP ≤ b0) (hblt : b0 < b1) (hb1 : b1 ≤ DropCert.C)
    (hd1 : (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ)))
    (hp : p ∈ primeIoc (natPowX X b0) (natPowX X b1)) (hdp2 : d * p * p < X) :
    let y := X / (d * p) + 1
    let remLo := max b0 (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0)
    Z₀ ≤ p ∧ Z₀ ≤ y ∧ 1 < y ∧ (y : ℝ) ≤ (p : ℝ) ^ (16 : ℕ) ∧
    ((y : ℝ) ≤ (1 + η / 8) * ((X : ℝ) / ((d : ℝ) * (p : ℝ)))) ∧
    ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ (1 + η / 8) * Real.log (y : ℝ) := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by have := ctx.hη; positivity
  have hX_10000 := ctx.hX_10000
  have hη := ctx.hη
  have hη_small := ctx.hη_small
  have hX_pos := ctx.hX_pos
  have hlogX_pos := ctx.hlogX_pos
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv := ctx.hlog_inv
  have hgap_ge_Z := ctx.hgap_ge_Z
  have hpi_ge := ctx.hpi_ge
  have hmono := ctx.hmono
  have hS1 := ctx.hS1
  have hS2 := ctx.hS2
  rcases mem_primeIoc.mp hp with ⟨hp_lo, hp_hi, hp_pr⟩
  have hpZ : Z₀ ≤ p := le_trans (hgap_ge_Z b0 hb0).1 hp_lo.le
  have hp10 : 10000 ≤ p := le_trans (hgap_ge_Z b0 hb0).2 hp_lo.le
  have hdp_pos : 0 < d * p := by
    exact Nat.mul_pos hd_pos_nat hp_pr.pos
  have hy_ge_p : p < X / (d * p) + 1 := by
    have : p ≤ X / (d * p) := (Nat.le_div_iff_mul_le hdp_pos).mpr (by
      have : p * (d * p) = d * p * p := by ring
      omega)
    omega
  have hyZ : Z₀ ≤ X / (d * p) + 1 := le_trans hpZ hy_ge_p.le
  have hy16 : ((X / (d * p) + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (16 : ℕ) := by
    have h1 : ((X / (d * p) + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
      have : X / (d * p) ≤ X := Nat.div_le_self X (d * p)
      have : X / (d * p) < X := by
        have : 2 ≤ d * p := by
          have hd1' : 1 ≤ d := hd_pos_nat
          have := hp_pr.two_le; nlinarith only [hd1', this]
        exact Nat.div_lt_self (by omega) this
      exact_mod_cast (by omega : X / (d * p) + 1 ≤ X)
    have h2 : (X : ℝ) ≤ ((X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ))) ^ (16 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      conv_lhs => rw [← Real.rpow_one (X : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) ?_
      unfold DropCert.GAP DropCert.C; norm_num
    have h3 : (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) ≤ (p : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
        (div_le_div_of_nonneg_right (by exact_mod_cast hb0) hC_pos.le))
        (rpow_lt_of_natPowX_lt hp_lo).le
    exact le_trans h1 (le_trans h2 (pow_le_pow_left₀ (by positivity) h3 16))
  have hy_num : ((X / (d * p) + 1 : ℕ) : ℝ) ≤ (1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ))) := by
    have hdiv : ((X / (d * p) : ℕ) : ℝ) ≤ (X : ℝ) / ((d : ℝ) * (p : ℝ)) := by
      rw [le_div_iff₀ (by exact_mod_cast hdp_pos)]
      exact_mod_cast Nat.div_mul_le_self X (d * p)
    have hge_p : (p : ℝ) ≤ (X : ℝ) / ((d : ℝ) * (p : ℝ)) := by
      rw [le_div_iff₀ (by exact_mod_cast hdp_pos)]
      have : p * (d * p) = d * p * p := by ring
      exact_mod_cast (by omega : p * (d * p) ≤ X)
    have h1_le : (1 : ℝ) ≤ δ * (p : ℝ) := by
      have h1 : (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) < (p : ℝ) :=
        lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
          (div_le_div_of_nonneg_right (by exact_mod_cast hb0) hC_pos.le))
          (rpow_lt_of_natPowX_lt hp_lo)
      have h2 : (1 / δ : ℝ) ≤ (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) := by
        have hlog : Real.log (1 / δ) ≤ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
          have h1' : Real.log (1 / δ) ≤ 1 / δ := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
          have h2' : 1 / δ ≤ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
            have hinv' : (1000000000000 : ℝ) / η ≤ Real.log (X : ℝ) := ctx.hlogX_big
            dsimp [δ]; unfold DropCert.GAP DropCert.C
            have : 8 / η ≤ (64800 / 1000000) * (1000000000000 / η) := by
              rw [show (8 : ℝ) / η = 8 * η⁻¹ by ring,
                  show (1000000000000 : ℝ) / η = 1000000000000 * η⁻¹ by ring]
              have h1'' : (0 : ℝ) < η⁻¹ := by positivity
              nlinarith only [h1'']
            have hdiv : 1 / (η / 8) = 8 / η := by ring
            rw [hdiv]
            nlinarith only [hinv', this]
          linarith
        rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _), Real.log_rpow hX_pos]
        exact hlog
      have h3 : 1 / δ ≤ (p : ℝ) := le_trans h2 h1.le
      have h4 : (1 : ℝ) ≤ (p : ℝ) * δ := (div_le_iff₀ hδ).mp h3
      linarith
    push_cast; nlinarith only [hdiv, hge_p, h1_le, hδ]
  have hrem_log : (((max b0 (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0) : ℕ) : ℝ) /
      (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ (1 + δ) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ) := by
    have hy_gt_rpow : (X : ℝ) ^ (((max b0 (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0) : ℕ) : ℝ) /
        (DropCert.C : ℝ)) ≤ ((X / (d * p) + 1 : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ ((b0 : ℝ) / (DropCert.C : ℝ)) ≤ ((X / (d * p) + 1 : ℕ) : ℝ) :=
        le_trans (rpow_lt_of_natPowX_lt hp_lo).le (by exact_mod_cast hy_ge_p.le)
      have h2 : (X : ℝ) ^ (((if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0 : ℕ) : ℝ) /
          (DropCert.C : ℝ)) ≤ ((X / (d * p) + 1 : ℕ) : ℝ) := by
        split_ifs with hlt
        · have hdp_le : (d : ℝ) * (p : ℝ) ≤ (X : ℝ) ^ (((d1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
            have hp_le := le_rpow_of_le_natPowX hp_hi
            have hmul := mul_le_mul hd1 hp_le (by positivity) (by positivity)
            rw [← Real.rpow_add hX_pos] at hmul
            have heq : (d1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) =
                ((d1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
            rwa [heq] at hmul
          have hdiv_ge : (X : ℝ) ^ (((DropCert.C - d1 - b1 : ℕ) : ℝ) / (DropCert.C : ℝ)) ≤
              (X : ℝ) / ((d : ℝ) * (p : ℝ)) := by
            rw [le_div_iff₀ (by exact_mod_cast hdp_pos)]
            have hm := mul_le_mul_of_nonneg_left hdp_le (by positivity :
              0 ≤ (X : ℝ) ^ (((DropCert.C - d1 - b1 : ℕ) : ℝ) / (DropCert.C : ℝ)))
            rw [← Real.rpow_add hX_pos] at hm
            have hsum : ((DropCert.C - d1 - b1 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                ((d1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ) = 1 := by
              have hsub : ((DropCert.C - d1 - b1 : ℕ) : ℝ) = (DropCert.C : ℝ) - (d1 : ℝ) - (b1 : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
              rw [hsub]; push_cast; field_simp [hC_pos.ne']; ring
            rw [hsum, Real.rpow_one] at hm; exact hm
          have hfl_ge : (X : ℝ) / ((d : ℝ) * (p : ℝ)) < ((X / (d * p) + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ (by exact_mod_cast hdp_pos)]
            have : X < (X / (d * p) + 1) * (d * p) := by
              have := Nat.div_add_mod X (d * p)
              have := Nat.mod_lt X hdp_pos
              nlinarith
            exact_mod_cast this
          linarith
        · simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
          exact_mod_cast (by omega : 1 ≤ X / (d * p) + 1)
      by_cases hmx : b0 ≤ (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0)
      · rw [Nat.max_eq_right hmx]; exact h2
      · rw [Nat.max_eq_left (by omega)]; exact h1
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hy_gt_rpow
    rw [Real.log_rpow hX_pos] at hlog
    have hnn : 0 ≤ Real.log ((X / (d * p) + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X / (d * p) + 1))
    nlinarith only [hlog, hnn, hδ]
  have hy_gt1 : 1 < X / (d * p) + 1 := by have := hp_pr.two_le; omega
  exact ⟨hpZ, hyZ, hy_gt1, hy16, hy_num, hrem_log⟩

private lemma dropEnv_lastFac {X Z₀ : ℕ} {η : ℝ} (ctx : DropEnvCtx X Z₀ η)
    (d d0 d1 b0 b1 : ℕ) (hb0 : DropCert.GAP ≤ b0) (hblt : b0 < b1) (hb1 : b1 ≤ DropCert.C)
    (hd0 : (X : ℝ) ^ ((d0 : ℝ) / (DropCert.C : ℝ)) < (d : ℝ))
    (hd1 : (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ))) :
    ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) p ≤
      (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        ((DropCert.lastFacN b0 b1 (d0 + b0) (d1 + b1) : ℝ) / (DropCert.V : ℝ)) := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by have := ctx.hη; positivity
  have hX_10000 := ctx.hX_10000
  have hη := ctx.hη
  have hη_small := ctx.hη_small
  have hX_pos := ctx.hX_pos
  have hlogX_pos := ctx.hlogX_pos
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv := ctx.hlog_inv
  have hgap_ge_Z := ctx.hgap_ge_Z
  have hpi_ge := ctx.hpi_ge
  have hmono := ctx.hmono
  have hS1 := ctx.hS1
  have hS2 := ctx.hS2
  have hprime_inv := dropEnv_prime_inv ctx
  have hprime_invLog := dropEnv_prime_invLog ctx
  have hsift_base := dropEnv_sift_base ctx
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (Real.rpow_pos_of_pos hX_pos _) hd0
  let remLo := max b0 (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0)
  let remHi := if d0 + b0 < DropCert.C then DropCert.C - d0 - b0 else 0
  have hremLo_pos : 0 < remLo := lt_of_lt_of_le (by unfold DropCert.GAP at hb0; omega : 0 < b0) (le_max_left _ _)
  have hremLo_r : (0 : ℝ) < (remLo : ℝ) := by exact_mod_cast hremLo_pos
  unfold DropCert.lastFacN
  simp only [hblt, ↓reduceIte]
  have hsub1 : DropCert.C - (d1 + b1) = DropCert.C - d1 - b1 := by omega
  have hsub2 : DropCert.C - (d0 + b0) = DropCert.C - d0 - b0 := by omega
  simp only [hsub1, hsub2]
  change ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
      siftSum oneWeight X (d * p) p ≤
    (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
      (((if remHi ≤ 2 * b0 then DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C) remLo
         else if 2 * b1 ≤ remLo then DropCert.cdiv (DropCert.invDiffN b0 b1 * DropCert.WMAX) DropCert.C
         else DropCert.cdiv (DropCert.invDiffN b0 b1 * max (DropCert.cdiv (b1 * DropCert.C) remLo) DropCert.WMAX) DropCert.C : ℕ) : ℝ) /
        (DropCert.V : ℝ))
  split_ifs with hbr1 hbr2
  · -- Branch 1: remHi <= 2 * b0, so y <= p * p
    have hterm : ∀ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) p ≤
          (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
            ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hdp2⟩
      have hd_pos_nat : 0 < d := by exact_mod_cast hd_pos
      rcases hsift_base d d1 b0 b1 p hd_pos_nat hb0 hblt hb1 hd1 hp_ioc hdp2 with
        ⟨hpZ, hyZ, hy_gt1, _, hy_num, hrem_log⟩
      change ((X / (d * p) + 1 : ℕ) : ℝ) ≤ (1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ))) at hy_num
      change ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ (1 + δ) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ) at hrem_log
      have hp_pr := (mem_primeIoc.mp hp_ioc).2.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hdp_pos : 0 < d * p := Nat.mul_pos hd_pos_nat hp_pr.pos
      have hy_le_p2 : X / (d * p) + 1 ≤ p * p := by
        have hlt_p2 : (X : ℝ) / ((d : ℝ) * (p : ℝ)) < (p : ℝ) * (p : ℝ) := by
          have hdp_gt : (X : ℝ) ^ (((d0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (d : ℝ) * (p : ℝ) := by
            have hp_gt := (mem_primeIoc_natPowX_bounds hp_ioc).1
            have hm := mul_lt_mul'' hd0 hp_gt (by positivity) (by positivity)
            rw [← Real.rpow_add hX_pos] at hm
            have heq : (d0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) =
                ((d0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
            rwa [heq] at hm
          have hp2_gt : (X : ℝ) ^ (((2 * b0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (p : ℝ) * (p : ℝ) := by
            have hp_gt := (mem_primeIoc_natPowX_bounds hp_ioc).1
            have hm := mul_lt_mul'' hp_gt hp_gt (by positivity) (by positivity)
            rw [← Real.rpow_add hX_pos] at hm
            have heq : (b0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) =
                ((2 * b0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
            rwa [heq] at hm
          rw [div_lt_iff₀ (by positivity)]
          have hmul := mul_lt_mul'' hp2_gt hdp_gt (by positivity) (by positivity)
          rw [← Real.rpow_add hX_pos] at hmul
          have hge1 : (1 : ℝ) ≤ ((2 * b0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
              ((d0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by
            have hC_le : DropCert.C ≤ 2 * b0 + (d0 + b0) := by
              dsimp [remHi] at hbr1; split_ifs at hbr1 <;> omega
            rw [← add_div, one_le_div hC_pos]
            have hC_r : (DropCert.C : ℝ) ≤ ((2 * b0 + (d0 + b0) : ℕ) : ℝ) := by exact_mod_cast hC_le
            push_cast at hC_r ⊢; linarith
          have hX_le := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ)) hge1
          rw [Real.rpow_one] at hX_le
          linarith
        have hdiv_lt : ((X / (d * p) : ℕ) : ℝ) < (p : ℝ) * (p : ℝ) := by
          have h1 : ((X / (d * p) : ℕ) : ℝ) ≤ (X : ℝ) / ((d : ℝ) * (p : ℝ)) := by
            rw [le_div_iff₀ (by exact_mod_cast hdp_pos)]
            exact_mod_cast Nat.div_mul_le_self X (d * p)
          linarith
        have hnat : X / (d * p) < p * p := by exact_mod_cast hdiv_lt
        omega
      have h1 := le_trans (siftSum_oneWeight_mul_le (y := X) (p := d * p) (z := p) hdp_pos)
        (hS1 (X / (d * p) + 1) p hyZ hy_le_p2)
      have hlogy_pos : 0 < Real.log ((X / (d * p) + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X / (d * p) + 1))
      have hinv_logy : 1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) ≤
          (1 + δ) * ((DropCert.C : ℝ) / (remLo : ℝ)) / Real.log (X : ℝ) := by
        have h2 : ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) / (1 + δ) ≤
            Real.log ((X / (d * p) + 1 : ℕ) : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
        have h3 := one_div_le_one_div_of_le (by positivity) h2
        have heq : 1 / (((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) / (1 + δ)) =
            (1 + δ) * ((DropCert.C : ℝ) / (remLo : ℝ)) / Real.log (X : ℝ) := by
          field_simp [hremLo_r.ne', hC_pos.ne', hlogX_pos.ne']
        linarith
      have hc3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ 1 + η := by
        have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by dsimp [δ]; nlinarith only [hη, hη_small]
        have h3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ (1 + 3 * δ) * (1 + δ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        dsimp [δ] at h3 ⊢; nlinarith only [h3, hη, hη_small]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hy_num (by positivity : (0 : ℝ) ≤ 1 + δ))
        hinv_logy (by positivity) (by positivity)
      have heq1 : (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) =
          (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) * (1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ)) := by ring
      have heq2 : (1 + δ) * ((1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ)))) *
            ((1 + δ) * ((DropCert.C : ℝ) / (remLo : ℝ)) / Real.log (X : ℝ)) =
          ((1 + δ) * (1 + δ) * (1 + δ)) *
            (((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
              ((1 : ℝ) / (p : ℝ))) := by
        field_simp [hd_pos.ne', hp_pos.ne', hlogX_pos.ne', hremLo_r.ne']
      have hm2 := mul_le_mul_of_nonneg_right hc3 (by positivity :
        0 ≤ ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
          ((1 : ℝ) / (p : ℝ)))
      have heq3 : (1 + η) * (((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
            ((DropCert.C : ℝ) / (remLo : ℝ)) * ((1 : ℝ) / (p : ℝ))) =
          (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
            ((1 : ℝ) / (p : ℝ)) := by ring
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsub : ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
          (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ primeIoc (natPowX X b0) (natPowX X b1), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by positivity)
    have hp_inv := hprime_inv b0 b1 hb0 hblt hb1
    have hcdiv := cdiv_ge_div (a := DropCert.logUbN b0 b1 * DropCert.C) (b := remLo) hremLo_pos
    have hm1 := mul_le_mul_of_nonneg_left (le_trans hsub hp_inv)
      (by positivity : 0 ≤ (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)))
    have hm2 : ((DropCert.C : ℝ) / (remLo : ℝ)) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) ≤
        (DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C) remLo : ℝ) / (DropCert.V : ℝ) := by
      have h1 : ((DropCert.C : ℝ) / (remLo : ℝ)) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) =
          (((DropCert.logUbN b0 b1 * DropCert.C : ℕ) : ℝ) / (remLo : ℝ)) / (DropCert.V : ℝ) := by
        push_cast; field_simp [hremLo_r.ne', hV_pos.ne']
      rw [h1]; exact div_le_div_of_nonneg_right hcdiv hV_pos.le
    have hm3 := mul_le_mul_of_nonneg_left hm2
      (by positivity : 0 ≤ (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))))
    have heq : (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
          ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) =
        (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
          (((DropCert.C : ℝ) / (remLo : ℝ)) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) := by ring
    linarith
  · -- Branch 2: 2 * b1 <= remLo, bound by omegaMax = WMAX / C
    have hterm : ∀ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) p ≤
          (1 + η) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hdp2⟩
      have hd_pos_nat : 0 < d := by exact_mod_cast hd_pos
      rcases hsift_base d d1 b0 b1 p hd_pos_nat hb0 hblt hb1 hd1 hp_ioc hdp2 with
        ⟨hpZ, hyZ, hy_gt1, hy16, hy_num, hrem_log⟩
      change ((X / (d * p) + 1 : ℕ) : ℝ) ≤ (1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ))) at hy_num
      change ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ (1 + δ) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ) at hrem_log
      have hp_pr := (mem_primeIoc.mp hp_ioc).2.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hdp_pos : 0 < d * p := Nat.mul_pos hd_pos_nat hp_pr.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast hp_pr.one_lt)
      have hom_eq : omegaMax = (DropCert.WMAX : ℝ) / (DropCert.C : ℝ) := by
        unfold omegaMax DropCert.WMAX DropCert.C; norm_num
      have hsift_le : siftSum oneWeight (X / (d * p) + 1) 1 p ≤
          (1 + δ) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) *
            ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by
        by_cases hsq : X / (d * p) + 1 ≤ p * p
        · have h1 := hS1 (X / (d * p) + 1) p hyZ hsq
          have hlogy_pos : 0 < Real.log ((X / (d * p) + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < X / (d * p) + 1))
          have hlogp_le : Real.log (p : ℝ) ≤ ((b1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
            rw [← Real.log_rpow hX_pos]
            exact Real.log_le_log hp_pos (mem_primeIoc_natPowX_bounds hp_ioc).2
          have h2p_le : 2 * Real.log (p : ℝ) ≤ (1 + δ) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ) := by
            have h2b : (2 * (b1 : ℝ)) / (DropCert.C : ℝ) ≤ (remLo : ℝ) / (DropCert.C : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hbr2) hC_pos.le
            have hm := mul_le_mul_of_nonneg_right h2b hlogX_pos.le
            have heq : (2 * (b1 : ℝ)) / (DropCert.C : ℝ) * Real.log (X : ℝ) =
                2 * (((b1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) := by ring
            linarith
          have hinv : 1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) ≤
              ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) / Real.log (p : ℝ) := by
            rw [div_le_div_iff₀ hlogy_pos hlogp_pos]
            have hw : (1 + δ) / 2 ≤ (DropCert.WMAX : ℝ) / (DropCert.C : ℝ) := by
              dsimp [δ]; unfold DropCert.WMAX DropCert.C; linarith
            nlinarith only [h2p_le, hw, hlogy_pos]
          have hm := mul_le_mul_of_nonneg_left hinv
            (by positivity : 0 ≤ (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ))
          have heq1 : (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) * (1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ)) =
              (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) := by ring
          have heq2 : (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) * (((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) / Real.log (p : ℝ)) =
              (1 + δ) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by ring
          linarith
        · rw [← hom_eq]
          exact hS2 (X / (d * p) + 1) p hpZ (by omega) hy16
      have h1 := le_trans (siftSum_oneWeight_mul_le (y := X) (p := d * p) (z := p) hdp_pos) hsift_le
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy_num (by unfold DropCert.WMAX; positivity :
          0 ≤ (1 + δ) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)))) hlogp_pos.le
      have hc2 : (1 + δ) * (1 + δ) ≤ 1 + η := by dsimp [δ]; nlinarith only [hη, hη_small]
      have heq : (1 + δ) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) *
            ((1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ)))) / Real.log (p : ℝ) =
          ((1 + δ) * (1 + δ)) * (((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))) := by
        field_simp [hd_pos.ne', hp_pos.ne', hlogp_pos.ne']
      have hm2 := mul_le_mul_of_nonneg_right hc2 (by unfold DropCert.WMAX; positivity :
        0 ≤ ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
          ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))))
      have heq2 : (1 + η) * (((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))) =
          (1 + η) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by ring
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsub : ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
          (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ primeIoc (natPowX X b0) (natPowX X b1), (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeIoc.mp hp).2.2.pos
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
          exact_mod_cast (mem_primeIoc.mp hp).2.2.one_le)
        positivity)
    have hp_il := hprime_invLog b0 b1 hb0 hblt hb1
    have hcdiv := cdiv_ge_div (a := DropCert.invDiffN b0 b1 * DropCert.WMAX) (b := DropCert.C)
      (by unfold DropCert.C; omega)
    have hm1 := mul_le_mul_of_nonneg_left (le_trans hsub hp_il)
      (by unfold DropCert.WMAX; positivity :
        0 ≤ (1 + η) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)))
    have hm2 : ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ)) ≤
        (DropCert.cdiv (DropCert.invDiffN b0 b1 * DropCert.WMAX) DropCert.C : ℝ) / (DropCert.V : ℝ) := by
      have h1 : ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ)) =
          (((DropCert.invDiffN b0 b1 * DropCert.WMAX : ℕ) : ℝ) / (DropCert.C : ℝ)) / (DropCert.V : ℝ) := by
        push_cast; field_simp [hC_pos.ne', hV_pos.ne']
      rw [h1]; exact div_le_div_of_nonneg_right hcdiv hV_pos.le
    have hm3 := mul_le_mul_of_nonneg_left hm2
      (by positivity : 0 ≤ (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))))
    have heq : (1 + η) * ((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
          ((1 + η) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ)) / Real.log (X : ℝ)) =
        (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
          (((DropCert.WMAX : ℝ) / (DropCert.C : ℝ)) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ))) := by
      field_simp [hd_pos.ne', hlogX_pos.ne', hC_pos.ne', hV_pos.ne']
    linarith
  · -- Branch 3: general max(cdiv(b1*C, remLo), WMAX) / C
    let om := max (DropCert.cdiv (b1 * DropCert.C) remLo) DropCert.WMAX
    have hterm : ∀ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) p ≤
          (1 + η) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hdp2⟩
      have hd_pos_nat : 0 < d := by exact_mod_cast hd_pos
      rcases hsift_base d d1 b0 b1 p hd_pos_nat hb0 hblt hb1 hd1 hp_ioc hdp2 with
        ⟨hpZ, hyZ, hy_gt1, hy16, hy_num, hrem_log⟩
      change ((X / (d * p) + 1 : ℕ) : ℝ) ≤ (1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ))) at hy_num
      change ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ (1 + δ) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ) at hrem_log
      have hp_pr := (mem_primeIoc.mp hp_ioc).2.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hdp_pos : 0 < d * p := Nat.mul_pos hd_pos_nat hp_pr.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast hp_pr.one_lt)
      have hom_ge_w : omegaMax ≤ (om : ℝ) / (DropCert.C : ℝ) := by
        have h1 : (DropCert.WMAX : ℝ) ≤ (om : ℝ) := by exact_mod_cast le_max_right _ _
        have hom_eq : omegaMax = (DropCert.WMAX : ℝ) / (DropCert.C : ℝ) := by
          unfold omegaMax DropCert.WMAX DropCert.C; norm_num
        rw [hom_eq]; exact div_le_div_of_nonneg_right h1 hC_pos.le
      have hom_ge_rat : (b1 : ℝ) / (remLo : ℝ) ≤ (om : ℝ) / (DropCert.C : ℝ) := by
        have h1 : (DropCert.cdiv (b1 * DropCert.C) remLo : ℝ) ≤ (om : ℝ) := by
          exact_mod_cast le_max_left _ _
        have h2 := cdiv_ge_div (a := b1 * DropCert.C) (b := remLo) hremLo_pos
        have h3 : ((b1 * DropCert.C : ℕ) : ℝ) / (remLo : ℝ) / (DropCert.C : ℝ) =
            (b1 : ℝ) / (remLo : ℝ) := by
          push_cast; field_simp [hremLo_r.ne', hC_pos.ne']
        rw [← h3]
        exact div_le_div_of_nonneg_right (le_trans h2 h1) hC_pos.le
      have hsift_le : siftSum oneWeight (X / (d * p) + 1) 1 p ≤
          (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) *
            ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by
        by_cases hsq : X / (d * p) + 1 ≤ p * p
        · have h1 := hS1 (X / (d * p) + 1) p hyZ hsq
          have hlogy_pos : 0 < Real.log ((X / (d * p) + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < X / (d * p) + 1))
          have hlogp_le : Real.log (p : ℝ) ≤ ((b1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
            rw [← Real.log_rpow hX_pos]
            exact Real.log_le_log hp_pos (mem_primeIoc_natPowX_bounds hp_ioc).2
          have hinv : 1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) ≤
              (1 + δ) * ((b1 : ℝ) / (remLo : ℝ)) / Real.log (p : ℝ) := by
            rw [div_le_div_iff₀ hlogy_pos hlogp_pos]
            have hm := mul_le_mul_of_nonneg_left hrem_log (by positivity : (0 : ℝ) ≤ (b1 : ℝ) / (remLo : ℝ))
            have heq : (b1 : ℝ) / (remLo : ℝ) * (((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
                ((b1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
              field_simp [hremLo_r.ne', hC_pos.ne']
            have heq2 : (b1 : ℝ) / (remLo : ℝ) * ((1 + δ) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ)) =
                (1 + δ) * ((b1 : ℝ) / (remLo : ℝ)) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ) := by ring
            linarith
          have hinv2 : 1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) ≤
              (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) / Real.log (p : ℝ) :=
            le_trans hinv (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hom_ge_rat (by positivity)) hlogp_pos.le)
          have hm := mul_le_mul_of_nonneg_left hinv2
            (by positivity : 0 ≤ (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ))
          have heq1 : (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) * (1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ)) =
              (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) := by ring
          have heq2 : (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) * ((1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) / Real.log (p : ℝ)) =
              (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log (p : ℝ) := by ring
          linarith
        · have h2 := hS2 (X / (d * p) + 1) p hpZ (by omega) hy16
          have h1 : (1 + δ) * omegaMax ≤ (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) := by
            have hnn : 0 ≤ omegaMax := by unfold omegaMax; norm_num
            have ha := mul_le_mul_of_nonneg_left hom_ge_w (by positivity : (0 : ℝ) ≤ 1 + δ)
            have hb := mul_le_mul_of_nonneg_right (by nlinarith only [hδ] : (1 + δ) ≤ (1 + δ) * (1 + δ))
              (by positivity : 0 ≤ (om : ℝ) / (DropCert.C : ℝ))
            nlinarith only [ha, hb, hδ]
          exact le_trans h2 (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (by positivity)) hlogp_pos.le)
      have h1 := le_trans (siftSum_oneWeight_mul_le (y := X) (p := d * p) (z := p) hdp_pos) hsift_le
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy_num (by positivity :
          0 ≤ (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)))) hlogp_pos.le
      have hc3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ 1 + η := by
        have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by dsimp [δ]; nlinarith only [hη, hη_small]
        have h3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ (1 + 3 * δ) * (1 + δ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        dsimp [δ] at h3 ⊢; nlinarith only [h3, hη, hη_small]
      have heq : (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) *
            ((1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ)))) / Real.log (p : ℝ) =
          ((1 + δ) * (1 + δ) * (1 + δ)) * (((om : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))) := by
        field_simp [hd_pos.ne', hp_pos.ne', hlogp_pos.ne']
      have hm2 := mul_le_mul_of_nonneg_right hc3 (by positivity :
        0 ≤ ((om : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
          ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))))
      have heq2 : (1 + η) * (((om : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))) =
          (1 + η) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by ring
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsub : ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
          (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ primeIoc (natPowX X b0) (natPowX X b1), (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeIoc.mp hp).2.2.pos
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
          exact_mod_cast (mem_primeIoc.mp hp).2.2.one_le)
        positivity)
    have hp_il := hprime_invLog b0 b1 hb0 hblt hb1
    have hcdiv := cdiv_ge_div (a := DropCert.invDiffN b0 b1 * om) (b := DropCert.C)
      (by unfold DropCert.C; omega)
    have hm1 := mul_le_mul_of_nonneg_left (le_trans hsub hp_il)
      (by positivity : 0 ≤ (1 + η) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)))
    have hm2 : ((om : ℝ) / (DropCert.C : ℝ)) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ)) ≤
        (DropCert.cdiv (DropCert.invDiffN b0 b1 * om) DropCert.C : ℝ) / (DropCert.V : ℝ) := by
      have h1 : ((om : ℝ) / (DropCert.C : ℝ)) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ)) =
          (((DropCert.invDiffN b0 b1 * om : ℕ) : ℝ) / (DropCert.C : ℝ)) / (DropCert.V : ℝ) := by
        push_cast; field_simp [hC_pos.ne', hV_pos.ne']
      rw [h1]; exact div_le_div_of_nonneg_right hcdiv hV_pos.le
    have hm3 := mul_le_mul_of_nonneg_left hm2
      (by positivity : 0 ≤ (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))))
    have heq : (1 + η) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X : ℝ) / (d : ℝ)) *
          ((1 + η) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ)) / Real.log (X : ℝ)) =
        (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
          (((om : ℝ) / (DropCert.C : ℝ)) * ((DropCert.invDiffN b0 b1 : ℝ) / (DropCert.V : ℝ))) := by
      field_simp [hd_pos.ne', hlogX_pos.ne', hC_pos.ne', hV_pos.ne']
    linarith

private lemma dropEnv_sift_sq {X Z₀ : ℕ} {η : ℝ} (ctx : DropEnvCtx X Z₀ η)
    (d d1 b0 b1 : ℕ) (hd_pos_nat : 0 < d) (hb0 : DropCert.GAP ≤ b0) (hblt : b0 < b1) (hb1 : b1 ≤ DropCert.C)
    (hd1 : (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ))) :
    ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) (Nat.sqrt (X / (d * p)) + 1) ≤
      (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        ((DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
          (max b0 (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0)) : ℝ) /
          (DropCert.V : ℝ)) := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by have := ctx.hη; positivity
  have hX_10000 := ctx.hX_10000
  have hη := ctx.hη
  have hη_small := ctx.hη_small
  have hX_pos := ctx.hX_pos
  have hlogX_pos := ctx.hlogX_pos
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv := ctx.hlog_inv
  have hgap_ge_Z := ctx.hgap_ge_Z
  have hpi_ge := ctx.hpi_ge
  have hmono := ctx.hmono
  have hS1 := ctx.hS1
  have hS2 := ctx.hS2
  have hprime_inv := dropEnv_prime_inv ctx
  have hsift_base := dropEnv_sift_base ctx
  let remLo := max b0 (if d1 + b1 < DropCert.C then DropCert.C - d1 - b1 else 0)
  have hremLo_pos : 0 < remLo := lt_of_lt_of_le (by unfold DropCert.GAP at hb0; omega : 0 < b0) (le_max_left _ _)
  have hremLo_r : (0 : ℝ) < (remLo : ℝ) := by exact_mod_cast hremLo_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hterm : ∀ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
      siftSum oneWeight X (d * p) (Nat.sqrt (X / (d * p)) + 1) ≤
        (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
          ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hdp2⟩
    rcases hsift_base d d1 b0 b1 p hd_pos_nat hb0 hblt hb1 hd1 hp_ioc hdp2 with
      ⟨_, hyZ, hy_gt1, _, hy_num, hrem_log⟩
    change ((X / (d * p) + 1 : ℕ) : ℝ) ≤ (1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ))) at hy_num
    change ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ (1 + δ) * Real.log ((X / (d * p) + 1 : ℕ) : ℝ) at hrem_log
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeIoc.mp hp_ioc).2.2.pos
    have hdp_pos : 0 < d * p := Nat.mul_pos (by omega) (mem_primeIoc.mp hp_ioc).2.2.pos
    have hsq : X / (d * p) + 1 ≤ (Nat.sqrt (X / (d * p)) + 1) * (Nat.sqrt (X / (d * p)) + 1) := by
      have := Nat.lt_succ_sqrt (X / (d * p)); nlinarith
    have h1 := le_trans (siftSum_oneWeight_mul_le (y := X) (p := d * p)
        (z := Nat.sqrt (X / (d * p)) + 1) hdp_pos) (hS1 (X / (d * p) + 1) _ hyZ hsq)
    have hlogy_pos : 0 < Real.log ((X / (d * p) + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X / (d * p) + 1))
    have hinv_logy : 1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) ≤
        (1 + δ) * ((DropCert.C : ℝ) / (remLo : ℝ)) / Real.log (X : ℝ) := by
      have h2 : ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) / (1 + δ) ≤
          Real.log ((X / (d * p) + 1 : ℕ) : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h3 := one_div_le_one_div_of_le (by positivity) h2
      have heq : 1 / (((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) / (1 + δ)) =
          (1 + δ) * ((DropCert.C : ℝ) / (remLo : ℝ)) / Real.log (X : ℝ) := by
        field_simp [hremLo_r.ne', hC_pos.ne', hlogX_pos.ne']
      linarith
    have hc3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ 1 + η := by
      have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by dsimp [δ]; nlinarith only [hη, hη_small]
      have h3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ (1 + 3 * δ) * (1 + δ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      dsimp [δ] at h3 ⊢; nlinarith only [h3, hη, hη_small]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hy_num (by positivity : (0 : ℝ) ≤ 1 + δ))
      hinv_logy (by positivity) (by positivity)
    have heq1 : (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) / Real.log ((X / (d * p) + 1 : ℕ) : ℝ) =
        (1 + δ) * ((X / (d * p) + 1 : ℕ) : ℝ) * (1 / Real.log ((X / (d * p) + 1 : ℕ) : ℝ)) := by ring
    have heq2 : (1 + δ) * ((1 + δ) * ((X : ℝ) / ((d : ℝ) * (p : ℝ)))) *
          ((1 + δ) * ((DropCert.C : ℝ) / (remLo : ℝ)) / Real.log (X : ℝ)) =
        ((1 + δ) * (1 + δ) * (1 + δ)) *
          (((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
            ((1 : ℝ) / (p : ℝ))) := by
      field_simp [hd_pos.ne', hp_pos.ne', hlogX_pos.ne', hremLo_r.ne']
    have hm2 := mul_le_mul_of_nonneg_right hc3 (by positivity :
      0 ≤ ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
        ((1 : ℝ) / (p : ℝ)))
    have heq3 : (1 + η) * (((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
          ((DropCert.C : ℝ) / (remLo : ℝ)) * ((1 : ℝ) / (p : ℝ))) =
        (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
          ((1 : ℝ) / (p : ℝ)) := by ring
    linarith
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum1
  have hsub : ∑ p ∈ (primeIoc (natPowX X b0) (natPowX X b1)).filter (fun p => d * p * p < X),
        (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ primeIoc (natPowX X b0) (natPowX X b1), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by positivity)
  have hp_inv := hprime_inv b0 b1 hb0 hblt hb1
  have hcdiv := cdiv_ge_div (a := DropCert.logUbN b0 b1 * DropCert.C) (b := remLo) hremLo_pos
  have hm1 := mul_le_mul_of_nonneg_left (le_trans hsub hp_inv)
    (by positivity : 0 ≤ (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)))
  have hm2 : ((DropCert.C : ℝ) / (remLo : ℝ)) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) ≤
      (DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C) remLo : ℝ) / (DropCert.V : ℝ) := by
    have h1 : ((DropCert.C : ℝ) / (remLo : ℝ)) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ)) =
        (((DropCert.logUbN b0 b1 * DropCert.C : ℕ) : ℝ) / (remLo : ℝ)) / (DropCert.V : ℝ) := by
      push_cast; field_simp [hremLo_r.ne', hV_pos.ne']
    rw [h1]; exact div_le_div_of_nonneg_right hcdiv hV_pos.le
  have hm3 := mul_le_mul_of_nonneg_left hm2
    (by positivity : 0 ≤ (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))))
  have heq : (1 + η) * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) * ((DropCert.C : ℝ) / (remLo : ℝ)) *
        ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) =
      (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        (((DropCert.C : ℝ) / (remLo : ℝ)) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) := by ring
  linarith

private lemma dropEnv_lastFac_sym2 {X Z₀ : ℕ} {η : ℝ} (ctx : DropEnvCtx X Z₀ η)
    (d d1 p0 p1 : ℕ) (hd_pos_nat : 0 < d) (hp0 : DropCert.GAP ≤ p0) (hplt : p0 < p1) (hp1 : p1 ≤ DropCert.C)
    (hd1 : (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ)))
    (s : ℕ) (hs : s ∈ primeIoc (natPowX X p0) (natPowX X p1)) (hds2 : d * s * s < X) :
    siftSum oneWeight X (d * s) s ≤
      (1 + η) * ((X : ℝ) / ((d : ℝ) * (s : ℝ) * Real.log (X : ℝ))) *
        (((let remLo := max p0 (if d1 + p1 < DropCert.C then DropCert.C - d1 - p1 else 0)
           let om := if 2 * p1 ≤ remLo then DropCert.WMAX
             else max (DropCert.cdiv (p1 * DropCert.C) remLo) DropCert.WMAX
           om : ℝ) / (p0 : ℝ))) := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by have := ctx.hη; positivity
  have hX_10000 := ctx.hX_10000
  have hη := ctx.hη
  have hη_small := ctx.hη_small
  have hX_pos := ctx.hX_pos
  have hlogX_pos := ctx.hlogX_pos
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv := ctx.hlog_inv
  have hgap_ge_Z := ctx.hgap_ge_Z
  have hpi_ge := ctx.hpi_ge
  have hmono := ctx.hmono
  have hS1 := ctx.hS1
  have hS2 := ctx.hS2
  have hsift_base := dropEnv_sift_base ctx
  rcases hsift_base d d1 p0 p1 s hd_pos_nat hp0 hplt hp1 hd1 hs hds2 with
    ⟨hsZ, hyZ, hy_gt1, hy16, hy_num, hrem_log⟩
  change ((X / (d * s) + 1 : ℕ) : ℝ) ≤ (1 + δ) * ((X : ℝ) / ((d : ℝ) * (s : ℝ))) at hy_num
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (mem_primeIoc.mp hs).2.2.pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hds_pos : 0 < d * s := Nat.mul_pos (by exact_mod_cast hd_pos) (mem_primeIoc.mp hs).2.2.pos
  have hlogs_pos : 0 < Real.log (s : ℝ) :=
    Real.log_pos (by exact_mod_cast (mem_primeIoc.mp hs).2.2.one_lt)
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (by unfold DropCert.GAP at hp0; omega : 0 < p0)
  let remLo := max p0 (if d1 + p1 < DropCert.C then DropCert.C - d1 - p1 else 0)
  change ((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ (1 + δ) * Real.log ((X / (d * s) + 1 : ℕ) : ℝ) at hrem_log
  have hremLo_pos : 0 < remLo := lt_of_lt_of_le (by unfold DropCert.GAP at hp0; omega : 0 < p0) (le_max_left _ _)
  have hremLo_r : (0 : ℝ) < (remLo : ℝ) := by exact_mod_cast hremLo_pos
  let om := if 2 * p1 ≤ remLo then DropCert.WMAX
    else max (DropCert.cdiv (p1 * DropCert.C) remLo) DropCert.WMAX
  have hom_ge_w : omegaMax ≤ (om : ℝ) / (DropCert.C : ℝ) := by
    have h1 : (DropCert.WMAX : ℝ) ≤ (om : ℝ) := by
      dsimp [om]; split_ifs
      · exact le_refl _
      · exact_mod_cast le_max_right _ _
    have hom_eq : omegaMax = (DropCert.WMAX : ℝ) / (DropCert.C : ℝ) := by
      unfold omegaMax DropCert.WMAX DropCert.C; norm_num
    rw [hom_eq]; exact div_le_div_of_nonneg_right h1 hC_pos.le
  have hlogs_ge : ((p0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) ≤ Real.log (s : ℝ) := by
    rw [← Real.log_rpow hX_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) (mem_primeIoc_natPowX_bounds hs).1.le
  have hinv_logs : 1 / Real.log (s : ℝ) ≤ ((DropCert.C : ℝ) / (p0 : ℝ)) / Real.log (X : ℝ) := by
    have h1 := one_div_le_one_div_of_le (by positivity) hlogs_ge
    have heq : 1 / (((p0 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
        ((DropCert.C : ℝ) / (p0 : ℝ)) / Real.log (X : ℝ) := by
      field_simp [hp0_pos.ne', hC_pos.ne', hlogX_pos.ne']
    linarith
  have hsift_le : siftSum oneWeight (X / (d * s) + 1) 1 s ≤
      (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) *
        ((X / (d * s) + 1 : ℕ) : ℝ) / Real.log (s : ℝ) := by
    by_cases hsq : X / (d * s) + 1 ≤ s * s
    · have h1 := hS1 (X / (d * s) + 1) s hyZ hsq
      have hlogy_pos : 0 < Real.log ((X / (d * s) + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X / (d * s) + 1))
      have hlogs_le : Real.log (s : ℝ) ≤ ((p1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
        rw [← Real.log_rpow hX_pos]
        exact Real.log_le_log hs_pos (mem_primeIoc_natPowX_bounds hs).2
      have hinv : 1 / Real.log ((X / (d * s) + 1 : ℕ) : ℝ) ≤
          (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) / Real.log (s : ℝ) := by
        rw [div_le_div_iff₀ hlogy_pos hlogs_pos]
        have hom_rat : (p1 : ℝ) / (remLo : ℝ) ≤ (om : ℝ) / (DropCert.C : ℝ) := by
          dsimp [om]
          split_ifs with h2p
          · have h1' : (p1 : ℝ) / (remLo : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hremLo_r (by norm_num)]
              have h2r : ((p1 * 2 : ℕ) : ℝ) ≤ (remLo : ℝ) := by exact_mod_cast (by omega : p1 * 2 ≤ remLo)
              push_cast at h2r; linarith
            have hw : (1 : ℝ) / 2 ≤ (DropCert.WMAX : ℝ) / (DropCert.C : ℝ) := by
              unfold DropCert.WMAX DropCert.C; norm_num
            linarith
          · have h1' : (DropCert.cdiv (p1 * DropCert.C) remLo : ℝ) ≤
                ((max (DropCert.cdiv (p1 * DropCert.C) remLo) DropCert.WMAX : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_max_left (DropCert.cdiv (p1 * DropCert.C) remLo) DropCert.WMAX)
            have h2' := cdiv_ge_div (a := p1 * DropCert.C) (b := remLo) hremLo_pos
            have h3' : ((p1 * DropCert.C : ℕ) : ℝ) / (remLo : ℝ) / (DropCert.C : ℝ) =
                (p1 : ℝ) / (remLo : ℝ) := by
              push_cast; field_simp [hremLo_r.ne', hC_pos.ne']
            rw [← h3']
            exact div_le_div_of_nonneg_right (le_trans h2' h1') hC_pos.le
        have hm := mul_le_mul_of_nonneg_left hrem_log (by positivity : (0 : ℝ) ≤ (p1 : ℝ) / (remLo : ℝ))
        have heq : (p1 : ℝ) / (remLo : ℝ) * (((remLo : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ)) =
            ((p1 : ℝ) / (DropCert.C : ℝ)) * Real.log (X : ℝ) := by
          field_simp [hremLo_r.ne', hC_pos.ne']
        have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hom_rat (by positivity : (0 : ℝ) ≤ 1 + δ))
          hlogy_pos.le
        have heq2 : (p1 : ℝ) / (remLo : ℝ) * ((1 + δ) * Real.log ((X / (d * s) + 1 : ℕ) : ℝ)) =
            (1 + δ) * ((p1 : ℝ) / (remLo : ℝ)) * Real.log ((X / (d * s) + 1 : ℕ) : ℝ) := by ring
        linarith
      have hm := mul_le_mul_of_nonneg_left hinv
        (by positivity : 0 ≤ (1 + δ) * ((X / (d * s) + 1 : ℕ) : ℝ))
      have heq1 : (1 + δ) * ((X / (d * s) + 1 : ℕ) : ℝ) * (1 / Real.log ((X / (d * s) + 1 : ℕ) : ℝ)) =
          (1 + δ) * ((X / (d * s) + 1 : ℕ) : ℝ) / Real.log ((X / (d * s) + 1 : ℕ) : ℝ) := by ring
      have heq2 : (1 + δ) * ((X / (d * s) + 1 : ℕ) : ℝ) * ((1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) / Real.log (s : ℝ)) =
          (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X / (d * s) + 1 : ℕ) : ℝ) / Real.log (s : ℝ) := by ring
      linarith
    · have h2 := hS2 (X / (d * s) + 1) s hsZ (by omega) hy16
      have h1 : (1 + δ) * omegaMax ≤ (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left hom_ge_w (by positivity : (0 : ℝ) ≤ 1 + δ)
        have hb := mul_le_mul_of_nonneg_right (by nlinarith only [hδ] : (1 + δ) ≤ (1 + δ) * (1 + δ))
          (by positivity : 0 ≤ (om : ℝ) / (DropCert.C : ℝ))
        nlinarith only [ha, hb, hδ]
      exact le_trans h2 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity)) hlogs_pos.le)
  have h1 := le_trans (siftSum_oneWeight_mul_le (y := X) (p := d * s) (z := s) hds_pos) hsift_le
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hy_num (by positivity :
      0 ≤ (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)))) hinv_logs (by positivity) (by positivity)
  have hc3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ 1 + η := by
    have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by dsimp [δ]; nlinarith only [hη, hη_small]
    have h3 : (1 + δ) * (1 + δ) * (1 + δ) ≤ (1 + 3 * δ) * (1 + δ) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    dsimp [δ] at h3 ⊢; nlinarith only [h3, hη, hη_small]
  have heq1 : (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X / (d * s) + 1 : ℕ) : ℝ) / Real.log (s : ℝ) =
      (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) * ((X / (d * s) + 1 : ℕ) : ℝ) * (1 / Real.log (s : ℝ)) := by ring
  have heq2 : (1 + δ) * (1 + δ) * ((om : ℝ) / (DropCert.C : ℝ)) *
        ((1 + δ) * ((X : ℝ) / ((d : ℝ) * (s : ℝ)))) * (((DropCert.C : ℝ) / (p0 : ℝ)) / Real.log (X : ℝ)) =
      ((1 + δ) * (1 + δ) * (1 + δ)) * (((X : ℝ) / ((d : ℝ) * (s : ℝ) * Real.log (X : ℝ))) *
        ((om : ℝ) / (p0 : ℝ))) := by
    field_simp [hd_pos.ne', hs_pos.ne', hlogX_pos.ne', hC_pos.ne', hp0_pos.ne']
  have hm2 := mul_le_mul_of_nonneg_right hc3 (by positivity :
    0 ≤ ((X : ℝ) / ((d : ℝ) * (s : ℝ) * Real.log (X : ℝ))) * ((om : ℝ) / (p0 : ℝ)))
  have heq3 : (1 + η) * (((X : ℝ) / ((d : ℝ) * (s : ℝ) * Real.log (X : ℝ))) * ((om : ℝ) / (p0 : ℝ))) =
      (1 + η) * ((X : ℝ) / ((d : ℝ) * (s : ℝ) * Real.log (X : ℝ))) * ((om : ℝ) / (p0 : ℝ)) := by ring
  linarith

private lemma dropEnv_z1_tail {X Z₀ : ℕ} {η : ℝ} (ctx : DropEnvCtx X Z₀ η) :
    ((X : ℝ) / (natPowX X DropCert.GAP : ℝ)) * (2 * Real.log (X : ℝ)) ^ 3 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by have := ctx.hη; positivity
  have hX_10000 := ctx.hX_10000
  have hη := ctx.hη
  have hη_small := ctx.hη_small
  have hX_pos := ctx.hX_pos
  have hlogX_pos := ctx.hlogX_pos
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv := ctx.hlog_inv
  have hgap_ge_Z := ctx.hgap_ge_Z
  have hpi_ge := ctx.hpi_ge
  have hmono := ctx.hmono
  have hS1 := ctx.hS1
  have hS2 := ctx.hS2
  have hz1_pos : (0 : ℝ) < (natPowX X DropCert.GAP : ℝ) := by
    have := (hgap_ge_Z DropCert.GAP (le_refl _)).2; exact_mod_cast (by omega : 0 < natPowX X DropCert.GAP)
  have hlog_pow : (2 * Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ) ≤ η * (natPowX X DropCert.GAP : ℝ) := by
    have h4 : (2 * Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ) = 8 * (Real.log (X : ℝ)) ^ 4 := by ring
    rw [h4]
    have h5 : (Real.log (X : ℝ) / 20) ^ 5 / 120 ≤ Real.exp (Real.log (X : ℝ) / 20) := by
      have h0 : 0 ≤ Real.log (X : ℝ) / 20 := by positivity
      have h := Real.sum_le_exp_of_nonneg h0 6
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have hnn : 0 ≤ 1 + Real.log (X : ℝ) / 20 + (Real.log (X : ℝ) / 20) ^ 2 / 2 +
          (Real.log (X : ℝ) / 20) ^ 3 / 6 + (Real.log (X : ℝ) / 20) ^ 4 / 24 := by positivity
      linarith
    have hexp_le : Real.exp (Real.log (X : ℝ) / 20) ≤ (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hX_pos _), Real.log_rpow hX_pos]
      refine Real.exp_le_exp.mpr ?_
      have hgap_ge : (1 : ℝ) / 20 ≤ (DropCert.GAP : ℝ) / (DropCert.C : ℝ) := by
        unfold DropCert.GAP DropCert.C; norm_num
      nlinarith only [hgap_ge, hlogX_pos]
    have hrpow_le_2 : (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) ≤ 2 * (natPowX X DropCert.GAP : ℝ) := by
      have hfl := rpow_lt_natPowX_succ X DropCert.GAP
      have h10 : (10000 : ℝ) ≤ (natPowX X DropCert.GAP : ℝ) := by
        exact_mod_cast (hgap_ge_Z DropCert.GAP (le_refl _)).2
      linarith
    have h5_le : (Real.log (X : ℝ)) ^ 5 ≤ 768000000 * (natPowX X DropCert.GAP : ℝ) := by
      have hcomb : (Real.log (X : ℝ) / 20) ^ 5 / 120 ≤ 2 * (natPowX X DropCert.GAP : ℝ) :=
        le_trans h5 (le_trans hexp_le hrpow_le_2)
      have heq : (Real.log (X : ℝ) / 20) ^ 5 / 120 = (Real.log (X : ℝ)) ^ 5 / 384000000 := by ring
      rw [heq] at hcomb
      linarith
    have hηL : (6144000000 : ℝ) ≤ η * Real.log (X : ℝ) := by
      have h1 : (1000000000000 : ℝ) / η ≤ Real.log (X : ℝ) := ctx.hlogX_big
      have h2 : (1000000000000 : ℝ) ≤ Real.log (X : ℝ) * η := (div_le_iff₀ hη).mp h1
      linarith
    have hmul : 8 * (Real.log (X : ℝ)) ^ 4 * Real.log (X : ℝ) ≤
        η * (natPowX X DropCert.GAP : ℝ) * Real.log (X : ℝ) := by
      have h8 : 8 * (Real.log (X : ℝ)) ^ 4 * Real.log (X : ℝ) = 8 * (Real.log (X : ℝ)) ^ 5 := by ring
      rw [h8]
      nlinarith only [h5_le, hηL, hz1_pos]
    exact le_of_mul_le_mul_right hmul hlogX_pos
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hz1_pos hlogX_pos]
  nlinarith only [hlog_pow, hX_pos]


/-- Eventually in `X`, `DropEnv X η` holds for any `0 < η ≤ 1 / 1000`. -/
theorem eventually_dropEnv {η : ℝ} (hη : 0 < η) (hη_small : η ≤ 1 / 1000) :
    ∀ᶠ X : ℕ in atTop, DropEnv X η := by
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by positivity
  rcases eventually_siftSum_oneWeight_le_omegaMax hδ with ⟨Z₀, hZ₀_100, hS1, hS2, _⟩
  rcases eventually_atTop.mp (eventually_pi_bounds hδ) with ⟨X_pi, hX_pi⟩
  let L₀ : ℝ := max (1000000000000 / η) (max (Real.log (max (Z₀ : ℝ) (max X_pi 10)) * 20) 100000)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let X₀ : ℕ := max 10000 (Nat.ceil (Real.exp (20 * L₀)) + 10)
  rw [eventually_atTop]
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_10000 : 10000 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_ge : 20 * L₀ ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (20 * L₀) ≤ (X : ℝ) := by
      have hce : Nat.ceil (Real.exp (20 * L₀)) ≤ X :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) hX)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hce)
    rw [← Real.log_exp (20 * L₀)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog_inv : 1 / Real.log (X : ℝ) ≤ η / 1000000000000 := by
    have h1 : 1000000000000 / η ≤ Real.log (X : ℝ) :=
      le_trans (le_max_left _ _) (by linarith : L₀ ≤ Real.log (X : ℝ))
    rw [div_le_iff₀ hlogX_pos]
    have h2 : (1000000000000 : ℝ) ≤ Real.log (X : ℝ) * η := (div_le_iff₀ hη).mp h1
    linarith
  have hgap_ge_Z : ∀ a : ℕ, DropCert.GAP ≤ a →
      Z₀ ≤ natPowX X a ∧ X_pi ≤ (natPowX X a : ℝ) ∧ 10000 ≤ natPowX X a := by
    intro a ha
    have ha_r : (DropCert.GAP : ℝ) / (DropCert.C : ℝ) ≤ (a : ℝ) / (DropCert.C : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha) hC_pos.le
    have hlog_rpow : L₀ ≤ Real.log ((X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ))) := by
      rw [Real.log_rpow hX_pos]
      have hgap_ge : (1 : ℝ) / 20 ≤ (DropCert.GAP : ℝ) / (DropCert.C : ℝ) := by
        unfold DropCert.GAP DropCert.C; norm_num
      have h1 : (1 : ℝ) / 20 ≤ (a : ℝ) / (DropCert.C : ℝ) := le_trans hgap_ge ha_r
      nlinarith only [h1, hlogX_ge, hL₀_pos]
    have hrpow_ge : Real.exp L₀ ≤ (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hX_pos _)]
      exact Real.exp_le_exp.mpr hlog_rpow
    have hmax_le : max (Z₀ : ℝ) (max X_pi 10) + 10000 ≤ Real.exp L₀ := by
      have hM_pos : 0 < max (Z₀ : ℝ) (max X_pi 10) := lt_of_lt_of_le (by norm_num)
        (le_trans (le_max_right _ _) (le_max_right _ _))
      have hlogM : Real.log (max (Z₀ : ℝ) (max X_pi 10)) * 20 ≤ L₀ :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hlogM_nn : 0 ≤ Real.log (max (Z₀ : ℝ) (max X_pi 10)) :=
        Real.log_nonneg (le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have h1 : Real.log (max (Z₀ : ℝ) (max X_pi 10)) + 10 ≤ L₀ := by
        have hL100 : (100000 : ℝ) ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have h2 : max (Z₀ : ℝ) (max X_pi 10) * Real.exp 10 ≤ Real.exp L₀ := by
        rw [← Real.exp_log hM_pos, ← Real.exp_add]
        exact Real.exp_le_exp.mpr h1
      have he10 : (10002 : ℝ) ≤ Real.exp 10 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 10
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hM_ge10 : (10 : ℝ) ≤ max (Z₀ : ℝ) (max X_pi 10) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      nlinarith only [h2, he10, hM_ge10]
    have hfl := rpow_lt_natPowX_succ X a
    refine ⟨?_, ?_, ?_⟩
    · have : (Z₀ : ℝ) ≤ (natPowX X a : ℝ) := by
        have := le_max_left (Z₀ : ℝ) (max X_pi 10); linarith
      exact_mod_cast this
    · have := le_trans (le_max_left X_pi 10) (le_max_right (Z₀ : ℝ) (max X_pi 10)); linarith
    · have : (10000 : ℝ) ≤ (natPowX X a : ℝ) := by
        have := le_trans (le_max_right X_pi 10) (le_max_right (Z₀ : ℝ) (max X_pi 10)); linarith
      exact_mod_cast this
  have hpi_ge : ∀ n : ℕ, natPowX X DropCert.GAP ≤ n →
      (Nat.primeCounting n : ℝ) ≤ (1 + δ) * (n : ℝ) / Real.log (n : ℝ) := by
    intro n hn
    have hXpi := (hgap_ge_Z DropCert.GAP (le_refl _)).2.1
    have h := (hX_pi (n : ℝ) (le_trans hXpi (by exact_mod_cast hn))).2
    unfold piReal at h; rw [Nat.floor_natCast] at h; exact h
  have hrpow2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (DropCert.C : ℝ)) := by
    rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hX_pos _), Real.log_rpow hX_pos]
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hC_val : (DropCert.C : ℝ) = 1000000 := by unfold DropCert.C; norm_num
    have hL100 : (100000 : ℝ) ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [hC_val]; linarith
  have hmono : ∀ a b : ℕ, a < b → b ≤ 2 * DropCert.C → natPowX X a < natPowX X b :=
    fun a b hab _ => natPowX_strictMono_of_rpow_ge_two (by omega) hrpow2 hab
  -- Uniform prime_inv bound
  have hctx : DropEnvCtx X Z₀ η :=
    { hX_10000 := hX_10000
      hη := hη
      hη_small := hη_small
      hX_pos := hX_pos
      hlogX_big := le_trans (le_max_left _ _) (by linarith : L₀ ≤ Real.log (X : ℝ))
      hlogX_pos := hlogX_pos
      hlog_inv := hlog_inv
      hgap_ge_Z := fun a ha => ⟨(hgap_ge_Z a ha).1, (hgap_ge_Z a ha).2.2⟩
      hpi_ge := hpi_ge
      hmono := hmono
      hS1 := hS1
      hS2 := hS2 }
  refine ⟨hX_10000, hη, hη_small, ?_, hmono, dropEnv_prime_inv hctx, dropEnv_prime_invLog hctx,
    dropEnv_lastFac hctx, dropEnv_sift_sq hctx, dropEnv_lastFac_sym2 hctx, dropEnv_z1_tail hctx⟩
  have h1 : 1000000000000 / η ≤ Real.log (X : ℝ) := hctx.hlogX_big
  have hpos : 0 < 1 / η := by positivity
  rw [div_eq_mul_inv] at h1 ⊢
  have hpos' : 0 < η⁻¹ := by positivity
  nlinarith only [h1, hpos']

end EventualDropEnv

end Maynard2019PrimesMissingDecimalDigit
