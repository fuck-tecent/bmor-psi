import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.ContinuousMap.Weierstrass
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack26
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack32
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack34
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack50
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack51
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack54
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 56 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/RankOne.lean (this project)
section
namespace BlueMod.Exc

open LeafWeilAux

private lemma pk2a98bd_rankOne_key (m : ℕ) (H : ℝ) (hm : 0 < m) (hH : 1 ≤ H) :
    H ≤ max 1 (H / Real.sqrt m) * (1 + Real.sqrt m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  rcases le_or_gt H (Real.sqrt m) with h | h
  · calc H ≤ 1 * (1 + Real.sqrt m) := by linarith
      _ ≤ max 1 (H / Real.sqrt m) * (1 + Real.sqrt m) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hq : 0 ≤ H / Real.sqrt m := by positivity
    calc H ≤ H / Real.sqrt m + H := by linarith
      _ = H / Real.sqrt m * (1 + Real.sqrt m) := by field_simp
      _ ≤ max 1 (H / Real.sqrt m) * (1 + Real.sqrt m) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma pk2a98bd_rankOne_star_lower (ε : ℝ) (m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) (hm : 0 < m) (hH : 1 ≤ H)
    (hJ : 1/2 ≤ J) (hJ1 : J < 1) :
    H * Real.sqrt H * Anorm J γ * (((1 : ℕ) : ℝ) * m * J * (H * Real.sqrt ((1 : ℕ) : ℝ))) ^ ε ≤
      starRHS ε 1 m H J τ γ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hH0 : 0 < H := by linarith
  have hT : Tsh 1 m H J = H / Real.sqrt m := by
    simp only [Tsh, gR, Nat.gcd_one_left, Nat.cast_one, one_pow, div_one, Real.sqrt_one, mul_one,
      max_eq_left hm1, max_eq_right hJ1.le]
  have hg : gR 1 m = 1 := by simp [gR]
  set P : ℝ := (((1 : ℕ) : ℝ) * m * J * (H * Real.sqrt ((1 : ℕ) : ℝ))) ^ ε with hP
  have hP0 : 0 ≤ P := by positivity
  have hA0 : 0 ≤ Anorm J γ := Real.sqrt_nonneg _
  have hτ : (1 : ℝ) ≤ (1 + |τ|) ^ (7 : ℕ) := one_le_pow₀ (by linarith [abs_nonneg τ])
  have hJs : 1 ≤ Real.sqrt (1 + J / ((1 : ℕ) : ℝ)) := Real.one_le_sqrt.mpr (by
    have : 0 ≤ J / ((1 : ℕ) : ℝ) := by positivity
    linarith)

  have hroot : Real.sqrt H ≤ max 1 (Tsh 1 m H J) ^ (1/2 : ℝ) *
      Real.sqrt (1 + Real.sqrt (gR 1 m * m) / ((1 : ℕ) : ℝ)) := by
    rw [hT, hg, one_mul, Nat.cast_one, div_one, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (le_trans zero_le_one (le_max_left _ _))]
    exact Real.sqrt_le_sqrt (pk2a98bd_rankOne_key m H hm hH)
  have hroot0 : 0 ≤ max 1 (Tsh 1 m H J) ^ (1/2 : ℝ) *
      Real.sqrt (1 + Real.sqrt (gR 1 m * m) / ((1 : ℕ) : ℝ)) := le_trans (Real.sqrt_nonneg _) hroot
  have hC : H * Real.sqrt ((1 : ℕ) : ℝ) = H := by simp
  unfold starRHS
  rw [hC]
  calc H * Real.sqrt H * Anorm J γ * P
      = (H * Anorm J γ * P) * Real.sqrt H := by ring
    _ ≤ (H * Anorm J γ * P) * (max 1 (Tsh 1 m H J) ^ (1/2 : ℝ) *
          Real.sqrt (1 + Real.sqrt (gR 1 m * m) / ((1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ (H * Anorm J γ * P) * (max 1 (Tsh 1 m H J) ^ (1/2 : ℝ) *
          Real.sqrt (1 + Real.sqrt (gR 1 m * m) / ((1 : ℕ) : ℝ))) *
          ((1 + |τ|) ^ (7 : ℕ) * Real.sqrt (1 + J / ((1 : ℕ) : ℝ))) := by
        have h1 : 1 ≤ (1 + |τ|) ^ (7 : ℕ) * Real.sqrt (1 + J / ((1 : ℕ) : ℝ)) := by nlinarith
        have h0 : 0 ≤ (H * Anorm J γ * P) * (max 1 (Tsh 1 m H J) ^ (1/2 : ℝ) *
          Real.sqrt (1 + Real.sqrt (gR 1 m * m) / ((1 : ℕ) : ℝ))) :=
          mul_nonneg (by positivity) hroot0
        nlinarith
    _ = _ := by rw [hP, hC]; ring

theorem leaf_exc_rankOne :
    RegionBound (fun R m H J τ => RegST2 R m H J τ ∧ (R = 1 ∧ J < 1)) (1/2) := by
  intro ω hω ε hε
  have hcont : Continuous ω := (hω.1 0).continuous
  have hcs : HasCompactSupport ω :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hω.2
  obtain ⟨B0, hB0⟩ := hcont.bounded_above_of_compact_support hcs
  set B : ℝ := max B0 0 with hBdef
  have hB : ∀ x, ‖ω x‖ ≤ B := fun x => (hB0 x).trans (le_max_left _ _)
  have hBnn : 0 ≤ B := le_max_right _ _
  obtain ⟨D, hD, hDiv⟩ := divisor_bound ε hε
  refine ⟨2 * (16 * B * D * D * 8 ^ ε) + 1, by positivity, ?_⟩
  intro R m H J τ s γ hA hPr
  obtain ⟨hST, hR1, hJ1⟩ := hPr
  obtain ⟨hR, hm, hH, hJ, -⟩ := hA
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hH0 : (0 : ℝ) < H := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  set C : ℝ := H * Real.sqrt R with hCdef
  set P : ℝ := ((R : ℝ) * m * J * C) ^ ε with hPdef
  set N : ℕ := ⌈(5/2 : ℝ) * H⌉₊ with hNdef
  have hNle : (N : ℝ) ≤ 4 * H := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (5/2) * H by positivity)
    linarith
  have hsqrtR : 1 ≤ Real.sqrt (R : ℝ) := Real.one_le_sqrt.mpr hR1'
  have hpow : (N : ℝ) ^ ε * (m : ℝ) ^ ε ≤ 8 ^ ε * P := by
    have hbase : (4 * H) * m ≤ 8 * ((R : ℝ) * m * J * C) := by
      have h1 : (m : ℝ) * H * J ≤ ((R : ℝ) * Real.sqrt R) * (m * H * J) :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hR1' hsqrtR)
      have h2 : (m : ℝ) * H * (1/2) ≤ m * H * J := mul_le_mul_of_nonneg_left hJ (by positivity)
      have h3 : (R : ℝ) * m * J * C = ((R : ℝ) * Real.sqrt R) * (m * H * J) := by
        rw [hCdef]; ring
      rw [h3]; nlinarith
    calc (N : ℝ) ^ ε * (m : ℝ) ^ ε = ((N : ℝ) * m) ^ ε :=
          (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
      _ ≤ (8 * ((R : ℝ) * m * J * C)) ^ ε := by
          apply Real.rpow_le_rpow (by positivity) _ hε.le
          nlinarith
      _ = 8 ^ ε * P := Real.mul_rpow (by norm_num) (by positivity)

  have hinner : ∀ j : ℕ, ‖inner ω R m H τ s j‖ ≤
      B * D * D * (8 ^ ε * P) * (8 * (H * Real.sqrt H)) := by
    intro j
    unfold inner
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range N,
        ‖(if (i+1).Coprime R then
          ω ((i+1 : ℕ) / H) * phase (τ * ((i+1 : ℕ) / H)) *
            S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
          else 0)‖ ≤ B * (D * (N : ℝ) ^ ε) * Real.sqrt N * Real.sqrt (Nat.gcd m (i+1)) := by
      intro i hi
      have hiN : ((i + 1 : ℕ) : ℝ) ≤ N := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      split_ifs
      · rw [norm_mul, norm_mul, norm_phase, mul_one]
        have hS := norm_S_le (i+1) m
          ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
        have htau : ((Nat.divisors (i+1)).card : ℝ) ≤ D * (N : ℝ) ^ ε :=
          (hDiv (i+1)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hiN hε.le) hD.le)
        have hsq : Real.sqrt ((i+1 : ℕ) : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hiN
        calc ‖ω ((i+1 : ℕ) / H)‖ * ‖S (i+1) (m : ZMod (i+1))
              ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)‖
            ≤ B * (((Nat.divisors (i+1)).card : ℝ) *
                (Real.sqrt (Nat.gcd m (i+1)) * Real.sqrt ((i+1 : ℕ) : ℝ))) :=
              mul_le_mul (hB _) hS (norm_nonneg _) hBnn
          _ ≤ B * ((D * (N : ℝ) ^ ε) * (Real.sqrt (Nat.gcd m (i+1)) * Real.sqrt N)) := by
              gcongr
          _ = B * (D * (N : ℝ) ^ ε) * Real.sqrt N * Real.sqrt (Nat.gcd m (i+1)) := by ring
      · rw [norm_zero]; positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum := sum_sqrt_gcd_le m N hm
    have htaum := hDiv m
    have hsqN : Real.sqrt N ≤ 2 * Real.sqrt H := by
      calc Real.sqrt N ≤ Real.sqrt (4 * H) := Real.sqrt_le_sqrt hNle
        _ = 2 * Real.sqrt H := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    calc B * (D * (N : ℝ) ^ ε) * Real.sqrt N * ∑ i ∈ Finset.range N, Real.sqrt (Nat.gcd m (i+1))
        ≤ B * (D * (N : ℝ) ^ ε) * Real.sqrt N * (((Nat.divisors m).card : ℝ) * N) := by
          gcongr
      _ ≤ B * (D * (N : ℝ) ^ ε) * Real.sqrt N * ((D * (m : ℝ) ^ ε) * N) := by
          gcongr
      _ = B * D * D * ((N : ℝ) ^ ε * (m : ℝ) ^ ε) * (Real.sqrt N * N) := by ring
      _ ≤ B * D * D * (8 ^ ε * P) * ((2 * Real.sqrt H) * (4 * H)) := by
          gcongr
      _ = B * D * D * (8 ^ ε * P) * (8 * (H * Real.sqrt H)) := by ring

  have hcardJ : ((Jd J).card : ℝ) ≤ 4 * J := by
    unfold Jd
    rw [Nat.card_Ioc]
    have hfl : ⌊J⌋₊ ≤ ⌊2 * J⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hfl]
    have h1 : (⌊2 * J⌋₊ : ℝ) ≤ 2 * J := Nat.floor_le (by linarith)
    have h2 : J < (⌊J⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one J
    linarith
  have hCS : ∑ j ∈ Jd J, ‖γ j‖ ≤ 2 * Anorm J γ := by
    have h := sq_sum_le_card_mul_sum_sq (s := Jd J) (f := fun j => ‖γ j‖)
    have h' : ∑ j ∈ Jd J, ‖γ j‖ ≤ Real.sqrt (((Jd J).card : ℝ) * ∑ j ∈ Jd J, ‖γ j‖ ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt h)
    refine h'.trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Anorm]
    have hA0 : 0 ≤ Real.sqrt (∑ j ∈ Jd J, ‖γ j‖ ^ 2) := Real.sqrt_nonneg _
    have hc : Real.sqrt ((Jd J).card : ℝ) ≤ 2 := by
      calc Real.sqrt ((Jd J).card : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_right hc hA0
  set I : ℝ := B * D * D * (8 ^ ε * P) * (8 * (H * Real.sqrt H)) with hIdef
  have hInn : 0 ≤ I := by positivity
  have hL : LHS ω R m H J τ s γ ≤ I * ∑ j ∈ Jd J, ‖γ j‖ := by
    unfold LHS
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, mul_comm I]
    exact mul_le_mul_of_nonneg_left (hinner j) (norm_nonneg _)

  subst hR1
  have hlow := pk2a98bd_rankOne_star_lower ε m H J τ γ hm hH hJ hJ1
  have hstep2 := starRHS_le_shape ε 1 m H J τ γ hR hH hJ hST.2
  have hshape : H * Real.sqrt H * Anorm J γ * P ≤ 2 * shape (1/2) ε 1 m H J τ γ := hlow.trans hstep2
  have hshape0 : 0 ≤ shape (1/2) ε 1 m H J τ γ := by
    have : 0 ≤ H * Real.sqrt H * Anorm J γ * P := by
      have : 0 ≤ Anorm J γ := Real.sqrt_nonneg _
      positivity
    linarith
  calc LHS ω 1 m H J τ s γ ≤ I * ∑ j ∈ Jd J, ‖γ j‖ := hL
    _ ≤ I * (2 * Anorm J γ) := mul_le_mul_of_nonneg_left hCS hInn
    _ = (16 * B * D * D * 8 ^ ε) * (H * Real.sqrt H * Anorm J γ * P) := by rw [hIdef]; ring
    _ ≤ (16 * B * D * D * 8 ^ ε) * (2 * shape (1/2) ε 1 m H J τ γ) :=
        mul_le_mul_of_nonneg_left hshape (by positivity)
    _ ≤ (2 * (16 * B * D * D * 8 ^ ε) + 1) * shape (1/2) ε 1 m H J τ γ := by nlinarith

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/HoloOrd.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

lemma repoNeumannWeight_eq_repo {Y : ℝ} (g : LogTest Y) :
    repoNeumannWeight g = Erdos287.KuznetsovRadial.neumannPeterssonWeight g := rfl

lemma summable_norm_repoNeumannWeight {Y : ℝ} (g : LogTest Y) :
    Summable (fun k => ‖repoNeumannWeight g k‖) := by
  rw [repoNeumannWeight_eq_repo]
  exact Erdos287.KuznetsovRadial.summable_norm_neumannPeterssonWeight g

lemma budget_le_Dg {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Erdos287.BesselTransform.derivativeBudget g ≤ Dg g := by
  have hb := Erdos287.BesselTransform.derivativeBudget_nonneg g
  have hl : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have he : 1 ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
  have h1 : 1 ≤ 2 * Real.exp 200 * (1 + Real.log (2 * Y)) := by nlinarith
  unfold Dg
  nlinarith

lemma tsum_norm_repoNeumannWeight_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    ∑' k, ‖repoNeumannWeight g k‖ ≤ Dg g := by
  rw [repoNeumannWeight_eq_repo]
  exact (Erdos287.SpectralProbe.tsum_norm_neumannPeterssonWeight_le g).trans (budget_le_Dg g hY)

lemma specHolo_one (m : ℕ) (J : ℝ) (β : ℕ → ℂ) {Y : ℝ} (g : LogTest Y) :
    specHolo 1 m 1 J β Y g = ∑ j ∈ Jd J, β j * repoNeumannSpec g 1 m j := by
  unfold specHolo holoTerm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos ⟨Nat.one_pos, rfl⟩, if_pos rfl]

theorem holo_ord : ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (B : ℝ),
    R = 1 → 0 < m → 1/2 ≤ J → 1 ≤ Y → 0 ≤ B → (∀ w : ℕ, 1 ≤ w → specPet R m w ≤ B) →
      ‖specHolo R m 1 J β Y g‖ ≤ K * Dg g * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β := by
  obtain ⟨K, hK, h⟩ := BlueMod.CRK.holo_ord_gen
  refine ⟨K, hK, ?_⟩
  intro R m J β Y g B hR hm hJ hY hB hpet
  subst hR
  have hb := h (repoNeumannWeight g) (Dg g) m J β B hm hJ hB hpet
    (summable_norm_repoNeumannWeight g) (tsum_norm_repoNeumannWeight_le g hY)
  rw [specHolo_one, Nat.cast_one]
  exact hb

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/HoloMixed.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

lemma specHolo_mixed {R : ℕ} (hR : 2 ≤ R) (m : ℕ) (J : ℝ) (β : ℕ → ℂ) {Y : ℝ} (g : LogTest Y) :
    specHolo R m 1 J β Y g = ∑ j ∈ Jd J, β j *
      (haveI : NeZero (R * 1) := ⟨by omega⟩
       repoMixedNeumannSpec (frickeData R) (by omega : 0 < R) g m j) := by
  unfold specHolo holoTerm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos ⟨by omega, rfl⟩, if_neg (by omega)]

theorem holo_mixed : ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (B : ℝ),
    2 ≤ R → 0 < m → 1/2 ≤ J → 1 ≤ Y → 0 ≤ B → (∀ w : ℕ, 1 ≤ w → specPet R m w ≤ B) →
      ‖specHolo R m 1 J β Y g‖ ≤ K * Dg g * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β := by
  obtain ⟨K, hK, h⟩ := BlueMod.CRK.holo_mixed_gen
  refine ⟨K, hK, ?_⟩
  intro R m J β Y g B hR hm hJ hY hB hpet
  rw [specHolo_mixed hR]
  exact h (repoNeumannWeight g) (Dg g) R m (by omega) J β B hm hJ hB hpet
    (summable_norm_repoNeumannWeight g) (tsum_norm_repoNeumannWeight_le g hY)

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/Holo.lean (this project)
section
namespace BlueMod.Exc

open Erdos287.BesselTransform (LogTest derivativeBudget_nonneg)

lemma dg_nonneg_bf {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) : 0 ≤ Dg g := by
  have hb := derivativeBudget_nonneg g
  have hl : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  unfold Dg
  have : 0 ≤ 1 + Real.log (2 * Y) := by linarith
  positivity

theorem b_holo : HoloBound repoSpecData := by
  obtain ⟨K₁, hK₁, h₁⟩ := holo_ord
  obtain ⟨K₂, hK₂, h₂⟩ := holo_mixed
  refine ⟨K₁ + K₂, by positivity, ?_⟩
  intro R m s J β Y g B hpt hB hpet
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  set X := Dg g * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β with hXdef
  have hX0 : 0 ≤ X := by
    have := dg_nonneg_bf g hY
    rw [hXdef]; unfold Anorm; positivity
  have hK : ∀ K : ℝ, K * Dg g * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β = K * X :=
    fun K => by rw [hXdef]; ring
  rw [hK]
  rcases hs with rfl | rfl
  · rcases Nat.lt_or_ge R 2 with h | h
    · have h1 := h₁ R m J β Y g B (by omega) hm hJ hY hB hpet
      rw [hK] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) hX0)
    · have h2 := h₂ R m J β Y g B h hm hJ hY hB hpet
      rw [hK] at h2
      exact le_trans h2 (mul_le_mul_of_nonneg_right (by linarith) hX0)
  · have h0 : repoSpecData.holo R m (-1) J β Y g = 0 := by
      show specHolo R m (-1) J β Y g = 0
      unfold specHolo holoTerm
      exact Finset.sum_eq_zero fun j _ => by
        rw [dif_neg (fun h => absurd h.2 (by decide)), mul_zero]
    rw [h0, norm_zero]
    exact mul_nonneg (by linarith) hX0

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/Support.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

theorem b_support : SpecSupport repoSpecData := by
  have key : ∀ (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℕ), 0 < R → (∀ n ∈ I, n ≠ 0) →
      IsFiniteMeasure (FI.repoMu R I a (U : ℝ)) ∧
        FI.repoMu R I a (U : ℝ) (Set.Icc (3/16) (U : ℝ))ᶜ = 0 := by
    intro R I a U hR hn0
    refine ⟨inferInstance, ?_⟩
    unfold FI.repoMu
    rw [dite_eq_left_of_eq_true (eq_true ⟨hR, hn0⟩)]
    exact mem_ae_iff.mp
      (Erdos287.ClassicalDI.Selberg.bandCoefficientVector_surface_selberg_support hR (U : ℝ) I a hn0)
  refine ⟨fun R n U hR hn => ?_, fun R s J β U hR _ hs => ?_⟩
  · exact key R {n} FI.one U hR (fun m hm => (Finset.mem_singleton.mp hm) ▸ hn)
  · exact key R (jIdx s J) _ U hR (jIdx_ne_zero hs J)

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainBridgeLevel.lean (this project)
section
namespace BlueMod.FI.LevelBridge

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

def cosetKey (R L : ℕ) (g : SL(2, ℤ)) : ℕ × ℕ :=
  (Int.gcd (g 1 0 / R) L,
    ((g 0 0 * Int.gcdA (g 1 0 / R / (Int.gcd (g 1 0 / R) L : ℤ))
        ((L / Int.gcd (g 1 0 / R) L : ℕ) : ℤ)) %
      ((L / Int.gcd (g 1 0 / R) L : ℕ) : ℤ)).toNat)

def keyTarget (L : ℕ) : Finset (ℕ × ℕ) :=
  L.divisors.biUnion (fun G => (Finset.range (L / G)).image (fun r => (G, r)))

lemma keyTarget_card_le (L : ℕ) : (keyTarget L).card ≤ ∑ G ∈ L.divisors, L / G := by
  unfold keyTarget
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun G _ => ?_)
  exact Finset.card_image_le.trans (Finset.card_range _).le

lemma toNat_emod_lt (a : ℤ) {n : ℕ} (hn : 0 < n) : (a % (n : ℤ)).toNat < n := by
  have h0 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
  have h1 := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast hn)
  omega

lemma cosetKey_mem (R L : ℕ) (hL : 0 < L) (g : SL(2, ℤ)) : cosetKey R L g ∈ keyTarget L := by
  unfold keyTarget cosetKey
  have hG : 0 < Int.gcd (g 1 0 / R) L :=
    Int.gcd_pos_of_ne_zero_right _ (show (L : ℤ) ≠ 0 by exact_mod_cast hL.ne')
  have hGL : Int.gcd (g 1 0 / R) L ∣ L :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (g 1 0 / R) L)
  have hn : 0 < L / Int.gcd (g 1 0 / R) L := Nat.div_pos (Nat.le_of_dvd hL hGL) hG
  rw [Finset.mem_biUnion]
  exact ⟨_, Nat.mem_divisors.mpr ⟨hGL, hL.ne'⟩,
    Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (toNat_emod_lt _ hn), rfl⟩⟩

lemma sl2_inv_mul_entry (g₁ g₂ : SL(2, ℤ)) :
    (g₁⁻¹ * g₂) 1 0 = g₁ 0 0 * g₂ 1 0 - g₁ 1 0 * g₂ 0 0 := by
  rw [coe_mul, SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma cosetKey_inj {R L : ℕ} (hR : 0 < R) (hL : 0 < L) {g₁ g₂ : SL(2, ℤ)}
    (h₁ : g₁ ∈ Gamma0 R) (h₂ : g₂ ∈ Gamma0 R) (he : cosetKey R L g₁ = cosetKey R L g₂) :
    g₁⁻¹ * g₂ ∈ Gamma0 (R * L) := by
  have hd₁ : (R : ℤ) ∣ g₁ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ R).mp h₁
  have hd₂ : (R : ℤ) ∣ g₂ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ R).mp h₂
  unfold cosetKey at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨hG, hr⟩ := he
  set c₁ : ℤ := g₁ 1 0 / R with hc₁def
  set c₂ : ℤ := g₂ 1 0 / R with hc₂def
  have hc₁ : g₁ 1 0 = R * c₁ := (Int.mul_ediv_cancel' hd₁).symm
  have hc₂ : g₂ 1 0 = R * c₂ := (Int.mul_ediv_cancel' hd₂).symm
  set G : ℕ := Int.gcd c₁ L with hGdef
  rw [← hG] at hr
  have hGpos : 0 < G := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hL.ne')
  have hGL : G ∣ L := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right c₁ L)
  set n : ℕ := L / G with hndef
  have hnpos : 0 < n := Nat.div_pos (Nat.le_of_dvd hL hGL) hGpos
  have hLn : L = G * n := (Nat.mul_div_cancel' hGL).symm
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hnpos
  have hGc₁ : (G : ℤ) ∣ c₁ := Int.gcd_dvd_left c₁ L
  have hGc₂ : (G : ℤ) ∣ c₂ := by rw [hG]; exact Int.gcd_dvd_left c₂ L
  set w₁ : ℤ := c₁ / G with hw₁def
  set w₂ : ℤ := c₂ / G with hw₂def
  have hcw₁ : c₁ = G * w₁ := (Int.mul_ediv_cancel' hGc₁).symm
  have hcw₂ : c₂ = G * w₂ := (Int.mul_ediv_cancel' hGc₂).symm
  have hnG : ((n : ℕ) : ℤ) = (L : ℤ) / (G : ℤ) := Int.natCast_div L G
  have hcop₁ : Int.gcd w₁ n = 1 := by
    rw [hnG]; exact Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_right c₁ (show (L : ℤ) ≠ 0 by exact_mod_cast hL.ne'))
  have hcop₂ : Int.gcd w₂ n = 1 := by
    rw [hnG]
    show (c₂ / (G : ℤ)).gcd ((L : ℤ) / (G : ℤ)) = 1
    rw [hG]
    exact Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_right c₂ (show (L : ℤ) ≠ 0 by exact_mod_cast hL.ne'))

  have hb₁ := Int.gcd_eq_gcd_ab w₁ n
  have hb₂ := Int.gcd_eq_gcd_ab w₂ n
  rw [hcop₁] at hb₁
  rw [hcop₂] at hb₂
  have hz₁ : ((w₁ : ℤ) : ZMod n) * ((Int.gcdA w₁ n : ℤ) : ZMod n) = 1 := by
    have := congrArg (fun t : ℤ => (t : ZMod n)) hb₁
    push_cast at this
    rw [ZMod.natCast_self] at this
    simpa using this.symm
  have hz₂ : ((w₂ : ℤ) : ZMod n) * ((Int.gcdA w₂ n : ℤ) : ZMod n) = 1 := by
    have := congrArg (fun t : ℤ => (t : ZMod n)) hb₂
    push_cast at this
    rw [ZMod.natCast_self] at this
    simpa using this.symm
  have hmod : ((g₁ 0 0 * Int.gcdA w₁ n : ℤ) : ZMod n) = ((g₂ 0 0 * Int.gcdA w₂ n : ℤ) : ZMod n) := by
    have e₁ := Int.emod_nonneg (g₁ 0 0 * Int.gcdA w₁ n) hn'.ne'
    have e₂ := Int.emod_nonneg (g₂ 0 0 * Int.gcdA w₂ n) hn'.ne'
    have hr' : (g₁ 0 0 * Int.gcdA w₁ n) % (n : ℤ) = (g₂ 0 0 * Int.gcdA w₂ n) % (n : ℤ) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hr
      simp only [Int.toNat_of_nonneg e₁, Int.toNat_of_nonneg e₂] at this
      exact this
    exact (ZMod.intCast_eq_intCast_iff' _ _ n).mpr hr'
  have hkey : ((g₁ 0 0 * w₂ - g₂ 0 0 * w₁ : ℤ) : ZMod n) = 0 := by
    push_cast at hmod ⊢
    linear_combination (-(g₁ 0 0 : ZMod n) * (w₂ : ZMod n)) * hz₁ +
      ((g₂ 0 0 : ZMod n) * (w₁ : ZMod n)) * hz₂ + ((w₁ : ZMod n) * (w₂ : ZMod n)) * hmod
  have hdvd : (n : ℤ) ∣ g₁ 0 0 * w₂ - g₂ 0 0 * w₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hkey
  rw [Gamma0_mem, sl2_inv_mul_entry, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he : g₁ 0 0 * g₂ 1 0 - g₁ 1 0 * g₂ 0 0 = ((R : ℤ) * G) * (g₁ 0 0 * w₂ - g₂ 0 0 * w₁) := by
    rw [hc₁, hc₂, hcw₁, hcw₂]; ring
  rw [he, hLn]
  push_cast
  rw [show (R : ℤ) * ((G : ℤ) * n) = ((R : ℤ) * G) * n by ring]
  exact mul_dvd_mul_left _ hdvd

open Erdos287.TauCetiPort.Hecke in
theorem levelIndex_card_le_sigma {R L : ℕ} (hR : 0 < R) (hL : 0 < L) :
    Nat.card (LevelIndex R L) ≤ ∑ G ∈ L.divisors, L / G := by
  let f : LevelIndex R L → keyTarget L := fun q =>
    ⟨cosetKey R L (q.out : SL(2, ℤ)), cosetKey_mem R L hL _⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    have hk : cosetKey R L (q₁.out : SL(2, ℤ)) = cosetKey R L (q₂.out : SL(2, ℤ)) :=
      congrArg Subtype.val hq
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    simpa using cosetKey_inj hR hL q₁.out.property q₂.out.property hk
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard] at h
  exact h.trans (keyTarget_card_le L)

lemma sigma_le_degB {L : ℕ} (hL : 0 < L) :
    ((∑ G ∈ L.divisors, L / G : ℕ) : ℝ) ≤ Sieve.degB L := by
  have hcast : ((∑ G ∈ L.divisors, L / G : ℕ) : ℝ) = (L : ℝ) * ∑ G ∈ L.divisors, (1 / (G : ℝ)) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G hG
    have hGL := Nat.dvd_of_mem_divisors hG
    have hG0 : (G : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hG).ne'
    rw [Nat.cast_div hGL hG0]
    ring
  rw [hcast, Sieve.degB]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
  have hsub : L.divisors ⊆ Finset.Icc 1 L := by
    intro G hG
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hG, Nat.divisor_le hG⟩
  calc ∑ G ∈ L.divisors, (1 / (G : ℝ)) ≤ ∑ G ∈ Finset.Icc 1 L, (1 / (G : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic L : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ 1 + Real.log L := harmonic_le_one_add_log L

open Erdos287.SpectralGap.Hecke Erdos287.TauCetiPort.Hecke in
theorem levelDegree_le_degB {R L : ℕ} (hR : 0 < R) (hL : 0 < L) :
    (levelDegree R (R * L) : ℝ) ≤ Sieve.degB L := by
  have h : levelDegree R (R * L) = Nat.card (LevelIndex R L) := (levelIndex_card R L).symm
  rw [h]
  exact (Nat.cast_le.mpr (levelIndex_card_le_sigma hR hL)).trans (sigma_le_degB hL)

section Hol

open Erdos287 Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare MeasureTheory
open Erdos287.MaassPoincare UpperHalfPlane
open scoped ComplexConjugate

lemma gamma0GL_mono {N M : ℕ} (hNM : N ∣ M) :
    (CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rintro x ⟨γ, hγ, rfl⟩
  exact ⟨γ, Erdos287.SpectralGap.Hecke.gamma0_level_mono hNM hγ, rfl⟩

def levelForm {N M k : ℕ} (hNM : N ∣ M) (f : Forms N k) : Forms M k :=
  CuspForm.restrict (gamma0GL_mono hNM) f

lemma peterssonVector_levelForm_inner {N M k : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (f g : Forms N k) :
    Inner.inner ℂ (peterssonVector (levelForm hNM f)) (peterssonVector (levelForm hNM g)) =
      (Erdos287.SpectralGap.Hecke.levelDegree N M : ℂ) *
        Inner.inner ℂ (peterssonVector f) (peterssonVector g) := by
  letI := Fintype.ofFinite (Erdos287.TauCetiPort.Hecke.EffectiveLevelIndex N M)
  rw [peterssonVector_inner, peterssonVector_inner]
  have hint : IntegrableOn (fun z => petersson (k : ℤ) f g z) (congruenceDomain M) := by
    have h := L2.integrable_inner (𝕜 := ℂ) (peterssonVector (levelForm hNM f))
      (peterssonVector (levelForm hNM g))
    refine h.congr ?_
    filter_upwards [peterssonVector_ae (levelForm hNM f), peterssonVector_ae (levelForm hNM g)]
      with z hf hg
    rw [hf, hg, weighted_inner]
    rfl
  change (∫ z in congruenceDomain M, petersson (k : ℤ) f g z) = _
  rw [Erdos287.TauCetiPort.Hecke.integral_relative_trace hNM _ hint (fun h z =>
    petersson_invariant f g
      ⟨h.val, Erdos287.SpectralGap.Hecke.effectiveGamma0_level_mono hNM h.property⟩ z)]
  have ht (q : Erdos287.TauCetiPort.Hecke.EffectiveLevelIndex N M) (z : UpperHalfPlane) :
      petersson (k : ℤ) f g ((q.out : effectiveModular)⁻¹ • z) = petersson (k : ℤ) f g z :=
    petersson_invariant f g q.out⁻¹ z
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Erdos287.SpectralGap.Hecke.levelDegree, Nat.card_eq_fintype_card]

lemma spectralCoefficient_add {N k : ℕ} (f g : Forms N k) (n : ℕ) :
    spectralCoefficient (f + g) n = spectralCoefficient f n + spectralCoefficient g n := by
  unfold spectralCoefficient
  rw [qCoefficient_add, add_div]

lemma spectralCoefficient_smul {N k : ℕ} (c : ℂ) (f : Forms N k) (n : ℕ) :
    spectralCoefficient (c • f) n = c * spectralCoefficient f n := by
  unfold spectralCoefficient
  rw [qCoefficient_smul, mul_div_assoc]

noncomputable def coefLinear (N k : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) : Forms N k →ₗ[ℂ] ℂ where
  toFun f := ∑ n ∈ I, a n * spectralCoefficient f n.toNat
  map_add' f g := by
    simp only [spectralCoefficient_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [spectralCoefficient_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring

lemma coefLinear_levelForm {N M k : ℕ} (hNM : N ∣ M) (I : Finset ℤ) (a : ℤ → ℂ) (f : Forms N k) :
    coefLinear M k I a (levelForm hNM f) = coefLinear N k I a f := rfl

lemma spectralCoefficient_bound {N m : ℕ} [NeZero N] (hN : 0 < N) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Forms N (m + 2),
      ‖spectralCoefficient f n‖ ≤ C * ‖peterssonVector f‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, le_rfl, fun f => ?_⟩
    have hz : (4 * Real.pi * ((0 : ℕ) : ℝ)) ^ (((m + 2 - 1 : ℕ) : ℝ) / 2) = 0 := by
      rw [Nat.cast_zero, mul_zero]
      apply Real.zero_rpow
      have : (0 : ℝ) < ((m + 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 2 - 1)
      positivity
    simp only [spectralCoefficient, hz, Complex.ofReal_zero, div_zero, norm_zero, zero_mul, le_refl]
  · have hP : (0 : ℝ) < n := by exact_mod_cast hn
    set K : ℝ := 400 * (1 + (n : ℝ) / N) / m.factorial with hK
    have hfact : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hK0 : 0 ≤ K := by positivity
    refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun f => ?_⟩
    have hb := coefficientMass_fixed_bound hN f {n} hP (by simp [hn]) (by simp; linarith)
    have hmass : coefficientMass f {n} = ‖spectralCoefficient f n‖ ^ 2 := by
      rw [coefficientMass, Finset.sum_singleton, spectralCoefficient_eq_normalizedCoefficient,
        normalizedCoefficient_norm_sq f hn]
    rw [hmass] at hb
    have hsq : ‖spectralCoefficient f n‖ ^ 2 ≤ (Real.sqrt K * ‖peterssonVector f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK0, hK, div_mul_eq_mul_div, le_div_iff₀ hfact]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      two_ne_zero).mp hsq

lemma coefLinear_bound {N m : ℕ} [NeZero N] (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Forms N (m + 2),
      ‖coefLinear N (m + 2) I a f‖ ≤ C * ‖peterssonVector f‖ := by
  choose C hC0 hC using fun n : ℕ => spectralCoefficient_bound (m := m) hN n
  refine ⟨∑ n ∈ I, ‖a n‖ * C n.toNat, Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (hC0 _), fun f => ?_⟩
  change ‖∑ n ∈ I, a n * spectralCoefficient f n.toNat‖ ≤ _
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n.toNat f) (norm_nonneg _)

lemma coefLinear_conj_sum {N k : ℕ} [NeZero N] (Λ : Forms N k →ₗ[ℂ] ℂ) {ι : Type*}
    (g : ι → Forms N k) (horth : Orthonormal ℂ (fun i => peterssonVector (g i))) (J : Finset ι) :
    Λ (∑ i ∈ J, conj (Λ (g i)) • g i) = ((∑ i ∈ J, ‖Λ (g i)‖ ^ 2 : ℝ) : ℂ) ∧
      ‖peterssonVector (∑ i ∈ J, conj (Λ (g i)) • g i)‖ ^ 2 = ∑ i ∈ J, ‖Λ (g i)‖ ^ 2 := by
  constructor
  · rw [map_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, Complex.conj_mul']
  · rw [peterssonLinear_norm_sum_sq g horth J]
    simp only [RCLike.norm_conj]

lemma sq_le_sq_of_sq_le_mul {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : t ^ 2 ≤ C * t) :
    t ^ 2 ≤ C ^ 2 := by
  nlinarith

lemma orthonormal_coef_sum_le {N k : ℕ} [NeZero N] (Λ : Forms N k →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖peterssonVector f‖) {ι : Type*}
    (g : ι → Forms N k) (horth : Orthonormal ℂ (fun i => peterssonVector (g i))) (J : Finset ι) :
    ∑ i ∈ J, ‖Λ (g i)‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨h1, h2⟩ := coefLinear_conj_sum Λ g horth J
  set S := ∑ i ∈ J, ‖Λ (g i)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := hΛ (∑ i ∈ J, conj (Λ (g i)) • g i)
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at hb
  have hn : ‖peterssonVector (∑ i ∈ J, conj (Λ (g i)) • g i)‖ = Real.sqrt S := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [hn] at hb
  have ht := Real.sq_sqrt hS
  have := sq_le_sq_of_sq_le_mul (Real.sqrt_nonneg S) hC (by rw [ht]; exact hb)
  rwa [ht] at this

lemma orthonormal_coef_sum_le_basis {N k : ℕ} [NeZero N] (Λ : Forms N k →ₗ[ℂ] ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖peterssonVector f‖) (B : NativeSpectralBasis N k)
    {ι : Type*} (g : ι → Forms N k) (horth : Orthonormal ℂ (fun i => peterssonVector (g i)))
    (J : Finset ι) :
    ∑ i ∈ J, ‖Λ (g i)‖ ^ 2 ≤ ∑' j, ‖Λ (B.forms j)‖ ^ 2 := by
  have hsum : Summable (fun j => ‖Λ (B.forms j)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _)
      (fun s => orthonormal_coef_sum_le Λ hC hΛ B.forms B.orthonormal s)
  set T := ∑' j, ‖Λ (B.forms j)‖ ^ 2
  have hT : 0 ≤ T := tsum_nonneg fun _ => sq_nonneg _
  obtain ⟨h1, h2⟩ := coefLinear_conj_sum Λ g horth J
  set S := ∑ i ∈ J, ‖Λ (g i)‖ ^ 2
  set F := ∑ i ∈ J, conj (Λ (g i)) • g i
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let x : nAtivePeterssonClosure N k := nAtiveClosureVector F
  have hxnorm : ‖x‖ = ‖peterssonVector F‖ := rfl
  have hx : Filter.Tendsto (fun s : Finset B.index => ∑ j ∈ s, B.basis.repr x j • B.basis j)
      Filter.atTop (nhds x) := B.basis.hasSum_repr x
  have hx' : Filter.Tendsto
      (fun s : Finset B.index => ∑ j ∈ s, B.basis.repr x j • peterssonVector (B.forms j))
      Filter.atTop (nhds (peterssonVector F)) := by
    have h := (continuous_subtype_val.tendsto x).comp hx
    refine h.congr (fun s => ?_)
    simp only [Function.comp_apply, Submodule.coe_sum, Submodule.coe_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← B.vectors_eq j]
    rfl

  have hmain : ∀ ε > 0, S ≤ Real.sqrt (S * T) + C * ε := by
    intro ε hε
    obtain ⟨s0, hs0⟩ := (hx'.eventually (Metric.ball_mem_nhds _ hε)).exists
    let P : Forms N k := ∑ j ∈ s0, B.basis.repr x j • B.forms j
    have hPv : peterssonVector P = ∑ j ∈ s0, B.basis.repr x j • peterssonVector (B.forms j) := by
      change peterssonLinear P = _
      simp only [P, map_sum, map_smul]
      rfl
    have hdiff : ‖peterssonVector (F - P)‖ < ε := by
      have : peterssonVector (F - P) = peterssonVector F - peterssonVector P := by
        change peterssonLinear (F - P) = peterssonLinear F - peterssonLinear P
        exact map_sub _ _ _
      rw [this, hPv, norm_sub_rev, ← dist_eq_norm]
      exact hs0
    have hΛP : ‖Λ P‖ ^ 2 ≤ S * T := by
      have hP : Λ P = ∑ j ∈ s0, B.basis.repr x j * Λ (B.forms j) := by
        simp only [P, map_sum, map_smul, smul_eq_mul]
      rw [hP]
      refine (norm_sum_mul_sq_le s0 _ _).trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS)
      · have hb := B.basis.orthonormal.sum_inner_products_le (s := s0) x
        simp only [HilbertBasis.repr_apply_apply]
        rw [← h2, ← hxnorm]
        exact hb
      · exact hsum.sum_le_tsum s0 (fun _ _ => sq_nonneg _)
    have hsplit : Λ F = Λ (F - P) + Λ P := by rw [map_sub]; ring
    have hSF : S = ‖Λ F‖ := by
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
    have hP' : ‖Λ P‖ ≤ Real.sqrt (S * T) := Real.le_sqrt_of_sq_le hΛP
    calc S = ‖Λ F‖ := hSF
      _ ≤ ‖Λ (F - P)‖ + ‖Λ P‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ C * ε + Real.sqrt (S * T) := add_le_add
          ((hΛ _).trans (mul_le_mul_of_nonneg_left hdiff.le hC)) hP'
      _ = Real.sqrt (S * T) + C * ε := add_comm _ _
  have hST : S ≤ Real.sqrt (S * T) := by
    apply le_of_forall_pos_lt_add
    intro δ hδ
    have hε : 0 < δ / (2 * (C + 1)) := by positivity
    have := hmain _ hε
    have hCε : C * (δ / (2 * (C + 1))) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsq : S ^ 2 ≤ S * T := by
    have := pow_le_pow_left₀ hS hST 2
    rwa [Real.sq_sqrt (mul_nonneg hS hT)] at this
  rcases hS.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; exact hT

theorem coef_tsum_level_le {R L m : ℕ} (hR : 0 < R) (hL : 0 < L) (I : Finset ℤ) (a : ℤ → ℂ) :
    haveI : NeZero R := ⟨hR.ne'⟩
    haveI : NeZero (R * L) := ⟨(Nat.mul_pos hR hL).ne'⟩
    ∑' i : (nAtiveSpectralBasis R (m + 2)).index,
        ‖coefLinear R (m + 2) I a ((nAtiveSpectralBasis R (m + 2)).forms i)‖ ^ 2 ≤
      (Erdos287.SpectralGap.Hecke.levelDegree R (R * L) : ℝ) *
        ∑' j : (nAtiveSpectralBasis (R * L) (m + 2)).index,
          ‖coefLinear (R * L) (m + 2) I a ((nAtiveSpectralBasis (R * L) (m + 2)).forms j)‖ ^ 2 := by
  classical
  haveI : NeZero R := ⟨hR.ne'⟩
  haveI : NeZero (R * L) := ⟨(Nat.mul_pos hR hL).ne'⟩
  set M := R * L
  have hNM : R ∣ M := dvd_mul_right R L
  set d : ℕ := Erdos287.SpectralGap.Hecke.levelDegree R M
  have hd : 0 < d := Erdos287.SpectralGap.Hecke.levelDegree_pos R M (Nat.mul_pos hR hL)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set BN := nAtiveSpectralBasis R (m + 2)
  set BM := nAtiveSpectralBasis M (m + 2)
  set s : ℝ := (Real.sqrt d)⁻¹
  have hss : s * s * d = 1 := by
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt hdR.le, inv_mul_cancel₀ hdR.ne']
  let g : BN.index → Forms M (m + 2) := fun i => (s : ℂ) • levelForm hNM (BN.forms i)
  have horth : Orthonormal ℂ (fun i => peterssonVector (g i)) := by
    have hB := BN.orthonormal
    rw [orthonormal_iff_ite] at hB ⊢
    intro i j
    simp only [g, peterssonVector_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [peterssonVector_levelForm_inner hNM, hB i j]
    split_ifs
    · rw [mul_one, ← mul_assoc]
      exact_mod_cast hss
    · simp
  obtain ⟨C, hC0, hC⟩ := coefLinear_bound (m := m) (show 0 < M from Nat.mul_pos hR hL) I a
  have hpt (i : BN.index) : ‖coefLinear R (m + 2) I a (BN.forms i)‖ ^ 2 =
      (d : ℝ) * ‖coefLinear M (m + 2) I a (g i)‖ ^ 2 := by
    simp only [g, map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, coefLinear_levelForm]
    rw [← mul_assoc, show (d : ℝ) * s ^ 2 = s * s * d by ring, hss, one_mul]
  simp_rw [hpt]
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ hdR.le
  exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
    (fun J => orthonormal_coef_sum_le_basis _ hC0 hC BM g horth J)

end Hol

section MaassAbstract

open Erdos287.SpectralResolution MeasureTheory
open scoped NNReal ENNReal

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

lemma aeval_intertwine (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) (S : H₁ →L[ℂ] H₂)
    (hS : ∀ x, B (S x) = S (A x)) (p : Polynomial ℝ) :
    ∀ x, (Polynomial.aeval B p) (S x) = S ((Polynomial.aeval A p) x) := by
  refine Polynomial.induction_on p (fun c x => ?_) (fun p q hp hq x => ?_) (fun n c h x => ?_)
  · simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    exact (S.map_smul_of_tower c x).symm
  · simp only [map_add, ContinuousLinearMap.add_apply, hp, hq]
  · have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [e, map_mul (Polynomial.aeval B), map_mul (Polynomial.aeval A), Polynomial.aeval_X,
      Polynomial.aeval_X, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hS, h]

lemma cfc_intertwine (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (S : H₁ →L[ℂ] H₂) (hS : ∀ x, B (S x) = S (A x)) {a b : ℝ}
    (hAs : spectrum ℝ A ⊆ Set.Icc a b) (hBs : spectrum ℝ B ⊆ Set.Icc a b)
    (f : ℝ → ℝ) (hf : Continuous f) (x : H₁) :
    cfc f B (S x) = S (cfc f A x) := by
  apply eq_of_forall_dist_le
  intro ε hε
  set c := ‖S‖ * ‖x‖ with hc
  have hc0 : 0 ≤ c := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set δ := ε / (2 * (c + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf.continuousOn δ hδ0
  set g : ℝ → ℝ := fun t => f t - p.eval t with hg
  have hgc : Continuous g := hf.sub p.continuous
  have hsplitB : cfc f B = cfc (fun t => p.eval t) B + cfc g B := by
    rw [← cfc_add (a := B) (fun t => p.eval t) g p.continuous.continuousOn hgc.continuousOn]
    congr 1
    funext t
    simp [hg]
  have hsplitA : cfc f A = cfc (fun t => p.eval t) A + cfc g A := by
    rw [← cfc_add (a := A) (fun t => p.eval t) g p.continuous.continuousOn hgc.continuousOn]
    congr 1
    funext t
    simp [hg]
  have hgB : ‖cfc g B‖ ≤ δ := by
    apply norm_cfc_le hδ0.le
    intro t ht
    have := hp t (hBs ht)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact this.le
  have hgA : ‖cfc g A‖ ≤ δ := by
    apply norm_cfc_le hδ0.le
    intro t ht
    have := hp t (hAs ht)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact this.le
  have hpoly := aeval_intertwine A B S hS p x
  rw [← cfc_polynomial p B, ← cfc_polynomial p A] at hpoly
  rw [hsplitB, hsplitA, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    map_add, dist_eq_norm, hpoly, add_sub_add_left_eq_sub]
  calc ‖cfc g B (S x) - S (cfc g A x)‖ ≤ ‖cfc g B (S x)‖ + ‖S (cfc g A x)‖ := norm_sub_le _ _
    _ ≤ δ * (‖S‖ * ‖x‖) + ‖S‖ * (δ * ‖x‖) := by
      apply add_le_add
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hgB (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hδ0.le)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgA (norm_nonneg _)))
          (norm_nonneg _))
    _ = 2 * δ * c := by rw [hc]; ring
    _ ≤ ε := by
      rw [hδ]
      have : 2 * (ε / (2 * (c + 1))) * c = ε * (c / (c + 1)) := by field_simp
      rw [this]
      have : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith

lemma inner_self_selfAdjoint_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (u : H) :
    Inner.inner ℂ (T u) u = (((Inner.inner ℂ (T u) u).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    exact hT.isSymmetric.im_inner_apply_self u

lemma sa_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) :
    Inner.inner ℂ (T x) y = Inner.inner ℂ x (T y) :=
  hT.isSymmetric x y

structure Similitude (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) (S : H₁ →L[ℂ] H₂) (d : ℕ) : Prop where
  hA : IsSelfAdjoint A
  hB : IsSelfAdjoint B
  intertwine : ∀ x, B (S x) = S (A x)
  inner_eq : ∀ u v, Inner.inner ℂ (S u) (S v) = (d : ℂ) * Inner.inner ℂ u v
  specA : spectrum ℝ A ⊆ Set.Icc 0 1
  specB : spectrum ℝ B ⊆ Set.Icc 0 1

variable {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂} {S : H₁ →L[ℂ] H₂} {d : ℕ}

theorem Similitude.realScalarMeasure_eq (hS : Similitude A B S d) (u : H₁) :
    realScalarMeasure B hS.hB (S u) = (d : ℝ≥0) • realScalarMeasure A hS.hA u := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_smul_nnreal_measure, integral_realScalarMeasure _ _ _ f f.continuous,
    integral_realScalarMeasure _ _ _ f f.continuous,
    cfc_intertwine A B hS.hA hS.hB S hS.intertwine hS.specA hS.specB f f.continuous u,
    hS.inner_eq]
  simp [Complex.mul_re, NNReal.smul_def]

theorem Similitude.borel_quadratic (hS : Similitude A B S d) (G : BoundedBorelFunction ℝ) (u : H₁) :
    Inner.inner ℂ (realBoundedBorelCalculus B hS.hB G (S u)) (S u) =
      (d : ℂ) * Inner.inner ℂ (realBoundedBorelCalculus A hS.hA G u) u := by
  have hsaB : IsSelfAdjoint (realBoundedBorelCalculus B hS.hB G) :=
    boundedBorelCalculus_isSelfAdjoint _ _ _
  have hsaA : IsSelfAdjoint (realBoundedBorelCalculus A hS.hA G) :=
    boundedBorelCalculus_isSelfAdjoint _ _ _
  rw [inner_self_selfAdjoint_real hsaB, inner_self_selfAdjoint_real hsaA]
  have hreB : (Inner.inner ℂ (realBoundedBorelCalculus B hS.hB G (S u)) (S u)).re =
      ∫ t, G t ∂realScalarMeasure B hS.hB (S u) := by
    rw [← realBoundedBorelCalculus_re_inner B hS.hB G (S u), ← inner_conj_symm, Complex.conj_re]
  have hreA : (Inner.inner ℂ (realBoundedBorelCalculus A hS.hA G u) u).re =
      ∫ t, G t ∂realScalarMeasure A hS.hA u := by
    rw [← realBoundedBorelCalculus_re_inner A hS.hA G u, ← inner_conj_symm, Complex.conj_re]
  rw [hreB, hreA, hS.realScalarMeasure_eq u, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]

theorem Similitude.borel_pairing (hS : Similitude A B S d) (G : BoundedBorelFunction ℝ) (u v : H₁) :
    Inner.inner ℂ (realBoundedBorelCalculus B hS.hB G (S u)) (S v) =
      (d : ℂ) * Inner.inner ℂ (realBoundedBorelCalculus A hS.hA G u) v := by
  set FB := realBoundedBorelCalculus B hS.hB G
  set FA := realBoundedBorelCalculus A hS.hA G
  let T : H₁ →L[ℂ] H₁ := S.adjoint ∘L FB ∘L S - (d : ℂ) • FA
  have hT : (T : H₁ →ₗ[ℂ] H₁) = 0 := by
    apply (inner_map_self_eq_zero _).mp
    intro x
    change Inner.inner ℂ (T x) x = 0
    simp only [T, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, inner_sub_left, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, Complex.conj_natCast]
    rw [hS.borel_quadratic G x, sub_self]
  have hTu : T u = 0 := by
    have := congrArg (fun A : H₁ →ₗ[ℂ] H₁ => A u) hT
    simpa using this
  simp only [T, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, sub_eq_zero] at hTu
  calc Inner.inner ℂ (FB (S u)) (S v) = Inner.inner ℂ (S.adjoint (FB (S u))) v :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := by rw [hTu, inner_smul_left, Complex.conj_natCast]

lemma realBoundedBorelCalculus_mul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (G : BoundedBorelFunction ℝ) (w : H) :
    realBoundedBorelCalculus R hR (G.mul G) w =
      realBoundedBorelCalculus R hR G (realBoundedBorelCalculus R hR G w) := by
  have h1 : realBoundedBorelCalculus R hR (G.mul G) =
      boundedBorelCalculus R hR ((G.restrictSpectrum R).mul (G.restrictSpectrum R)) :=
    boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
  rw [h1, boundedBorelCalculus_mul]
  rfl

theorem Similitude.borel_intertwine (hS : Similitude A B S d) (G : BoundedBorelFunction ℝ) (u : H₁) :
    realBoundedBorelCalculus B hS.hB G (S u) = S (realBoundedBorelCalculus A hS.hA G u) := by
  set FB := realBoundedBorelCalculus B hS.hB G
  set FA := realBoundedBorelCalculus A hS.hA G
  have hsaB : IsSelfAdjoint FB := boundedBorelCalculus_isSelfAdjoint _ _ _
  have hsaA : IsSelfAdjoint FA := boundedBorelCalculus_isSelfAdjoint _ _ _
  have h1 : Inner.inner ℂ (FB (S u)) (FB (S u)) = (d : ℂ) * Inner.inner ℂ (FA u) (FA u) := by
    rw [← sa_inner hsaB (FB (S u)) (S u)]
    rw [← realBoundedBorelCalculus_mul_self B hS.hB G (S u), hS.borel_pairing (G.mul G) u u,
      realBoundedBorelCalculus_mul_self A hS.hA G u, sa_inner hsaA (FA u) u]
  have h2 : Inner.inner ℂ (FB (S u)) (S (FA u)) = (d : ℂ) * Inner.inner ℂ (FA u) (FA u) :=
    hS.borel_pairing G u (FA u)
  have h3 : Inner.inner ℂ (S (FA u)) (FB (S u)) = (d : ℂ) * Inner.inner ℂ (FA u) (FA u) := by
    rw [← sa_inner hsaB (S (FA u)) (S u), hS.borel_pairing G (FA u) u, sa_inner hsaA (FA u) u]
  have h4 : Inner.inner ℂ (S (FA u)) (S (FA u)) = (d : ℂ) * Inner.inner ℂ (FA u) (FA u) :=
    hS.inner_eq _ _
  have hz : Inner.inner ℂ (FB (S u) - S (FA u)) (FB (S u) - S (FA u)) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem Similitude.borel_intertwine_adjoint (hS : Similitude A B S d) (G : BoundedBorelFunction ℝ)
    (w : H₂) :
    S.adjoint (realBoundedBorelCalculus B hS.hB G w) =
      realBoundedBorelCalculus A hS.hA G (S.adjoint w) := by
  have hsaB : IsSelfAdjoint (realBoundedBorelCalculus B hS.hB G) :=
    boundedBorelCalculus_isSelfAdjoint _ _ _
  have hsaA : IsSelfAdjoint (realBoundedBorelCalculus A hS.hA G) :=
    boundedBorelCalculus_isSelfAdjoint _ _ _
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, ← sa_inner hsaB (S v) w, hS.borel_intertwine G v,
    ← ContinuousLinearMap.adjoint_inner_right, sa_inner hsaA v (S.adjoint w)]

noncomputable def globalComp (Gm : BoundedBorelFunction ℝ) (F : C(ℝ, ℝ)) : BoundedBorelFunction ℝ where
  toFun t := F (Gm t)
  measurable := F.continuous.measurable.comp Gm.measurable
  bound := ‖F.restrict (Set.Icc (-(Gm.bound : ℝ)) (Gm.bound : ℝ))‖₊
  norm_le t := by
    have hh := Gm.norm_le t
    rw [Real.norm_eq_abs] at hh
    exact (F.restrict (Set.Icc (-(Gm.bound : ℝ)) (Gm.bound : ℝ))).norm_coe_le_norm
      ⟨Gm t, abs_le.mp hh⟩

lemma cfc_borel_eq_globalComp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (Gm : BoundedBorelFunction ℝ)
    (F : C(ℝ, ℝ)) :
    cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR (Gm.restrictSpectrum R))
      (F.restrict (spectrum ℝ (boundedBorelCalculus R hR (Gm.restrictSpectrum R)))) =
      realBoundedBorelCalculus R hR (globalComp Gm F) := by
  rw [Erdos287.KuznetsovRadial.cfc_global_borel]
  exact boundedBorelCalculus_congr _ _ _ _ (fun _ => rfl)

theorem Similitude.cfc_borel_adjoint (hS : Similitude A B S d) (Gm : BoundedBorelFunction ℝ)
    (F : C(ℝ, ℝ)) (w : H₂) :
    S.adjoint (cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint B hS.hB (Gm.restrictSpectrum B))
      (F.restrict (spectrum ℝ (boundedBorelCalculus B hS.hB (Gm.restrictSpectrum B)))) w) =
    cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint A hS.hA (Gm.restrictSpectrum A))
      (F.restrict (spectrum ℝ (boundedBorelCalculus A hS.hA (Gm.restrictSpectrum A)))) (S.adjoint w) := by
  rw [cfc_borel_eq_globalComp, cfc_borel_eq_globalComp]
  exact hS.borel_intertwine_adjoint _ w

theorem Similitude.radialCoefficient_adjoint (hS : Similitude A B S d) (Gm : BoundedBorelFunction ℝ)
    {a : ℝ} (ha : 0 < a) (u v : H₂) :
    S.adjoint (Erdos287.KuznetsovRadial.radialCoefficient
      (boundedBorelCalculus B hS.hB (Gm.restrictSpectrum B))
      (boundedBorelCalculus_isSelfAdjoint B hS.hB (Gm.restrictSpectrum B)) a ha u v) =
    Erdos287.KuznetsovRadial.radialCoefficient
      (boundedBorelCalculus A hS.hA (Gm.restrictSpectrum A))
      (boundedBorelCalculus_isSelfAdjoint A hS.hA (Gm.restrictSpectrum A)) a ha
      (S.adjoint u) (S.adjoint v) := by
  rw [Erdos287.KuznetsovRadial.radialCoefficient_eq_global,
    Erdos287.KuznetsovRadial.radialCoefficient_eq_global, hS.cfc_borel_adjoint, map_add,
    hS.cfc_borel_adjoint, hS.cfc_borel_adjoint]

end MaassAbstract

section MaassLevel

open Erdos287.SpectralGap.Hecke Erdos287.SpectralResolution Erdos287.MaassPoincare MeasureTheory
open scoped NNReal ENNReal

lemma levelPullback_similitude {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    Similitude (surfaceResolvent hN) (surfaceResolvent hM) (levelPullback hNM hM)
      (levelDegree N M) where
  hA := surfaceResolvent_isSelfAdjoint hN
  hB := surfaceResolvent_isSelfAdjoint hM
  intertwine x := surfaceResolvent_levelPullback hN hM hNM x
  inner_eq u v := levelPullback_inner hNM hM u v
  specA := resolvent_spectrum_subset (surfaceEnergyEmbedding hN)
  specB := resolvent_spectrum_subset (surfaceEnergyEmbedding hM)

lemma surfaceSpectralProjection_eq_realBBC {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB =
      realBoundedBorelCalculus (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
        (BoundedBorelFunction.indicator (operatorParameter ⁻¹' B)
          (hB.preimage operatorParameter_measurable)) := by
  change spectralProjection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
      {r | operatorParameter (r : ℝ) ∈ B}
      (hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) = _
  rw [← boundedBorelCalculus_indicator]
  apply boundedBorelCalculus_congr
  intro t
  rfl

set_option maxHeartbeats 800000 in
lemma surfaceSpectralProjection_levelPullback_adjoint {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hNM : N ∣ M) (B : Set ℝ) (hB : MeasurableSet B) (w : Lp ℂ 2 (quotientArea M)) :
    surfaceSpectralProjection hN B hB ((levelPullback hNM hM).adjoint w) =
      (levelPullback hNM hM).adjoint (surfaceSpectralProjection hM B hB w) := by
  rw [surfaceSpectralProjection_eq_realBBC, surfaceSpectralProjection_eq_realBBC]
  exact ((levelPullback_similitude hN hM hNM).borel_intertwine_adjoint _ w).symm

lemma surfaceSpectralProjection_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hNM : N ∣ M) (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hM B hB (levelPullback hNM hM u) =
      levelPullback hNM hM (surfaceSpectralProjection hN B hB u) := by
  rw [surfaceSpectralProjection_eq_realBBC, surfaceSpectralProjection_eq_realBBC]
  exact (levelPullback_similitude hN hM hNM).borel_intertwine _ u

lemma surfaceSpectralMeasure_real_eq_norm_sq {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceSpectralMeasure hN u).real B = ‖surfaceSpectralProjection hN B hB u‖ ^ 2 := by
  have hP := surfaceSpectralProjection_isStarProjection hN B hB
  have h1 := surfaceSpectralProjection_inner hN B hB u
  have hidem : surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN B hB u) =
      surfaceSpectralProjection hN B hB u :=
    congrArg (fun T : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => T u)
      hP.isIdempotentElem.eq
  have h2 : Inner.inner ℂ u (surfaceSpectralProjection hN B hB u) =
      Inner.inner ℂ (surfaceSpectralProjection hN B hB u) (surfaceSpectralProjection hN B hB u) := by
    rw [sa_inner hP.isSelfAdjoint u (surfaceSpectralProjection hN B hB u), hidem]
  have h3 := congrArg Complex.re h1
  rw [Complex.ofReal_re, h2] at h3
  rw [← h3, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

lemma levelPullback_adjoint_norm_sq_le {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M)
    (w : Lp ℂ 2 (quotientArea M)) :
    ‖(levelPullback hNM hM).adjoint w‖ ^ 2 ≤ (levelDegree N M : ℝ) * ‖w‖ ^ 2 := by
  set ι := levelPullback hNM hM
  set x := ι.adjoint w
  have hx : ‖ι x‖ ^ 2 = (levelDegree N M : ℝ) * ‖x‖ ^ 2 := levelPullback_norm_sq_eq hNM hM x
  have h1 : ‖x‖ ^ 2 = (Inner.inner ℂ (ι x) w).re := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  have h2 : (Inner.inner ℂ (ι x) w).re ≤ ‖ι x‖ * ‖w‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hd0 : (0 : ℝ) ≤ levelDegree N M := Nat.cast_nonneg _
  have hιx : ‖ι x‖ = Real.sqrt (levelDegree N M) * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (ι x)), hx, Real.sqrt_mul hd0, Real.sqrt_sq (norm_nonneg x)]
  rw [hιx] at h2
  have hs := Real.sq_sqrt hd0
  have hxle : ‖x‖ ≤ Real.sqrt (levelDegree N M) * ‖w‖ := by
    rcases (norm_nonneg x).lt_or_eq with hpos | hzero
    · nlinarith [Real.sqrt_nonneg (levelDegree N M : ℝ), norm_nonneg w]
    · rw [← hzero]; positivity
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (levelDegree N M) * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxle 2
    _ = _ := by rw [mul_pow, hs]

set_option maxHeartbeats 800000 in

theorem surfaceSpectralMeasure_adjoint_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (w : Lp ℂ 2 (quotientArea M)) :
    surfaceSpectralMeasure hN ((levelPullback hNM hM).adjoint w) ≤
      ((levelDegree N M : ℝ≥0∞)) • surfaceSpectralMeasure hM w := by
  rw [Measure.le_iff]
  intro B hB
  have key : (surfaceSpectralMeasure hN ((levelPullback hNM hM).adjoint w)).real B ≤
      (levelDegree N M : ℝ) * (surfaceSpectralMeasure hM w).real B := by
    rw [surfaceSpectralMeasure_real_eq_norm_sq hN B hB, surfaceSpectralMeasure_real_eq_norm_sq hM B hB,
      surfaceSpectralProjection_levelPullback_adjoint hN hM hNM]
    exact levelPullback_adjoint_norm_sq_le hM hNM _
  rw [Measure.smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top (surfaceSpectralMeasure hM w) B),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal key

end MaassLevel

section MaassBand

open Erdos287.SpectralGap.Hecke Erdos287.SpectralResolution Erdos287.MaassPoincare MeasureTheory
open Erdos287.KuznetsovRadial Set Filter
open scoped NNReal ENNReal ComplexConjugate Topology ContDiff

lemma inner_poincare_eq_strip {K : ℕ} (hK : 0 < K) (u : Lp ℂ 2 (quotientArea K)) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Inner.inner ℂ u (poincareL2 hK n hφ hb hcut) =
      ∫ z in standardStrip, seed n φ z * conj (surfaceL2Lift u z) := by
  rw [Erdos287.SpectralProbe.surfaceL2_inner_poincare_eq_height,
    integral_standardStrip_eq_iterated
      (Erdos287.SpectralProbe.integrable_seed_times_surfaceL2Lift hK u n hφ hb hcut)]
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun y hy => (integral_seed_pairing_horizontal n φ (surfaceL2Lift u) hy).symm)

lemma inner_poincare_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Inner.inner ℂ (levelPullback hNM hM v) (poincareL2 hM n hφ hb hcut) =
      Inner.inner ℂ v (poincareL2 hN n hφ hb hcut) := by
  rw [inner_poincare_eq_strip hM, inner_poincare_eq_strip hN]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM v)] with z hz
  rw [hz]

theorem bandFourier_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) (T : ℝ)
    (n : ℤ) (u : Lp ℂ 2 (quotientArea N)) :
    ∀ y, 0 < y → bandFourier hM T n (levelPullback hNM hM u) y = bandFourier hN T n u y := by
  set c := bandFourier hM T n (levelPullback hNM hM u)
  set e := bandFourier hN T n u
  have hc : ContinuousOn c (Ioi 0) := (bandFourier_contDiff hM T n _).continuousOn
  have he : ContinuousOn e (Ioi 0) := (bandFourier_contDiff hN T n u).continuousOn
  let F : ℝ → ℂ := fun y => c y - e y
  have hFc : ContinuousOn F (Ioi 0) := hc.sub he
  have hrepM := bandFourier_rep hM T n (levelPullback hNM hM u)
  have hrepN := bandFourier_rep hN T n u
  have hE := surfaceSpectralProjection_levelPullback hN hM hNM (Icc 0 T) measurableSet_Icc u
  have hF : ∀ᵐ y, 0 < y → F y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hFc.locallyIntegrableOn measurableSet_Ioi)
    intro χ hχ hχc hχs
    by_cases hne : (tsupport χ).Nonempty
    · obtain ⟨l, hl, hmin⟩ := hχc.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨U, hU, hmax⟩ := hχc.exists_isMaxOn hne continuous_id.continuousOn
      have hl0 : 0 < l := hχs hl
      have hcut : ∀ y, χ y ≠ 0 → l ≤ y ∧ y ≤ U :=
        fun y hy => ⟨hmin (subset_tsupport χ hy), hmax (subset_tsupport χ hy)⟩
      have hic := integrable_positive_test_smul (hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hie := integrable_positive_test_smul (he.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hEq : (∫ y, χ y • F y) = (∫ y, χ y • c y) - ∫ y, χ y • e y := by
        rw [← integral_sub hic hie]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [F, smul_sub]
      rw [hEq, integral_test_fourier_rep hM _ n hrepM hχ.continuous hl0 hcut,
        integral_test_fourier_rep hN _ n hrepN hχ.continuous hl0 hcut, hE,
        inner_poincare_levelPullback hN hM hNM, sub_self]
    · have hχ0 : χ = 0 := by
        ext y
        by_contra hn
        exact hne ⟨y, subset_tsupport χ hn⟩
      simp only [hχ0, Pi.zero_apply, zero_smul, integral_zero]
  have hF' : F =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact hF
  have hz := Measure.eqOn_open_of_ae_eq hF' isOpen_Ioi hFc continuousOn_const
  intro y hy
  have hh := hz hy
  change c y - e y = 0 at hh
  exact sub_eq_zero.mp hh

theorem deriv_bandFourier_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) (T : ℝ)
    (n : ℤ) (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hM T n (levelPullback hNM hM u)) y = deriv (bandFourier hN T n u) y := by
  have he : bandFourier hM T n (levelPullback hNM hM u) =ᶠ[𝓝 y] bandFourier hN T n u := by
    filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hy)] with t ht
    exact bandFourier_levelPullback hN hM hNM T n u t (mem_Ioi.mp ht)
  exact he.deriv_eq

theorem bandRadialVector_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) (T : ℝ)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (levelPullback hNM hM).adjoint (bandRadialVector hM T n y) = bandRadialVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, bandRadialVector_inner hM T n hy,
    bandRadialVector_inner hN T n hy, bandFourier_levelPullback hN hM hNM T n u y hy]

theorem bandRadialDerivativeVector_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (T : ℝ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (levelPullback hNM hM).adjoint (bandRadialDerivativeVector hM T n y) =
      bandRadialDerivativeVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, bandRadialDerivativeVector_inner hM T n hy,
    bandRadialDerivativeVector_inner hN T n hy, deriv_bandFourier_levelPullback hN hM hNM T n u hy]

set_option maxHeartbeats 800000 in
theorem bandRadialCoefficient_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    (levelPullback hNM hM).adjoint (bandRadialCoefficient hM T n hn) =
      bandRadialCoefficient hN T n hn := by
  have hy := radialBaseHeight_pos (bandFourierFrequency_pos hn)
  have h := (levelPullback_similitude hN hM hNM).radialCoefficient_adjoint
    (surfaceParameterFunction (spectralBandMoment T)) (bandFourierFrequency_pos hn)
    (bandRadialVector hM T n (radialBaseHeight (bandFourierFrequency n)))
    (bandRadialDerivativeVector hM T n (radialBaseHeight (bandFourierFrequency n)))
  rw [bandRadialVector_levelPullback hN hM hNM T n hy,
    bandRadialDerivativeVector_levelPullback hN hM hNM T n hy] at h
  unfold bandRadialCoefficient bandLaplacian surfaceBorelCalculus realBoundedBorelCalculus
  exact h

theorem bandCoefficientVector_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    (levelPullback hNM hM).adjoint (Erdos287.SpectralProbe.bandCoefficientVector hM T I a hn0) =
      Erdos287.SpectralProbe.bandCoefficientVector hN T I a hn0 := by
  unfold Erdos287.SpectralProbe.bandCoefficientVector
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul, bandRadialCoefficient_levelPullback hN hM hNM T n]

end MaassBand

end BlueMod.FI.LevelBridge

namespace BlueMod.FI

open MeasureTheory Set Sieve

theorem bMaassLevelRaise : MaassLevelRaise specModel := by
  intro R L I a U hR hL
  change repoMu R I a U ≤ ENNReal.ofReal (degB L) • repoMu (R * L) I a U
  unfold repoMu
  by_cases h0 : ∀ n ∈ I, n ≠ 0
  · have hRL : 0 < R * L := Nat.mul_pos hR hL
    have hdvd : R ∣ R * L := dvd_mul_right R L
    rw [dif_pos ⟨hR, h0⟩, dif_pos ⟨hRL, h0⟩]
    have key := LevelBridge.surfaceSpectralMeasure_adjoint_le hR hRL hdvd
      (Erdos287.SpectralProbe.bandCoefficientVector hRL U I a h0)
    rw [LevelBridge.bandCoefficientVector_levelPullback hR hRL hdvd U I a h0] at key
    refine key.trans ?_
    rw [Measure.le_iff]
    intro B _
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (LevelBridge.levelDegree_le_degB hR hL)
  · rw [dif_neg (fun h => h0 h.2)]
    exact Measure.zero_le _

theorem bHolLevelRaise : HolLevelRaise specModel := by
  intro R L I a k hR hL
  change repoHol R I a k ≤ degB L * repoHol (R * L) I a k
  have hdeg0 : 0 ≤ degB L := by
    unfold degB
    have := Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast hL)
    positivity
  by_cases hk : 2 ≤ k ∧ Even k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hRL : 0 < R * L := Nat.mul_pos hR hL
    unfold repoHol
    rw [dif_pos ⟨hR, hk⟩, dif_pos ⟨hRL, hk⟩]
    have hc : 0 ≤ (((m + 2 - 1 : ℕ) : ℝ) * ((m + 2 - 2).factorial : ℝ)) := by positivity
    have h1 := LevelBridge.coef_tsum_level_le hR hL (m := m) I a
    have h2 := LevelBridge.levelDegree_le_degB hR hL
    have key : ∀ (c S1 S2 d D : ℝ), 0 ≤ c → 0 ≤ S2 → S1 ≤ d * S2 → d ≤ D →
        c * S1 ≤ D * (c * S2) := by
      intro c S1 S2 d D hc hS h1 h2
      nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_nonneg (mul_nonneg hc hS) (sub_nonneg.mpr h2)]
    exact key _ _ _ _ _ hc (tsum_nonneg fun _ => by positivity) h1 h2
  · have h0 : repoHol R I a k = 0 := by
      unfold repoHol
      rw [dif_neg (fun h => hk h.2)]
    rw [h0]
    exact mul_nonneg hdeg0 (repoHol_nonneg _ _ _ _)

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainBridgeMaass.lean (this project)
section
namespace BlueMod.FI

open MeasureTheory Set Sieve
open scoped ComplexConjugate NNReal ENNReal

lemma surf_add_le {N : ℕ} (hN : 0 < N) (u v : Lp ℂ 2 (Erdos287.MaassPoincare.quotientArea N)) :
    Erdos287.MaassPoincare.surfaceSpectralMeasure hN (u + v) ≤
      (2 : ℝ≥0) • (Erdos287.MaassPoincare.surfaceSpectralMeasure hN u +
        Erdos287.MaassPoincare.surfaceSpectralMeasure hN v) := by
  have h := Measure.map_mono
    (Erdos287.SpectralResolution.realScalarMeasure_polarization_le _
      (Erdos287.MaassPoincare.surfaceEnergyEmbedding hN).resolvent_isSelfAdjoint u v (u + v)
      (by simp [Erdos287.SpectralResolution.polarizationVectors]))
    Erdos287.SpectralResolution.operatorParameter_measurable
  have hf := Erdos287.SpectralResolution.operatorParameter_measurable
  have e : ∀ ν : Measure ℝ, ((2 : ℝ≥0) • ν).map Erdos287.SpectralResolution.operatorParameter =
      (2 : ℝ≥0) • ν.map Erdos287.SpectralResolution.operatorParameter := by
    intro ν
    ext s hs
    rw [Measure.map_apply hf hs, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hf hs]
  rw [e, Measure.map_add _ _ hf] at h
  exact h

lemma bcv_sign_split {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (h1 : ∀ n ∈ I.filter (fun n => 0 < n), n ≠ 0)
    (h2 : ∀ n ∈ I.filter (fun n => n < 0), n ≠ 0) :
    Erdos287.SpectralProbe.bandCoefficientVector hN T I a hn0 =
      Erdos287.SpectralProbe.bandCoefficientVector hN T (I.filter (fun n => 0 < n)) a h1 +
        Erdos287.SpectralProbe.bandCoefficientVector hN T (I.filter (fun n => n < 0)) a h2 := by
  classical
  let F : ℤ → Lp ℂ 2 (Erdos287.MaassPoincare.quotientArea N) := fun n =>
    if h : n ≠ 0 then a n • Erdos287.KuznetsovRadial.bandRadialCoefficient hN T n h else 0
  have key : ∀ (J : Finset ℤ) (hJ : ∀ n ∈ J, n ≠ 0),
      Erdos287.SpectralProbe.bandCoefficientVector hN T J a hJ = ∑ n ∈ J, F n := by
    intro J hJ
    unfold Erdos287.SpectralProbe.bandCoefficientVector
    rw [← Finset.sum_coe_sort J F]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [F, dif_pos (hJ n n.property)]
  rw [key, key, key, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := hn0 n hn
  split_ifs with hp hq hq
  · exfalso; omega
  · simp
  · simp
  · exfalso; omega

lemma surf_restrict_Iic_le {N : ℕ} (hN : 0 < N) (U W : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (Erdos287.MaassPoincare.surfaceSpectralMeasure hN
        (Erdos287.SpectralProbe.bandCoefficientVector hN U I a hn0)).restrict (Iic W) ≤
      Erdos287.MaassPoincare.surfaceSpectralMeasure hN
        (Erdos287.SpectralProbe.bandCoefficientVector hN W I a hn0) := by
  rw [← Erdos287.SpectralProbe.bandCoefficientVector_nested hN (le_max_left U W) I a hn0,
    ← Erdos287.SpectralProbe.bandCoefficientVector_nested hN (le_max_right U W) I a hn0,
    Erdos287.SpectralProbe.surfaceSpectralMeasure_projection,
    Erdos287.SpectralProbe.surfaceSpectralMeasure_projection,
    Measure.restrict_restrict measurableSet_Iic]
  refine Measure.restrict_mono ?_ le_rfl
  intro r hr
  exact ⟨hr.2.1, hr.1⟩

lemma surf_le_of_le {N : ℕ} (hN : 0 < N) {U W : ℝ} (hUW : U ≤ W) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    Erdos287.MaassPoincare.surfaceSpectralMeasure hN
        (Erdos287.SpectralProbe.bandCoefficientVector hN U I a hn0) ≤
      Erdos287.MaassPoincare.surfaceSpectralMeasure hN
        (Erdos287.SpectralProbe.bandCoefficientVector hN W I a hn0) := by
  rw [← Erdos287.SpectralProbe.bandCoefficientVector_nested hN hUW I a hn0,
    Erdos287.SpectralProbe.surfaceSpectralMeasure_projection]
  exact Measure.restrict_le_self

lemma sechW_nonneg (r : ℝ) : 0 ≤ sechW r := by
  unfold sechW; exact div_nonneg zero_le_one (Real.cosh_pos _).le

lemma sechW_le_one (r : ℝ) : sechW r ≤ 1 := by
  unfold sechW
  rw [div_le_one (Real.cosh_pos _)]
  exact Real.one_le_cosh _

lemma sechW_continuous : Continuous sechW := by
  unfold sechW tpar
  exact continuous_const.div (by fun_prop) (fun r => (Real.cosh_pos _).ne')

lemma sechW_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable sechW μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) sechW_continuous.aestronglyMeasurable
    (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sechW_nonneg r)]
  exact sechW_le_one r

theorem bMaassSignSplit : MaassSignSplit specModel := by
  intro M I a U
  change repoMu M I a U ≤ (2 : ℝ≥0∞) • repoMu M (I.filter (fun n => 0 < n)) a U +
    (2 : ℝ≥0∞) • repoMu M (I.filter (fun n => n < 0)) a U
  unfold repoMu
  by_cases h : 0 < M ∧ ∀ n ∈ I, n ≠ 0
  · have h1 : 0 < M ∧ ∀ n ∈ I.filter (fun n => 0 < n), n ≠ 0 :=
      ⟨h.1, fun n hn => h.2 n (Finset.mem_filter.mp hn).1⟩
    have h2 : 0 < M ∧ ∀ n ∈ I.filter (fun n => n < 0), n ≠ 0 :=
      ⟨h.1, fun n hn => h.2 n (Finset.mem_filter.mp hn).1⟩
    rw [dif_pos h, dif_pos h1, dif_pos h2, bcv_sign_split h.1 U I a h.2 h1.2 h2.2]
    refine (surf_add_le h.1 _ _).trans (le_of_eq ?_)
    rw [smul_add]
    congr 1
  · rw [dif_neg h]
    exact Measure.zero_le _

theorem bMaassProduct : MaassProduct specModel := by
  refine ⟨Real.exp 300000 + 100000000, by positivity, ?_⟩
  intro R P T U I a hR hP hT hI
  have hn0 : ∀ n ∈ I, n ≠ 0 := fun n hn => (hI n hn).1
  have hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P := fun n hn => (hI n hn).2
  change ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(repoMu R I a U) ≤ _
  have hRI : 0 < R ∧ ∀ n ∈ I, n ≠ 0 := ⟨hR, hn0⟩
  unfold repoMu
  rw [dif_pos hRI]
  set W : ℝ := 1 / 4 + T ^ 2 with hW
  set μW := Erdos287.MaassPoincare.surfaceSpectralMeasure hR
    (Erdos287.SpectralProbe.bandCoefficientVector hR W I a hn0) with hμW

  have step1 : ∫ r in Iic W, sechW r ∂Erdos287.MaassPoincare.surfaceSpectralMeasure hR
      (Erdos287.SpectralProbe.bandCoefficientVector hR U I a hn0) ≤ ∫ r, sechW r ∂μW :=
    integral_mono_measure (surf_restrict_Iic_le hR U W I a hn0) (ae_of_all _ sechW_nonneg)
      (sechW_integrable _)

  set X : ℝ := max (1 : ℝ) ((R : ℝ) / P) with hX
  let w : ℝ → ℝ := fun r => X ^ (2 * Real.sqrt (1 / 4 - r))
  have hw : Continuous w := by
    have hb : X ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  let E := Erdos287.ClassicalDI.Selberg.exceptionalSpectralBand
  let G := Erdos287.SpectralProbe.regularSpectralBand T
  have hE : MeasurableSet E := Erdos287.ClassicalDI.Selberg.measurableSet_exceptionalSpectralBand
  have hG : MeasurableSet G := Erdos287.SpectralProbe.measurableSet_regularSpectralBand T
  have hwi : Integrable (E.indicator w) μW := by
    have : IntegrableOn w E μW := hw.integrableOn_Icc
    exact (integrable_indicator_iff hE).mpr this
  have hsi : Integrable (G.indicator sechW) μW := (sechW_integrable μW).indicator hG

  have hsupp := Erdos287.ClassicalDI.Selberg.bandCoefficientVector_surface_selberg_support hR W I a hn0
  have step2 : ∫ r, sechW r ∂μW ≤ ∫ r, (E.indicator w r + G.indicator sechW r) ∂μW := by
    refine integral_mono_ae (sechW_integrable _) (hwi.add hsi) ?_
    filter_upwards [hsupp] with r hr
    by_cases hr4 : r < 1 / 4
    · have hrE : r ∈ E := ⟨hr.1, hr4.le⟩
      rw [indicator_of_mem hrE]
      have h1 : 1 ≤ w r := Real.one_le_rpow (le_max_left _ _) (by positivity)
      have h2 : 0 ≤ G.indicator sechW r := indicator_nonneg (fun r _ => sechW_nonneg r) r
      linarith [sechW_le_one r]
    · have hrG : r ∈ G := ⟨le_of_not_gt hr4, hr.2⟩
      rw [indicator_of_mem hrG]
      have h1 : 0 ≤ E.indicator w r := indicator_nonneg (fun r _ => by positivity) r
      linarith
  rw [integral_add hwi hsi, integral_indicator hE, integral_indicator hG] at step2

  have hreg := Erdos287.SpectralProbe.fixed_regular_surface_large_sieve hR hT I
    (fun n => conj (a n)) hP hn0 hnP
  have hcc : (fun n => conj ((fun n => conj (a n)) n)) = a := funext fun n => Complex.conj_conj _
  simp only [Complex.conj_conj, Complex.norm_conj] at hreg
  have hreg' : ∫ r in G, sechW r ∂μW ≤ Real.exp 300000 * (1 + T) ^ 2 * (1 + P / R) * l2 I a := by
    have : ∫ r in G, sechW r ∂μW = ∫ r in G, 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4)) ∂μW := rfl
    rw [this]
    exact hreg

  have hexc := Erdos287.ClassicalDI.Selberg.fixed_exceptional_surface_large_sieve hR I
    (fun n => conj (a n)) hP hn0 hnP
  simp only [Complex.conj_conj, Complex.norm_conj] at hexc
  have hEsub : E ⊆ Icc 0 (1 / 4) := Erdos287.ClassicalDI.Selberg.exceptionalSpectralBand_subset_band
  have h14 : (1 / 4 : ℝ) ≤ W := by rw [hW]; nlinarith
  have hres := Erdos287.SpectralProbe.bandCoefficientVector_surfaceMeasure_restrict hR h14 I a hn0 E hE hEsub
  have hexc' : ∫ r in E, w r ∂μW ≤ 100000000 * (1 + P / R) * l2 I a := by
    rw [hμW, ← hres]
    exact hexc

  have hl2 : 0 ≤ l2 I a := Finset.sum_nonneg fun n _ => by positivity
  have hPR : 0 ≤ P / R := by positivity
  have hT1 : 1 ≤ (1 + T) ^ 2 := by nlinarith
  have hA : 0 ≤ (1 + P / R) * l2 I a := by positivity
  calc _ ≤ ∫ r, sechW r ∂μW := step1
    _ ≤ _ := step2
    _ ≤ 100000000 * (1 + P / R) * l2 I a + Real.exp 300000 * (1 + T) ^ 2 * (1 + P / R) * l2 I a :=
        (add_le_add) hexc' hreg'
    _ ≤ (Real.exp 300000 + 100000000) * (1 + T) ^ 2 * (1 + P / R) * l2 I a := by
        have : 100000000 * (1 + P / R) * l2 I a ≤ 100000000 * (1 + T) ^ 2 * ((1 + P / R) * l2 I a) := by
          nlinarith
        nlinarith

lemma regW_nonneg {T : ℝ} (hT : 0 < T) (r : ℝ) : 0 ≤ Exc.regW T r := by
  unfold Exc.regW
  have : 0 ≤ Real.sqrt (r - 1 / 4) / T := div_nonneg (Real.sqrt_nonneg _) hT.le
  exact div_nonneg (div_nonneg zero_le_one (Real.cosh_pos _).le) (by positivity)

lemma regW_le_one {T : ℝ} (hT : 0 < T) (r : ℝ) : Exc.regW T r ≤ 1 := by
  unfold Exc.regW
  have h0 : 0 ≤ Real.sqrt (r - 1 / 4) / T := div_nonneg (Real.sqrt_nonneg _) hT.le
  have h1 : 1 ≤ (1 + Real.sqrt (r - 1 / 4) / T) ^ 4 := one_le_pow₀ (by linarith)
  have h2 : 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4)) ≤ 1 := by
    rw [div_le_one (Real.cosh_pos _)]; exact Real.one_le_cosh _
  have h3 : 0 ≤ 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4)) :=
    div_nonneg zero_le_one (Real.cosh_pos _).le
  calc _ ≤ 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4)) := div_le_self h3 h1
    _ ≤ 1 := h2

lemma regW_continuous {T : ℝ} (hT : 0 < T) : Continuous (Exc.regW T) := by
  unfold Exc.regW
  refine Continuous.div (continuous_const.div (by fun_prop) (fun r => (Real.cosh_pos _).ne'))
    ((continuous_const.add ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).div_const T)).pow 4)
    (fun r => ?_)
  have : 0 ≤ Real.sqrt (r - 1 / 4) / T := div_nonneg (Real.sqrt_nonneg _) hT.le
  show (1 + Real.sqrt (r - 1 / 4) / T) ^ 4 ≠ 0
  exact pow_ne_zero _ (by linarith)

lemma sechW_le_regW {T r : ℝ} (hT : 0 < T) (h1 : 1 / 4 ≤ r) (h2 : r ≤ 1 / 4 + T ^ 2) :
    sechW r ≤ 16 * Exc.regW T r := by
  unfold sechW tpar Exc.regW
  set s := 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
  have hs : 0 ≤ s := div_nonneg zero_le_one (Real.cosh_pos _).le
  have ht : Real.sqrt (r - 1 / 4) ≤ T := by
    rw [Real.sqrt_le_left hT.le]; linarith
  have h0 : 0 ≤ Real.sqrt (r - 1 / 4) / T := div_nonneg (Real.sqrt_nonneg _) hT.le
  have hq1 : Real.sqrt (r - 1 / 4) / T ≤ 1 := (div_le_one hT).mpr ht
  set q := (1 + Real.sqrt (r - 1 / 4) / T) ^ 4
  have hqpos : 0 < q := by positivity
  have hq16 : q ≤ 16 := by
    have : 1 + Real.sqrt (r - 1 / 4) / T ≤ 2 := by linarith
    calc q ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) this 4
      _ = 16 := by norm_num
  have : s = s / q * q := by field_simp
  rw [this]
  have : 0 ≤ s / q := div_nonneg hs hqpos.le
  calc s / q * q ≤ s / q * 16 := mul_le_mul_of_nonneg_left hq16 this
    _ = 16 * (s / q * q / q) := by field_simp

theorem bMassProductFixed : MassProductFixed specModel := by
  intro δ hδ
  obtain ⟨K, hK, hKb⟩ := Exc.fixedIndexMass Exc.repoSpecData Exc.b_excCoercive Exc.b_regWindows δ hδ
  refine ⟨16 * K, by positivity, ?_⟩
  intro R n T U hR hn hT
  have hT0 : 0 < T := by linarith
  have hn0 : ∀ m ∈ ({n} : Finset ℤ), m ≠ 0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  change ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(repoMu R {n} one U) ≤ _
  set V : ℕ := ⌈U⌉₊ with hV
  have hb := hKb R n V 1 T hR hn le_rfl hT
  change ∫ r in Exc.excBand, Exc.excW 1 r ∂(repoMu R {n} one (V : ℝ)) +
      ∫ r in Exc.regBand, Exc.regW T r ∂(repoMu R {n} one (V : ℝ)) ≤ _ at hb
  have hRI : 0 < R ∧ ∀ m ∈ ({n} : Finset ℤ), m ≠ 0 := ⟨hR, hn0⟩
  unfold repoMu at hb ⊢
  rw [dif_pos hRI] at hb ⊢
  set μV := Erdos287.MaassPoincare.surfaceSpectralMeasure hR
    (Erdos287.SpectralProbe.bandCoefficientVector hR (V : ℝ) {n} one hn0) with hμV
  have hle : Erdos287.MaassPoincare.surfaceSpectralMeasure hR
      (Erdos287.SpectralProbe.bandCoefficientVector hR U {n} one hn0) ≤ μV :=
    surf_le_of_le hR (Nat.le_ceil U) {n} one hn0
  have step1 : ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂Erdos287.MaassPoincare.surfaceSpectralMeasure hR
      (Erdos287.SpectralProbe.bandCoefficientVector hR U {n} one hn0) ≤
      ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂μV :=
    integral_mono_measure (Measure.restrict_mono le_rfl hle) (ae_of_all _ sechW_nonneg)
      (sechW_integrable _)
  have hsupp := Erdos287.ClassicalDI.Selberg.bandCoefficientVector_surface_selberg_support hR (V : ℝ)
    {n} one hn0
  have hE : MeasurableSet Exc.excBand := measurableSet_Icc
  have hG : MeasurableSet Exc.regBand := measurableSet_Ici
  have hexc1 : Exc.excW 1 = fun _ => (1 : ℝ) := funext fun r => by simp [Exc.excW]
  have hwi : Integrable (Exc.excBand.indicator (Exc.excW 1)) μV := by
    rw [hexc1]; exact (integrable_const (1 : ℝ)).indicator hE
  have hri : Integrable (Exc.regW T) μV :=
    Integrable.mono' (integrable_const (1 : ℝ)) (regW_continuous hT0).aestronglyMeasurable
      (ae_of_all _ fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (regW_nonneg hT0 r)]; exact regW_le_one hT0 r)
  have hgi : Integrable (Exc.regBand.indicator (Exc.regW T)) μV := hri.indicator hG
  have step2 : ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂μV ≤
      ∫ r, (Exc.excBand.indicator (Exc.excW 1) r + 16 * Exc.regBand.indicator (Exc.regW T) r) ∂μV := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_mono_ae ((sechW_integrable μV).indicator measurableSet_Iic)
      (hwi.add (hgi.const_mul 16)) ?_
    filter_upwards [hsupp] with r hr
    have hA : 0 ≤ Exc.excBand.indicator (Exc.excW 1) r :=
      indicator_nonneg (fun r _ => by rw [hexc1]; norm_num) r
    have hB : 0 ≤ Exc.regBand.indicator (Exc.regW T) r :=
      indicator_nonneg (fun r _ => regW_nonneg hT0 r) r
    by_cases hW : r ∈ Iic (1 / 4 + T ^ 2)
    · rw [indicator_of_mem hW]
      by_cases hr4 : r < 1 / 4
      · have hrE : r ∈ Exc.excBand := ⟨hr.1, hr4.le⟩
        rw [indicator_of_mem hrE, hexc1]
        linarith [sechW_le_one r]
      · have hrG : r ∈ Exc.regBand := le_of_not_gt hr4
        rw [indicator_of_mem hrG]
        have := sechW_le_regW hT0 (le_of_not_gt hr4) hW
        linarith
    · rw [indicator_of_notMem hW]
      linarith
  rw [integral_add hwi (hgi.const_mul 16), integral_const_mul, integral_indicator hE,
    integral_indicator hG] at step2
  have hEx0 : 0 ≤ ∫ r in Exc.excBand, Exc.excW 1 r ∂μV := by
    rw [hexc1]; exact integral_nonneg fun _ => zero_le_one
  have hgcd : Exc.gR R n.natAbs = (Nat.gcd R n.natAbs : ℝ) := rfl
  simp only [mul_one, hgcd] at hb
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ 16 * (∫ r in Exc.excBand, Exc.excW 1 r ∂μV + ∫ r in Exc.regBand, Exc.regW T r ∂μV) := by
        linarith
    _ ≤ 16 * (K * (1 + T) ^ 2 * (((R : ℝ) * n.natAbs) ^ δ *
          (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R))) := by linarith
    _ = _ := by ring

lemma kerKs_eq_kCosine {r : ℝ} (hr : 1 / 4 ≤ r) (y : ℝ) :
    kerKs r y = Erdos287.BesselTransform.kCosine (Real.sqrt (r - 1 / 4)) y := by
  unfold kerKs Erdos287.BesselTransform.kCosine Erdos287.BesselTransform.kCosine0
  rw [integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  have h0 : thpar r = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
  simp only [h0, zero_mul, Real.cosh_zero, one_mul, tpar, neg_mul]

lemma probeProf_eq_nAtive {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]
    (p : C(KSpace, ℝ)) {g : ℝ → ℂ} (hg : Continuous g) {l : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ 2 * l) (r : KSpace) (hr : 1 / 4 ≤ p r) :
    probeProf g (p r) = Erdos287.KuznetsovRadial.nAtiveProbeProfile p g r := by
  rw [Erdos287.KuznetsovRadial.nAtiveProbeProfile_regular_apply p hg hl hcut hr]
  unfold probeProf Erdos287.SpectralProbe.complexProbeAverage
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [kerKs_eq_kCosine hr, Complex.real_smul, mul_assoc]

lemma probeProf_continuousOn {g : ℝ → ℂ} (hg : Continuous g) {l : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ 2 * l) (V : ℝ) :
    ContinuousOn (probeProf g) (Icc (1 / 4) V) := by
  haveI : CompactSpace (Icc (1 / 4 : ℝ) V) := isCompact_iff_compactSpace.mp isCompact_Icc
  let p : C(Icc (1 / 4 : ℝ) V, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  rw [continuousOn_iff_continuous_restrict]
  convert (Erdos287.KuznetsovRadial.nAtiveProbeProfile p g).continuous using 1
  funext r
  exact probeProf_eq_nAtive p hg hl hcut r r.2.1

lemma klS_eq (n m : ℤ) (q : ℕ) [NeZero q] :
    klS n m q = Erdos287.Kloosterman.sum q (n : ZMod q) (m : ZMod q) := by
  unfold klS
  rw [dif_neg (NeZero.ne q)]
  rfl

lemma gram_term (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (g : ℝ → ℂ) (q : ℕ) [NeZero q] :
    ‖conj (Erdos287.Kloosterman.sum q (n : ZMod q) (m : ZMod q)) *
        Erdos287.MaassPoincare.modulusGram n m (Erdos287.PoincareBound.scaledProfile g n)
          (Erdos287.PoincareBound.scaledProfile g m) q‖ =
      ‖klS n m q‖ / (q : ℝ) * ‖Exc.geoProfile g g (n.sign : ℝ) (m.sign : ℝ)
        (Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / (q : ℝ))‖ := by
  have ha : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hb : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Erdos287.PoincareBound.scaledProfile
  rw [Erdos287.KuznetsovRadial.modulusGram_sqrtProfile_eq_geometricProfile n m g g ha hb q hq,
    Erdos287.KuznetsovRadial.signedFrequencyRatio, Erdos287.KuznetsovRadial.signedFrequencyRatio,
    norm_mul, Complex.norm_conj, norm_smul, klS_eq, Exc.geoProfile_eq_repo,
    Real.norm_of_nonneg (by positivity)]
  ring

lemma scaledCombination_norm_sq_le {M : ℕ} (hM : 0 < M) {P l : ℝ} (hP : 0 < P) (hl : 0 < l)
    (I : Finset ℤ) (a : ℤ → ℂ) {g : ℝ → ℂ} (hg : Continuous g)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ 2 * l) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖Erdos287.PoincareBound.scaledCombinationL2 hM I a g hg hl hP hcut hn0 hnP‖ ^ 2 ≤
      Exc.logMass g * l2 I a +
        ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ * ‖a n‖ *
          ∑ i ∈ Finset.range ⌊2 * P / l⌋₊, (if M ∣ i + 1 then
            ‖klS n m (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
              ‖Exc.geoProfile g g (n.sign : ℝ) (m.sign : ℝ)
                (Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ))‖ else 0) := by
  classical
  have hb : 0 < l / (2 * P) := div_pos hl (mul_pos (by norm_num) hP)
  have hφ : ∀ n ∈ I, Continuous (Erdos287.PoincareBound.scaledProfile g n) :=
    fun n _ => Erdos287.PoincareBound.sqrtProfile_continuous hg _
  have hh := Erdos287.PoincareBound.scaledProfile_heightSupport I hl hP hcut hn0 hnP
  let Q : ℤ → Lp ℂ 2 (Erdos287.MaassPoincare.quotientArea M) := fun n =>
    if h : n ∈ I then Erdos287.MaassPoincare.poincareL2 hM n (hφ n h) hb (hh n h) else 0
  have hx : Erdos287.PoincareBound.scaledCombinationL2 hM I a g hg hl hP hcut hn0 hnP =
      ∑ n ∈ I, a n • Q n := by
    have heq := Erdos287.SpectralProbe.combinationL2_eq_sum hM I a
      (Erdos287.PoincareBound.scaledProfile g) hφ hb hh
    change Erdos287.PoincareBound.scaledCombinationL2 hM I a g hg hl hP hcut hn0 hnP = _ at heq
    rw [heq, ← Finset.sum_coe_sort I (fun n => a n • Q n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Q, dif_pos n.property]
  set S : ℤ → ℤ → ℝ := fun m n => ∑ i ∈ Finset.range ⌊2 * P / l⌋₊, (if M ∣ i + 1 then
      ‖klS n m (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
        ‖Exc.geoProfile g g (n.sign : ℝ) (m.sign : ℝ)
          (Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ))‖ else 0) with hS
  have hinner : ∀ m ∈ I, ∀ n ∈ I,
      ‖Inner.inner ℂ (Q m) (Q n)‖ ≤ (if n = m then Exc.logMass g else 0) + S m n := by
    intro m hmI n hnI
    have hm := hn0 m hmI
    have hn := hn0 n hnI
    have ha : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    simp only [Q, dif_pos hmI, dif_pos hnI]
    rw [Erdos287.MaassPoincare.poincareL2_inner_geometric_kloosterman hM n m (hφ n hnI) (hφ m hmI)
      hb hb (hh n hnI) (hh m hmI)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs with h
      · subst h
        unfold Erdos287.PoincareBound.scaledProfile
        rw [Erdos287.KuznetsovRadial.diagonalGram_sqrtProfile g g ha]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        unfold Exc.logMass
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hr
        rw [norm_smul, norm_mul, Complex.norm_conj, Real.norm_of_nonneg (by positivity)]
        field_simp
      · simp
    · refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp_rw [gram_term n m hn hm g]
      simp only [hS]
      rw [← Finset.sum_filter]
      apply Finset.sum_bij (fun (q : Erdos287.MaassPoincare.Modulus M) _ => q.val - 1)
      · intro q hq
        have hq' : l / (2 * P) * (l / (2 * P)) * ((q.val : ℕ) : ℝ) ^ 2 ≤ 1 := by
          simpa only [Erdos287.MaassPoincare.activeModuliFinset, Set.Finite.mem_toFinset,
            Erdos287.MaassPoincare.activeModuli, Set.mem_setOf_eq] using hq
        have hle := (Exc.active_iff_le_floor hl (by positivity : (0 : ℝ) < 2 * P) q.val).mp hq'
        have h1 := q.property.1
        rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel h1]
        exact ⟨by omega, q.property.2⟩
      · intro q1 _ q2 _ h
        have h1 := q1.property.1
        have h2 := q2.property.1
        exact Subtype.ext (by omega)
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        refine ⟨⟨i + 1, Nat.succ_pos i, hi.2⟩, (Set.Finite.mem_toFinset _).mpr ?_, by simp⟩
        exact (Exc.active_iff_le_floor hl (by positivity : (0 : ℝ) < 2 * P) (i + 1)).mpr (by omega)
      · intro q _
        rw [Nat.sub_add_cancel q.property.1]

  have hnorm : ‖Erdos287.PoincareBound.scaledCombinationL2 hM I a g hg hl hP hcut hn0 hnP‖ ^ 2 =
      ‖Inner.inner ℂ (∑ m ∈ I, a m • Q m) (∑ n ∈ I, a n • Q n)‖ := by
    rw [hx, inner_self_eq_norm_sq_to_K]
    simp [norm_pow]
  rw [hnorm]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  calc _ ≤ ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ * ‖a n‖ * ‖Inner.inner ℂ (Q m) (Q n)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
        rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    _ ≤ ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ * ‖a n‖ * ((if n = m then Exc.logMass g else 0) + S m n) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (hinner m hm n hn) (by positivity)
    _ = Exc.logMass g * l2 I a + ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ * ‖a n‖ * S m n := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq']
        congr 1
        unfold l2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [if_pos hm]
        ring

set_option maxHeartbeats 800000 in
theorem bMaassProbeBessel : MaassProbeBessel specModel := by
  intro M P l U I a g B hM hP hl hI hg hsupp hB hB4
  have hn0 : ∀ n ∈ I, n ≠ 0 := fun n hn => (hI n hn).1
  have hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P := fun n hn => (hI n hn).2
  have hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ 2 * l := hsupp
  change IntegrableOn (fun r => ‖probeProf g r‖ ^ 2) B (repoMu M I a U) ∧
    ∫ r in B, ‖probeProf g r‖ ^ 2 ∂(repoMu M I a U) ≤ _
  have hRI : 0 < M ∧ ∀ n ∈ I, n ≠ 0 := ⟨hM, hn0⟩
  unfold repoMu
  rw [dif_pos hRI]
  set v := Erdos287.SpectralProbe.bandCoefficientVector hM U I a hn0 with hv
  set μ := Erdos287.MaassPoincare.surfaceSpectralMeasure hM v with hμdef

  have hsuppμ := Erdos287.ClassicalDI.Selberg.bandCoefficientVector_surface_selberg_support hM U I a hn0
  have hcont := probeProf_continuousOn hg hl hcut (max U (1 / 4))
  have hint : IntegrableOn (fun r => ‖probeProf g r‖ ^ 2) B μ := by
    have h1 : IntegrableOn (fun r => ‖probeProf g r‖ ^ 2) (Icc (1 / 4) (max U (1 / 4))) μ :=
      (hcont.norm.pow 2).integrableOn_compact isCompact_Icc
    refine h1.mono_set_ae ?_
    filter_upwards [hsuppμ] with r hr hrB
    exact ⟨hB4 hrB, hr.2.trans (le_max_left _ _)⟩
  refine ⟨hint, ?_⟩

  let Lap := Erdos287.KuznetsovRadial.bandLaplacian hM U
  have hLap := Erdos287.KuznetsovRadial.bandLaplacian_isSelfAdjoint hM U
  let f := Erdos287.KuznetsovRadial.nAtiveProbeProfile (Erdos287.KuznetsovRadial.operatorCoordinate Lap) g
  have hμ : Erdos287.SpectralResolution.realScalarMeasure Lap hLap v = μ :=
    Erdos287.SpectralProbe.surface_band_realScalarMeasure hM U v
      (Erdos287.SpectralProbe.bandCoefficientVector_projection hM U I a hn0) hLap
  have hIμ : Integrable (B.indicator fun r => ‖probeProf g r‖ ^ 2) μ :=
    (integrable_indicator_iff hB).mpr hint
  have hμ' : (Erdos287.SpectralResolution.scalarMeasure Lap hLap v).map Subtype.val = μ := by
    rw [← hμ]
    unfold Erdos287.SpectralResolution.realScalarMeasure
    rfl
  have hIν : Integrable (B.indicator fun r => ‖probeProf g r‖ ^ 2)
      ((Erdos287.SpectralResolution.scalarMeasure Lap hLap v).map Subtype.val) := by
    rw [hμ']
    exact hIμ
  have hfi : Integrable (fun t => ‖f t‖ ^ 2) (Erdos287.SpectralResolution.scalarMeasure Lap hLap v) := by
    refine Integrable.mono' (integrable_const (‖f‖ ^ 2))
      ((f.continuous.norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm t) 2
  have step1 : ∫ r in B, ‖probeProf g r‖ ^ 2 ∂μ ≤
      ‖Erdos287.SpectralResolution.complexContinuousCalculus Lap hLap f v‖ ^ 2 := by
    rw [Erdos287.SpectralResolution.complexContinuousCalculus_norm_sq]
    have e1 : ∫ r in B, ‖probeProf g r‖ ^ 2 ∂μ = ∫ r, B.indicator (fun r => ‖probeProf g r‖ ^ 2) r
        ∂((Erdos287.SpectralResolution.scalarMeasure Lap hLap v).map Subtype.val) := by
      rw [hμ']
      exact (integral_indicator hB).symm
    refine e1.trans_le ?_
    refine (integral_map measurable_subtype_coe.aemeasurable hIν.aestronglyMeasurable).trans_le ?_
    refine integral_mono_ae
      ((integrable_map_measure hIν.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hIν)
      hfi (ae_of_all _ fun t => ?_)
    dsimp only
    by_cases ht : (t : ℝ) ∈ B
    · rw [indicator_of_mem ht]
      have h := probeProf_eq_nAtive (Erdos287.KuznetsovRadial.operatorCoordinate Lap) hg hl hcut t
        (hB4 ht)
      change ‖probeProf g ((Erdos287.KuznetsovRadial.operatorCoordinate Lap) t)‖ ^ 2 ≤ _
      rw [h]
    · rw [indicator_of_notMem ht]
      positivity
  have step2 : Erdos287.SpectralResolution.complexContinuousCalculus Lap hLap f v =
      Erdos287.MaassPoincare.surfaceSpectralProjection hM (Icc 0 U) measurableSet_Icc
        (Erdos287.PoincareBound.scaledCombinationL2 hM I a g hg hl hP hcut hn0 hnP) :=
    (Erdos287.SpectralProbe.band_project_scaledCombination_eq_nAtive_calculus hM U I a g hg hP hl
      hcut hn0 hnP).symm
  have step3 := Erdos287.SpectralProbe.surfaceSpectralProjection_norm_le hM (Icc 0 U) measurableSet_Icc
    (Erdos287.PoincareBound.scaledCombinationL2 hM I a g hg hl hP hcut hn0 hnP)
  have step4 := scaledCombination_norm_sq_le hM hP hl I a hg hcut hn0 hnP
  calc _ ≤ _ := step1
    _ ≤ ‖Erdos287.PoincareBound.scaledCombinationL2 hM I a g hg hl hP hcut hn0 hnP‖ ^ 2 := by
        rw [step2]
        exact pow_le_pow_left₀ (norm_nonneg _) step3 2
    _ ≤ _ := step4

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveMassWindow.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI

lemma mw_S_neg (N : ℕ) [NeZero N] (a b : ZMod N) : S N (-a) (-b) = S N a b := by
  unfold S
  apply Fintype.sum_equiv (Equiv.neg _)
  intro u
  congr 1
  simp only [Equiv.neg_apply, inv_neg, Units.val_neg]
  ring

lemma mw_klS_eq (n : ℤ) (i : ℕ) :
    ‖klS n n (i + 1)‖ = ‖S (i + 1) ((n.natAbs : ℕ) : ZMod (i + 1)) ((n.natAbs : ℕ) : ZMod (i + 1))‖ := by
  unfold klS
  rw [dif_neg (Nat.succ_ne_zero i)]
  rcases le_or_gt 0 n with h | h
  · have e : ((n : ℤ) : ZMod (i + 1)) = ((n.natAbs : ℕ) : ZMod (i + 1)) := by
      have e1 : n = ((n.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h).symm
      conv_lhs => rw [e1]
      exact Int.cast_natCast _
    rw [e]
  · have e : ((n : ℤ) : ZMod (i + 1)) = -((n.natAbs : ℕ) : ZMod (i + 1)) := by
      have e1 : n = -((n.natAbs : ℕ) : ℤ) := by omega
      conv_lhs => rw [e1]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, mw_S_neg]

lemma WS_nonneg (R m L : ℕ) : 0 ≤ WS R m L :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

lemma mw_off_le {R N L : ℕ} {n : ℤ} {Bl Bs : ℝ} (G : ℝ → ℝ) (hn : n ≠ 0) (hBl : 0 ≤ Bl)
    (hBs : 0 ≤ Bs)
    (hlarge : ∀ x : ℝ, 0 < x → (n.natAbs : ℝ) ≤ x * L → G x ≤ Bl)
    (hsmall : ∀ x : ℝ, 0 < x → x * L ≤ n.natAbs → G x ≤ Bs) :
    ∑ i ∈ Finset.range N, (if R ∣ i + 1 then ‖klS n n (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
        G (Real.sqrt ((n.natAbs : ℝ) * n.natAbs) / ((i + 1 : ℕ) : ℝ)) else 0) ≤
      Bl * WS R n.natAbs L + N * Bs := by
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hsq : Real.sqrt ((n.natAbs : ℝ) * n.natAbs) = n.natAbs := Real.sqrt_mul_self hm.le
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun i => if R ∣ i + 1 then
      ‖S (i + 1) ((n.natAbs : ℕ) : ZMod (i + 1)) ((n.natAbs : ℕ) : ZMod (i + 1))‖ /
        ((i + 1 : ℕ) : ℝ) else 0 := ⟨_, rfl⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => by rw [hw]; dsimp only; split_ifs <;> positivity
  have hterm : ∀ i ∈ Finset.range N, (if R ∣ i + 1 then ‖klS n n (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
        G (Real.sqrt ((n.natAbs : ℝ) * n.natAbs) / ((i + 1 : ℕ) : ℝ)) else 0) ≤
      Bl * (if i < L then w i else 0) + Bs := by
    intro i _
    have hq : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hx0 : 0 < (n.natAbs : ℝ) / ((i + 1 : ℕ) : ℝ) := div_pos hm hq
    have hk1 : ‖klS n n (i + 1)‖ / ((i + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hq]; exact clean_norm_klS_le n n (i + 1)
    have hk0 : 0 ≤ ‖klS n n (i + 1)‖ / ((i + 1 : ℕ) : ℝ) := by positivity
    rw [hsq]
    split_ifs with hdiv hiL hiL
    · have hiL' : ((i + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_of_lt hiL
      have hG := hlarge _ hx0 (by
        rw [div_mul_eq_mul_div, le_div_iff₀ hq]
        exact mul_le_mul_of_nonneg_left hiL' hm.le)
      have hwi : w i = ‖klS n n (i + 1)‖ / ((i + 1 : ℕ) : ℝ) := by
        rw [hw, mw_klS_eq]; dsimp only; rw [if_pos hdiv]
      rw [hwi]
      nlinarith [mul_le_mul_of_nonneg_left hG hk0]
    · have hiL' : (L : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ i + 1 by omega)
      have hG := hsmall _ hx0 (by
        rw [div_mul_eq_mul_div, div_le_iff₀ hq]
        exact mul_le_mul_of_nonneg_left hiL' hm.le)
      have h1 := mul_le_mul_of_nonneg_left hG hk0
      have h2 : ‖klS n n (i + 1)‖ / ((i + 1 : ℕ) : ℝ) * Bs ≤ Bs := mul_le_of_le_one_left hBs hk1
      linarith
    · nlinarith [mul_nonneg hBl (hw0 i)]
    · linarith
  have hfilt : ∑ i ∈ Finset.range N, (if i < L then w i else 0) ≤ WS R n.natAbs L := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.range N).filter (fun i => i < L) ⊆ Finset.range L := by
      intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr hi.2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw0 i)).trans (le_of_eq ?_)
    rw [hw]; rfl
  calc _ ≤ ∑ i ∈ Finset.range N, (Bl * (if i < L then w i else 0) + Bs) := Finset.sum_le_sum hterm
    _ = Bl * ∑ i ∈ Finset.range N, (if i < L then w i else 0) + N * Bs := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ Bl * WS R n.natAbs L + N * Bs := by
        have := mul_le_mul_of_nonneg_left hfilt hBl
        linarith

lemma mw_window (Mo : SpecModel) (hB : MaassProbeBessel Mo) {R L : ℕ} {n : ℤ}
    {U ℓ τ lo hi Kc Bl Bs : ℝ} (hR : 0 < R) (hn : n ≠ 0) (hℓ : 0 < ℓ) (hℓ4 : ℓ ≤ 1 / 4)
    (hlo : 1 / 4 ≤ lo) (hK : 0 ≤ Kc)
    (hlow : ∀ r ∈ Ioc lo hi, sechW r ≤ Kc * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2)
    (hBl : 0 ≤ Bl) (hBs : 0 ≤ Bs)
    (hlarge : ∀ x : ℝ, 0 < x → (n.natAbs : ℝ) ≤ x * L →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) (n.sign : ℝ) (n.sign : ℝ) x‖ ≤ Bl)
    (hsmall : ∀ x : ℝ, 0 < x → x * L ≤ n.natAbs →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) (n.sign : ℝ) (n.sign : ℝ) x‖ ≤ Bs)
    (hoff : 4000 * ((n.natAbs : ℝ) + 1) * Bs ≤ ℓ) :
    ∫ r in Ioc lo hi, sechW r ∂(Mo.μ R {n} one U) ≤ Kc * (3 * ℓ + Bl * WS R n.natAbs L) := by
  have := Mo.finite R {n} one U
  have hu : (0 : ℝ) < u₀ := cg_u0_pos
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hl : 0 < u₀ * Real.exp (-ℓ) := by positivity
  have hl2000 : 1 / 2000 ≤ u₀ * Real.exp (-ℓ) := by
    have h1 := Real.add_one_le_exp (-ℓ)
    unfold u₀; nlinarith
  have hI : MaassIdx (n.natAbs : ℝ) {n} := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact ⟨hn, by linarith⟩
  obtain ⟨hint, hbes⟩ := hB R (n.natAbs : ℝ) (u₀ * Real.exp (-ℓ)) U {n} one (chirp u₀ ℓ τ)
    (Ioc lo hi) hR hm hl hI (continuous_chirp τ hu hℓ) (fun s hs => chirp_supp hu hℓ hℓ4 hs)
    measurableSet_Ioc (fun r hr => (show 1 / 4 ≤ r from hlo.trans hr.1.le))
  have hl2 : l2 {n} one = 1 := by simp [l2, one]
  rw [hl2, Finset.sum_singleton, Finset.sum_singleton] at hbes
  simp only [one, norm_one, one_mul, mul_one] at hbes
  have hoffle := mw_off_le (R := R) (N := ⌊2 * (n.natAbs : ℝ) / (u₀ * Real.exp (-ℓ))⌋₊) (L := L)
    (fun x => ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) (n.sign : ℝ) (n.sign : ℝ) x‖)
    hn hBl hBs hlarge hsmall
  have hN : (⌊2 * (n.natAbs : ℝ) / (u₀ * Real.exp (-ℓ))⌋₊ : ℝ) ≤ 4000 * ((n.natAbs : ℝ) + 1) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [div_le_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hl2000 (by positivity : (0 : ℝ) ≤ 4000 * ((n.natAbs : ℝ) + 1))]
  have hNB := mul_le_mul_of_nonneg_right hN hBs
  have hlm := logMass_chirp_le τ hu hℓ
  calc ∫ r in Ioc lo hi, sechW r ∂(Mo.μ R {n} one U)
      ≤ ∫ r in Ioc lo hi, Kc * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2 ∂(Mo.μ R {n} one U) :=
        setIntegral_mono_on (integrable_sechW _).integrableOn (Integrable.const_mul hint Kc)
          measurableSet_Ioc hlow
    _ = Kc * ∫ r in Ioc lo hi, ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2 ∂(Mo.μ R {n} one U) :=
        integral_const_mul _ _
    _ ≤ Kc * (3 * ℓ + Bl * WS R n.natAbs L) := by
        apply mul_le_mul_of_nonneg_left _ hK
        refine hbes.trans ?_
        linarith

set_option maxHeartbeats 800000 in

lemma mw_window_j (Mo : SpecModel) (hB : MaassProbeBessel Mo) {c₀ τ₀ CA Cg : ℝ} {A : ℕ}
    (hc₀ : 0 < c₀)
    (hlowP : ∀ (τ ℓ r : ℝ), τ₀ ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      4 ≤ τ * ℓ → 1 / 4 ≤ r → |tpar r - τ| ≤ 1 / (2 * ℓ) →
      c₀ * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2)
    (hgeoP : ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      (α = 1 ∨ α = -1) → 0 < x → 16 * Real.pi * ℓ * x ≤ τ →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ CA * (τ * ℓ)⁻¹ ^ A)
    (hgeoL : ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      (α = 1 ∨ α = -1) → 0 < x →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ Cg * ℓ / Real.sqrt x)
    (hCA : 0 < CA) (hCg : 0 < Cg) {R L : ℕ} {n : ℤ} {T U Lw Y : ℝ} (hR : 0 < R) (hn : n ≠ 0)
    (hT1 : 1 ≤ T) (hTτ : τ₀ ≤ T) (hL4 : 4 ≤ Lw) (hLC : 16000 * CA ≤ Lw) (hℓ4 : Lw / T ≤ 1 / 4)
    (hPT : ((n.natAbs : ℝ) + 1) ^ 2 * T ≤ Lw ^ A) (hY : 16 * Real.pi * Lw ≤ Y)
    (hLY : (n.natAbs : ℝ) * Y ≤ L * T ^ 2) (j : ℕ) (hj : (j : ℝ) < Lw) :
    ∫ r in Ioc (1 / 4 + (T + (j : ℝ) * (T / Lw)) ^ 2)
        (1 / 4 + (T + ((j + 1 : ℕ) : ℝ) * (T / Lw)) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      3 * T ^ 2 / (c₀ * Lw) * (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L)) := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Lw := by linarith
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hℓ0 : 0 < Lw / T := div_pos hL0 hT0
  have hw0 : 0 < T / Lw := div_pos hT0 hL0
  have hε : ((n.sign : ℤ) : ℝ) = 1 ∨ ((n.sign : ℤ) : ℝ) = -1 := by
    rcases lt_or_gt_of_ne hn with h | h
    · right; rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · left; rw [Int.sign_eq_one_of_pos h]; norm_num
  set τ := T + ((j : ℝ) + 1 / 2) * (T / Lw) with hτ_def
  have hτT : T ≤ τ := by
    have : 0 ≤ ((j : ℝ) + 1 / 2) * (T / Lw) := by positivity
    linarith
  have hτ3 : τ ≤ 3 * T := by
    have := mul_le_mul_of_nonneg_right (show (j : ℝ) + 1 / 2 ≤ 2 * Lw by linarith) hw0.le
    have hwL : 2 * Lw * (T / Lw) = 2 * T := by field_simp
    linarith
  have hτℓ : Lw ≤ τ * (Lw / T) := by
    calc Lw = T * (Lw / T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hτT hℓ0.le
  have hτ1 : 1 ≤ τ := le_trans hT1 hτT
  have hWS := WS_nonneg R n.natAbs L
  have hBl : 0 ≤ Cg * (Lw / T) * Real.sqrt ((L : ℝ) / n.natAbs) := by positivity
  have hBs : 0 ≤ CA * (τ * (Lw / T))⁻¹ ^ A := by positivity
  have hlarge : ∀ x : ℝ, 0 < x → (n.natAbs : ℝ) ≤ x * L →
      ‖Exc.geoProfile (chirp u₀ (Lw / T) τ) (chirp u₀ (Lw / T) τ) (n.sign : ℝ) (n.sign : ℝ) x‖ ≤
        Cg * (Lw / T) * Real.sqrt ((L : ℝ) / n.natAbs) := by
    intro x hx0 hxL
    refine (hgeoL τ (Lw / T) x _ hτ1 hℓ0 hℓ4 hε hx0).trans ?_
    have hsx := Real.sqrt_pos.2 hx0
    have h1 : 1 ≤ Real.sqrt ((L : ℝ) / n.natAbs) * Real.sqrt x := by
      rw [← Real.sqrt_mul (by positivity)]
      have h2 : (1 : ℝ) ≤ (L : ℝ) / n.natAbs * x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm, one_mul]; linarith [mul_comm x (L : ℝ)]
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_one] at this
    rw [div_le_iff₀ hsx]
    have h0 : 0 ≤ Cg * (Lw / T) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  have hsmall : ∀ x : ℝ, 0 < x → x * L ≤ n.natAbs →
      ‖Exc.geoProfile (chirp u₀ (Lw / T) τ) (chirp u₀ (Lw / T) τ) (n.sign : ℝ) (n.sign : ℝ) x‖ ≤
        CA * (τ * (Lw / T))⁻¹ ^ A := by
    intro x hx0 hxL
    apply hgeoP τ (Lw / T) x _ hτ1 hℓ0 hℓ4 hε hx0
    have h1 : (n.natAbs : ℝ) * (x * Y) ≤ n.natAbs * T ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hLY hx0.le,
        mul_le_mul_of_nonneg_right hxL (sq_nonneg T)]
    have h2 : x * Y ≤ T ^ 2 := le_of_mul_le_mul_left h1 hm
    have h3 : 16 * Real.pi * Lw * x ≤ T ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hY hx0.le]
    have h4 : 16 * Real.pi * (Lw / T) * x ≤ T := by
      rw [show 16 * Real.pi * (Lw / T) * x = 16 * Real.pi * Lw * x / T by ring,
        div_le_iff₀ hT0]
      nlinarith
    linarith
  have hoff : 4000 * ((n.natAbs : ℝ) + 1) * (CA * (τ * (Lw / T))⁻¹ ^ A) ≤ Lw / T := by
    have h1 := off_arith hT0 hL0 hτℓ hLC hCA hPT
    have h2 : 4000 * ((n.natAbs : ℝ) + 1) ≤ 16000 * ((n.natAbs : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hBs]
  have hstep := mw_window Mo hB (Kc := τ / (c₀ * (Lw / T) ^ 2)) (τ := τ) (U := U) (L := L) hR hn
    hℓ0 hℓ4 (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    (fun r hr => window_low hc₀ hlowP hT0 (by linarith) hTτ hℓ4 r hr) hBl hBs hlarge hsmall hoff
  refine hstep.trans ?_
  have e : τ / (c₀ * (Lw / T) ^ 2) *
      (3 * (Lw / T) + Cg * (Lw / T) * Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L) =
      τ * T / (c₀ * Lw) * (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L)) := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

set_option maxHeartbeats 800000 in

lemma mw_core (Mo : SpecModel) (hB : MaassProbeBessel Mo) {c₀ τ₀ CA Cg : ℝ} {A : ℕ}
    (hc₀ : 0 < c₀)
    (hlowP : ∀ (τ ℓ r : ℝ), τ₀ ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      4 ≤ τ * ℓ → 1 / 4 ≤ r → |tpar r - τ| ≤ 1 / (2 * ℓ) →
      c₀ * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2)
    (hgeoP : ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      (α = 1 ∨ α = -1) → 0 < x → 16 * Real.pi * ℓ * x ≤ τ →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ CA * (τ * ℓ)⁻¹ ^ A)
    (hgeoL : ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      (α = 1 ∨ α = -1) → 0 < x →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ Cg * ℓ / Real.sqrt x)
    (hCA : 0 < CA) (hCg : 0 < Cg) {R L : ℕ} {n : ℤ} {T U Lw Y : ℝ} (hR : 0 < R) (hn : n ≠ 0)
    (hT1 : 1 ≤ T) (hTτ : τ₀ ≤ T) (hL4 : 4 ≤ Lw) (hLC : 16000 * CA ≤ Lw) (hLT : Lw ^ 2 ≤ T)
    (hPT : ((n.natAbs : ℝ) + 1) ^ 2 * T ≤ Lw ^ A) (hY : 16 * Real.pi * Lw ≤ Y)
    (hLY : (n.natAbs : ℝ) * Y ≤ L * T ^ 2) :
    ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      6 / c₀ * T ^ 2 * (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L)) := by
  have := Mo.finite R {n} one U
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Lw := by linarith
  have hZ : 0 ≤ 3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L) := by
    have := WS_nonneg R n.natAbs L; positivity
  have hℓ4 : Lw / T ≤ 1 / 4 := by
    rw [div_le_iff₀ hT0]
    nlinarith
  have hw0 : 0 < T / Lw := div_pos hT0 hL0
  have hNL : Lw ≤ (⌈Lw⌉₊ : ℝ) := Nat.le_ceil Lw
  have hNL' : (⌈Lw⌉₊ : ℝ) < Lw + 1 := Nat.ceil_lt_add_one hL0.le
  have hbmono : Monotone (fun i : ℕ => 1 / 4 + (T + (i : ℝ) * (T / Lw)) ^ 2) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : 0 ≤ T + (i : ℝ) * (T / Lw) := by positivity
    have h2 : T + (i : ℝ) * (T / Lw) ≤ T + (j : ℝ) * (T / Lw) := by
      have := mul_le_mul_of_nonneg_right hij' hw0.le
      linarith
    show 1 / 4 + (T + (i : ℝ) * (T / Lw)) ^ 2 ≤ 1 / 4 + (T + (j : ℝ) * (T / Lw)) ^ 2
    have := pow_le_pow_left₀ h1 h2 2
    linarith
  have hcover : ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      ∫ r in Ioc (1 / 4 + (T + ((0 : ℕ) : ℝ) * (T / Lw)) ^ 2)
        (1 / 4 + (T + ((⌈Lw⌉₊ : ℕ) : ℝ) * (T / Lw)) ^ 2), sechW r ∂(Mo.μ R {n} one U) := by
    apply setIntegral_mono_set (integrable_sechW _).integrableOn
      (ae_of_all _ fun r => sechW_nonneg r)
    apply Filter.Eventually.of_forall
    intro r hr
    refine Ioc_subset_Ioc ?_ ?_ hr
    · simp
    · have h1 : T ≤ (⌈Lw⌉₊ : ℝ) * (T / Lw) := by
        calc T = Lw * (T / Lw) := by field_simp
          _ ≤ (⌈Lw⌉₊ : ℝ) * (T / Lw) := mul_le_mul_of_nonneg_right hNL hw0.le
      have h2 : 2 * T ≤ T + (⌈Lw⌉₊ : ℝ) * (T / Lw) := by linarith
      have := pow_le_pow_left₀ (by linarith) h2 2
      linarith
  rw [setIntegral_telescope _ (fun i : ℕ => 1 / 4 + (T + (i : ℝ) * (T / Lw)) ^ 2) hbmono ⌈Lw⌉₊]
    at hcover
  have hwin : ∀ j ∈ Finset.range ⌈Lw⌉₊,
      ∫ r in Ioc (1 / 4 + (T + (j : ℝ) * (T / Lw)) ^ 2)
        (1 / 4 + (T + ((j + 1 : ℕ) : ℝ) * (T / Lw)) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
        3 * T ^ 2 / (c₀ * Lw) *
          (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L)) := by
    intro j hj
    have hjN : (j : ℝ) + 1 ≤ ⌈Lw⌉₊ := by exact_mod_cast Finset.mem_range.mp hj
    exact mw_window_j Mo hB hc₀ hlowP hgeoP hgeoL hCA hCg hR hn hT1 hTτ hL4 hLC hℓ4 hPT hY hLY j
      (by linarith)
  calc ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R {n} one U)
      ≤ ∑ j ∈ Finset.range ⌈Lw⌉₊, ∫ r in Ioc (1 / 4 + (T + (j : ℝ) * (T / Lw)) ^ 2)
          (1 / 4 + (T + ((j + 1 : ℕ) : ℝ) * (T / Lw)) ^ 2), sechW r ∂(Mo.μ R {n} one U) := hcover
    _ ≤ ∑ j ∈ Finset.range ⌈Lw⌉₊, 3 * T ^ 2 / (c₀ * Lw) *
          (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L)) := Finset.sum_le_sum hwin
    _ = (⌈Lw⌉₊ : ℝ) * (3 * T ^ 2 / (c₀ * Lw) *
          (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * Lw) * (3 * T ^ 2 / (c₀ * Lw) *
          (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 6 / c₀ * T ^ 2 * (3 + Cg * (Real.sqrt ((L : ℝ) / n.natAbs) * WS R n.natAbs L)) := by
        field_simp; ring

set_option maxHeartbeats 800000 in

theorem massFixedWindow_of_parts (Mo : SpecModel) (hB : MaassProbeBessel Mo) :
    MassFixedWindow Mo := by
  intro δ hδ
  have hδ'0 : 0 < min δ 1 := lt_min hδ one_pos
  have hδ'1 : min δ 1 ≤ 1 := min_le_right _ _
  have hδ'δ : min δ 1 ≤ δ := min_le_left _ _
  obtain ⟨c₀, τ₀, hc₀, _, hlow⟩ := chirpProf_lower
  obtain ⟨Cg, hCg, hgeoL⟩ := chirpGeo_large
  obtain ⟨CA, hCA, hgeo⟩ := chirpGeo_small (⌈2 / min δ 1⌉₊ * ⌈2 / min δ 1⌉₊ + ⌈2 / min δ 1⌉₊)
  set δ' := min δ 1 with hδ'
  set k := ⌈2 / δ'⌉₊ with hk
  set X := max 64 (16000 * CA) with hX
  refine ⟨6 * (3 + Cg) / c₀, max (max τ₀ 1) (X ^ (2 / δ')), by positivity, ?_⟩
  intro R n T U hR hn hT hmT
  have hT1 : 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTτ : τ₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTX : X ^ (2 / δ') ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hX0 : 0 ≤ X := le_trans (by norm_num) (le_max_left _ _)
  have hLX : X ≤ T ^ (δ' / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) hTX (by linarith : (0 : ℝ) ≤ δ' / 2)
    rwa [← Real.rpow_mul hX0, show 2 / δ' * (δ' / 2) = 1 by field_simp, Real.rpow_one] at h
  have hL64 : 64 ≤ T ^ (δ' / 2) := le_trans (le_max_left _ _) hLX
  have hL4 : 4 ≤ T ^ (δ' / 2) := le_trans (by norm_num) hL64
  have hLC : 16000 * CA ≤ T ^ (δ' / 2) := le_trans (le_max_right _ _) hLX
  have hLsq : (T ^ (δ' / 2)) ^ 2 = T ^ δ' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  have hLT : (T ^ (δ' / 2)) ^ 2 ≤ T := by
    rw [hLsq]
    calc T ^ δ' ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hδ'1
      _ = T := Real.rpow_one T
  have hY : 16 * Real.pi * T ^ (δ' / 2) ≤ T ^ δ := by
    have h1 : 16 * Real.pi ≤ 64 := by linarith [Real.pi_le_four]
    have h2 : T ^ δ' ≤ T ^ δ := Real.rpow_le_rpow_of_exponent_le hT1 hδ'δ
    have h3 : 16 * Real.pi * T ^ (δ' / 2) ≤ T ^ (δ' / 2) * T ^ (δ' / 2) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ T ^ (δ' / 2))]
    nlinarith
  have hm1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hLY : (n.natAbs : ℝ) * T ^ δ ≤ (⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊ : ℝ) * T ^ 2 := by
    have h1 : (n.natAbs : ℝ) * T ^ (δ - 2) ≤ (⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : T ^ (δ - 2) = T ^ δ / T ^ 2 := by
      rw [Real.rpow_sub hT0, Real.rpow_two]
    have h3 : (n.natAbs : ℝ) * (T ^ δ / T ^ 2) ≤ (⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊ : ℝ) := by
      rw [← h2]; exact h1
    rwa [← mul_div_assoc, div_le_iff₀ (by positivity)] at h3
  have hδk : 2 ≤ δ' * k := by
    have h := Nat.le_ceil (2 / δ')
    rw [← hk, div_le_iff₀ hδ'0] at h
    linarith
  have hTLk : T ≤ (T ^ (δ' / 2)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (δ' / 2 * k) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hP1 : 1 ≤ (n.natAbs : ℝ) + 1 := by linarith
  have hmT' : ((n.natAbs : ℝ) + 1) ^ δ' ≤ T :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hP1 hδ'δ) hmT
  have hPk : ((n.natAbs : ℝ) + 1) ^ 2 ≤ T ^ k := by
    calc ((n.natAbs : ℝ) + 1) ^ 2 = ((n.natAbs : ℝ) + 1) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ ((n.natAbs : ℝ) + 1) ^ (δ' * k) := Real.rpow_le_rpow_of_exponent_le hP1 hδk
      _ = (((n.natAbs : ℝ) + 1) ^ δ') ^ k := by
          rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ T ^ k := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hmT' k
  have hPT' : ((n.natAbs : ℝ) + 1) ^ 2 * T ≤ (T ^ (δ' / 2)) ^ (k * k + k) := by
    rw [pow_add, pow_mul]
    have h1 : T ^ k ≤ ((T ^ (δ' / 2)) ^ k) ^ k := pow_le_pow_left₀ hT0.le hTLk k
    exact mul_le_mul (hPk.trans h1) hTLk hT0.le (by positivity)
  have hcore := mw_core Mo hB hc₀ hlow hgeo hgeoL hCA hCg (U := U) hR hn hT1 hTτ hL4 hLC hLT hPT'
    hY hLY
  refine hcore.trans ?_
  set W := Real.sqrt ((⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊ : ℝ) / n.natAbs) *
    WS R n.natAbs ⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊ with hW
  have hW0 : 0 ≤ W := by
    have := WS_nonneg R n.natAbs ⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊; positivity
  have hTd : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ.le
  have h1 : 3 + Cg * W ≤ (3 + Cg) * (1 + W) := by nlinarith
  have hT2 : 0 ≤ 6 / c₀ * T ^ 2 := by positivity
  calc 6 / c₀ * T ^ 2 * (3 + Cg * W) ≤ 6 / c₀ * T ^ 2 * ((3 + Cg) * (1 + W)) :=
        mul_le_mul_of_nonneg_left h1 hT2
    _ = 6 * (3 + Cg) / c₀ * T ^ 2 * 1 * (1 + W) := by ring
    _ ≤ 6 * (3 + Cg) / c₀ * T ^ 2 * T ^ δ * (1 + W) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hTd (by positivity)

end BlueMod.FI.Sieve
end

