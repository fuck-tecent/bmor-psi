import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SDSum
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem52
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.PairADS
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-!
# Uniform-in-`N` Proposition 3.4 (minor arcs) and dyadic scale sum `sdSumU`
-/

namespace KcShiftUnif

open Finset Complex Filter KcShiftTII KcShiftTII.C2Red KcShiftSharp KcShiftSharp.Wrap
open Classical

/-- Uniform-in-`N` dyadic scale sum statement (holds for all `N ≠ 0`). -/
def SDSumUStmt : Prop :=
  ∀ (θ₂ ι ϱ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    2 ≤ B₀ → 1 ≤ k →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ Y M₁ b : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
    ∑ r ∈ DyadicR x ι lam Y,
      (kappaJ x N k lam (Jpar x ι) * ((CsetD x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
        (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ C'

set_option maxHeartbeats 1200000 in
theorem sdSumU : SDSumUStmt := by
  intro θ₂ ι ϱ B₀ k hθ0 hθ1 hι hϱι hϱ1 hB hk
  set K : ℝ := 9 + 8 * (k : ℝ) with hK
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 2 ≤ u ∧ K * u ^ (ι + θ₂) ≤ u ^ ϱ :=
    (Filter.eventually_ge_atTop _).and (ev_rpow' _ _ _ (by linarith))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨80, by norm_num, max 3 (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx N hN lam hF Y M₁ b hY hAY hM₁ hb
  have hx0 : 0 < x := by linarith [le_max_left (3 : ℝ) (Real.exp L₀)]
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact (le_max_right _ _).trans hx
  obtain ⟨hL2, hpoly⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  set J := Jpar x ι with hJ
  set R := Rpar x ϱ with hR
  set Dy := DyadicR x ι lam Y with hDy
  set T := Nat.log 2 ((4 * Y) ^ (2 * J)) with hT
  set κ := kappaJ x N k lam J with hκ
  have hκ0 : 0 ≤ κ := by
    rw [hκ]; unfold kappaJ
    exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  set s : ℕ → ℝ := fun r =>
    κ * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) with hs
  have hs0 : ∀ r, 0 ≤ s r := fun r => by
    simp only [hs]; positivity
  have hstep1 : ∀ r, s r ≤ 8 * κ * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
    intro r
    have hDY : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) := by
      have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      have : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      positivity
    have hcard : ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) ≤
        8 * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      unfold CsetD at hc
      obtain ⟨hI, -⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hI
      have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
      have hc8' : (c : ℝ) ≤ 8 * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) := by
        have : ((c : ℕ) : ℝ) ≤ ((8 * 2 ^ r * Y : ℕ) : ℝ) := by exact_mod_cast hc8
        push_cast at this ⊢; linarith
      rw [Nat.cast_one, div_le_iff₀ hDY]
      rw [show 8 * (1 / (c : ℝ)) * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) =
        (8 * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) / (c : ℝ) by ring, le_div_iff₀ hcpos]
      linarith
    calc s r = κ * (((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) := by simp only [hs]; ring
      _ ≤ κ * (8 * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard hκ0
      _ = _ := by ring
  set M := 8 * 2 ^ T * Y with hM
  have hsubC : ∀ r ∈ Dy, CsetD x N k lam J (2 ^ r) Y M₁ b ⊆
      (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)) := by
    intro r hr c hc
    have hrT : r ≤ T := by
      have := (Finset.mem_filter.mp hr).1
      rw [Finset.mem_range] at this
      exact Nat.lt_succ_iff.mp this
    unfold CsetD at hc
    obtain ⟨hI, hp, -⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, ?_⟩, hp⟩
    have : 2 ^ r ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hrT
    calc c ≤ 8 * 2 ^ r * Y := hc8
      _ ≤ 8 * 2 ^ T * Y := by gcongr
  set U := Dy.biUnion (fun r => CsetD x N k lam J (2 ^ r) Y M₁ b) with hU
  have hswap : ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) =
      ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b),
        (1 : ℝ) / (c : ℝ) := by
    refine Finset.sum_comm' ?_
    intro r c
    simp only [hU, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hc⟩; exact ⟨⟨hr, hc⟩, r, hr, hc⟩
    · rintro ⟨⟨hr, hc⟩, -⟩; exact ⟨hr, hc⟩
  have hsum2 : ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) ≤
      5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)), (1 : ℝ) / (c : ℝ) := by
    rw [hswap, Finset.mul_sum]
    have hUsub : U ⊆ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)) := by
      intro c hc
      obtain ⟨r, hr, hcr⟩ := Finset.mem_biUnion.mp hc
      exact hsubC r hr hcr
    calc ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b),
          (1 : ℝ) / (c : ℝ)
        ≤ ∑ c ∈ U, 5 * ((1 : ℝ) / (c : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h5 : ((Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b)).card : ℝ) ≤ 5 := by
            exact_mod_cast card_scales_le x N k lam J Y M₁ b hM₁ hb Dy c
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ => by positivity
  have hsum : ∑ r ∈ Dy, s r ≤ 40 := by
    have hkS := kappa_sum_inv_le (M := M) (J := J) hdisj
    calc ∑ r ∈ Dy, s r ≤ ∑ r ∈ Dy, 8 * κ *
          ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) :=
          Finset.sum_le_sum fun r _ => hstep1 r
      _ = 8 * κ * ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * κ * (5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)),
            (1 : ℝ) / (c : ℝ)) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 40 * (κ * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)),
            (1 : ℝ) / (c : ℝ)) := by ring
      _ ≤ 40 * 1 := mul_le_mul_of_nonneg_left hkS (by norm_num)
      _ = 40 := by ring
  have hcardDy : (Dy.card : ℝ) ≤ 2 * (R : ℝ) := by
    obtain ⟨a, ha⟩ := hAY
    have hYa : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
      have h1 := HA.AY_le_exp hF hB0 hL1 ha
      have h2 : (Y : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast (HA.AY_facts hF hB0 hL1 ha).1.1
      linarith
    have hDyT : (Dy.card : ℝ) ≤ (T : ℝ) + 1 := by
      have : Dy.card ≤ T + 1 := by
        calc Dy.card ≤ (Finset.range (T + 1)).card := Finset.card_filter_le _ _
          _ = T + 1 := Finset.card_range _
      exact_mod_cast this
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hTlog : (T : ℝ) * Real.log 2 ≤ 2 * (J : ℝ) * Real.log (4 * (Y : ℝ)) := by
      have hpos : (4 * Y) ^ (2 * J) ≠ 0 := by positivity
      have h1 : 2 ^ T ≤ (4 * Y) ^ (2 * J) := Nat.pow_log_le_self 2 hpos
      have h2 : ((2 ^ T : ℕ) : ℝ) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := Real.log_le_log (by positivity) h2
      push_cast at h3
      rw [Real.log_pow, Real.log_pow] at h3
      push_cast at h3
      linarith
    have hJL : (J : ℝ) ≤ L ^ ι := by
      rw [hJ]; unfold Jpar
      exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    have hlog4Y : Real.log (4 * (Y : ℝ)) ≤ 2 + 2 * (k : ℝ) * L ^ θ₂ := by
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      rw [Real.log_mul (by norm_num) hY0.ne']
      have h4 : Real.log 4 ≤ 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [this]; linarith [Real.log_two_lt_d9]
      have h5 : Real.log (Y : ℝ) ≤ 2 * (k : ℝ) * L ^ θ₂ := by
        rw [Real.log_le_iff_le_exp hY0]; exact hYa
      linarith
    have hLι : 1 ≤ L ^ ι := Real.one_le_rpow hL1.le hι.le
    have hLθ : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ0.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
    have hT2 : (T : ℝ) ≤ 4 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
      have h1 : (T : ℝ) * (1 / 2) ≤ 2 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) := by
        calc (T : ℝ) * (1 / 2) ≤ (T : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2.le hT0
          _ ≤ 2 * (J : ℝ) * Real.log (4 * (Y : ℝ)) := hTlog
          _ ≤ 2 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) :=
              mul_le_mul_of_nonneg_left hlog4Y (by positivity)
      linarith
    have hprod : L ^ (ι + θ₂) = L ^ ι * L ^ θ₂ := Real.rpow_add (by linarith) _ _
    have hpow : (T : ℝ) + 1 ≤ K * L ^ (ι + θ₂) := by
      rw [hprod, hK]
      have h1 : 4 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) ≤
          4 * L ^ ι * (2 + 2 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e : 4 * L ^ ι * (2 + 2 * (k : ℝ) * L ^ θ₂) =
          8 * L ^ ι + 8 * (k : ℝ) * (L ^ ι * L ^ θ₂) := by ring
      have hP1 : L ^ ι ≤ L ^ ι * L ^ θ₂ := by
        have := mul_le_mul_of_nonneg_left hLθ (by linarith : (0 : ℝ) ≤ L ^ ι)
        linarith
      have hP2 : 1 ≤ L ^ ι * L ^ θ₂ := by linarith
      have e2 : (9 + 8 * (k : ℝ)) * (L ^ ι * L ^ θ₂) =
          9 * (L ^ ι * L ^ θ₂) + 8 * (k : ℝ) * (L ^ ι * L ^ θ₂) := by ring
      rw [e2]
      linarith
    have h2R := two_Rpar_ge x ϱ (by linarith) hL1.le
    linarith
  have hDyR : (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ 2 := by
    have h1 : (Dy.card : ℝ) ≤ (2 : ℝ) ^ (2 * (R : ℝ)) := by
      refine hcardDy.trans ?_
      have : (2 * R : ℕ) < 2 ^ (2 * R) := Nat.lt_two_pow_self
      have h' : ((2 * R : ℕ) : ℝ) ≤ ((2 ^ (2 * R) : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h'
      rw [show (2 : ℝ) ^ (2 * (R : ℝ)) = (2 : ℝ) ^ ((2 * R : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact h'
    calc (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ ((2 : ℝ) ^ (2 * (R : ℝ))) ^ (1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hRpos.ne', Real.rpow_one]
  have hθ01 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) ∧ 1 - 1 / (2 * (R : ℝ)) ≤ 1 := by
    have : 1 / (2 * (R : ℝ)) ≤ 1 := by
      rw [div_le_one hRpos]
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) by positivity]⟩
  have hH := KcThm26.MinRed.holder_sum_rpow Dy s (fun _ => (1 : ℝ)) (fun r _ => hs0 r) (fun _ _ => zero_le_one) hR1
  simp only [Real.one_rpow, mul_one, Finset.sum_const, nsmul_eq_mul] at hH
  have hS40 : (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ 40 := by
    calc (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ (40 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun r _ => hs0 r) hsum hθ01.1
      _ ≤ (40 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ01.2
      _ = 40 := Real.rpow_one _
  calc ∑ r ∈ Dy, (s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤
        (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) * (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) :=
        hH
    _ ≤ 40 * 2 :=
        mul_le_mul hS40 hDyR (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    _ = 80 := by norm_num

set_option maxHeartbeats 2500000 in
theorem prop34hU_of_blocks
    (hexc : ExciseShiftUStmt)
    (h93 : Lem93ShiftUStmt)
    (hsd : SDSumUStmt)
    (hbad : MinBadShiftUStmt)
    (htr : MinTransferShiftUStmt)
    (hctr : MinContrShiftUStmt)
    (h51 : Lem51Stmt)
    (h52 : Lem52Stmt) :
    Prop34hUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ hη hψ
  obtain ⟨hP, hβ0, hβ1, hβζ, _hF32⟩ := hPU
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hζh, hι, hθιϱ, hϱ1, hδ0, hδ2, hC, hE, hζβ, hF0, hk, h2F, hFϱ⟩ := hP'
  obtain ⟨hMP, _, hFt, hA0_le, hA0_pos, h2t, htϱ, _, hB_ctr, _, hB2⟩ := paramHypS_facts hP
  set A₀ := A0parS C E ζ ζβ ι ϱ k with hA0def
  set B₀ := B0parS δ C E ζ ζβ ι ϱ k with hB0def
  set F := Fpar C E ζ ζβ with hFdef
  set t := tparS C E ζ ζβ ι ϱ k with htdef
  set E₀ := (F + t) / 2 with hE0def
  have hE0_pos : 0 < E₀ := by linarith
  have hE0_lt : E₀ < t := by linarith
  have hF_le_E0 : F ≤ E₀ := by linarith
  have hB0_pos : 0 < B₀ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hθι1 : θ₂ + ι < 1 := by linarith
  have hPU' : ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k := ⟨hP, hβ0, hβ1, hβζ, _hF32⟩
  obtain ⟨Cexc, hCexc, x_exc, hx_exc3, hexc_app⟩ :=
    hexc β θ₂ ζ ι ϱ δ C E ζβ k hPU' η ψ hη hψ
  obtain ⟨C93, hC93, x_93, hx_933, h93_app⟩ :=
    h93 β θ₂ ζ ι ϱ δ C E ζβ k hPU' η ψ hη hψ
  obtain ⟨Csd, hCsd, x_sd, hx_sd3, hsd_app⟩ :=
    hsd θ₂ ι ϱ B₀ k hθ0 hθ2 hι hθιϱ hϱ1 hB2 hk
  obtain ⟨Cbad, hCbad, x_bad, hx_bad3, hbad_app⟩ :=
    hbad β θ₂ ζ ι ϱ δ C E ζβ k hPU' η ψ hη hψ
  obtain ⟨Ctr, hCtr, x_tr, hx_tr3, htr_app⟩ :=
    htr β θ₂ ζ ι ϱ δ C E ζβ k hPU' η ψ hη hψ
  obtain ⟨Cctr, hCctr, x_ctr, hx_ctr3, hctr_app⟩ :=
    hctr θ₂ ζ ι ϱ hMP E₀ t A₀ k hE0_pos hE0_lt hA0_le hk h2t htϱ η ψ hη hψ δ hδ0 hδ2
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      L ^ β + 1 ≤ L ^ (1 : ℝ) ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (26 / δ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) ∧
      L ^ β + 1 ≤ L ^ ζ := by
    have h1 := ev_mul_rpow_beta_add_one_le (α := 1) (c := 1) hβ0 hβ1 one_pos
    have h2 := ev_mul_rpow_beta_add_one_le (α := ζ) (c := 1) hβ0 hβζ one_pos
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), h1, ev_rpow' 3 θ₂ ζ hθζ,
      ev_rpow' (26 / δ) ζ 1 hζ1, (tendsto_rpow_atTop hθ0).eventually_ge_atTop 2,
      ev_rpow' (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1, h2] with L a1 a2 a3 a4 a5 a6 a7
    rw [one_mul] at a2 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set Mtr : ℝ := Ctr * (Cctr + 1) with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ)) with hK4def
  set Ctot : ℝ := Cexc + C93 + Cbad + K4 * Csd with hCtotdef
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc x_93) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀))) with hx0def
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, x₀, hx0_3, fun x hx N hN hNle => ?_⟩
  have hxx_exc : x_exc ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, hNL', h3θζ, h26δ, h2θ, h13k, hNζ'⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  rw [Real.rpow_one] at hNL' h26δ h13k
  have hNL : (N.natAbs : ℝ) + 1 ≤ L := by linarith
  have hNζ : (N.natAbs : ℝ) + 1 ≤ L ^ ζ := by linarith
  have h26 : 26 * L ^ ζ ≤ δ * L := by
    have := mul_le_mul_of_nonneg_left h26δ hδ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at this
  have h2θζ : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  intro lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY1 hAY
  obtain ⟨hFam, hRng, hCo⟩ := hD
  obtain ⟨hM₁lo, hM₂lo, hX34, hX1, hMa, hb, hMc, hd⟩ := id hRng
  obtain ⟨hα, hβ, _, hβsupp⟩ := id hCo
  have hx1 : 1 ≤ x := by linarith
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hxδ1.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hxδ1.trans hM₂lo)
  set V := Vmass x N k lam with hVdef
  set J := Jpar x ι with hJdef
  set R := Rpar x ϱ with hRdef
  set Dy := DyadicR x ι lam Y with hDydef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hκ0 : 0 ≤ kappaJ x N k lam J := by
    unfold kappaJ; exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_bounds hFam hB0_pos hL1 hθ0 hι hθιϱ hk hY1 hAY hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MRS : ∀ r ∈ Dy, MinorRanges x δ N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  have hP1 : ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
        SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc‖ ≤
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    hexc_app x hxx_exc N hN hNle lam M₁ M₂ a b c₂ d₂ α βc ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  have hP2 : ‖SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    h93_app x hxx_93 N hN hNle lam M₁ M₂ a b c₂ d₂ α βc ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have hP3 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
          pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))‖ ≤
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
            pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))‖ ≤
          Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
      intro r hr
      have hbd := hbad_app x hxx_bad N hN hNle lam hFam M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MRS r hr)
        hMa hb hMc hd (fun m => star (α m)) βc hαstar hβ h hh
      have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              ‖pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
                pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
            mul_le_mul_of_nonneg_left hbd hscal
        _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
            field_simp [hDpos.ne']
    have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
      have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
      rw [e, ← Real.rpow_add hLpos]
      congr 1; ring
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
              pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
              pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
          Finset.sum_le_sum hper
      _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_right hDy_card (by positivity)
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]
  have hFam_ctr : Family x k lam
      (200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hB_ctr (Real.log_nonneg hL1.le)) hFam.1,
      hFam.2.1, hFam.2.2⟩
  have hNlam : (N.natAbs : ℝ) < Real.exp (lam 1) := by
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h1 : Real.log L ≤ lam 1 := by nlinarith [hFam.1]
    have h2 : L ≤ Real.exp (lam 1) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
    linarith
  have hNz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have := Real.add_one_le_exp (L ^ ζ)
    linarith
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * L ^ (-ζ) :=
    rough_card_le_three hxpos hL1.le (by linarith) hM₁lo hMa hb h26
  have hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * L ^ (-ζβ) := by
    rcases hζβ with h0 | h0
    · rw [h0, neg_zero, Real.rpow_zero, mul_one]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0) ⊆ Finset.Ioc c₂ d₂ :=
        Finset.filter_subset _ _
      have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℝ) ≤
          ((Finset.Ioc c₂ d₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
        rw [Nat.card_Ioc]
        have : d₂ - c₂ ≤ M₂ := by omega
        exact_mod_cast this
      linarith
    · rw [h0]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0) ⊆
          (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
        intro n hn
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hnr
        apply hne
        apply hβsupp n
        rintro ⟨_, _, _, h1 | h2⟩
        · rw [h0] at h1; linarith
        · exact hnr h2
      have hle : (((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℝ) ≤
          ((((Finset.Ioc c₂ d₂).filter
            (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (rough_card_le_three hxpos hL1.le (by linarith) hM₂lo hMc hd h26)
  have hP4 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
          K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
      intro r hr
      set D : ℕ := 2 ^ r with hDdef
      have hMRS := hDy_MRS r hr
      have hD1 : 1 ≤ D := Nat.one_le_two_pow
      have hDhi : D ≤ (4 * Y) ^ (2 * J) := hMRS.2.2.2.2.2.2.2.2
      set f := fD x ζ a b c₂ d₂ (fun m => star (α m)) βc
      have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
        intro u
        simp only [f, fD]
        split_ifs
        · rw [norm_mul, norm_star]
          calc ‖α (u.1.1 / u.2)‖ * ‖βc u.1.2‖ ≤ L ^ C * L ^ C :=
                mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
            _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
        fun g u hu hf u' hu' hpos =>
          state_unique_of_fD_ne_zero hFam hB0_pos hL1 h2θζ hu hf hu' hpos
      have hpair := pairAS_le (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
        (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
        h51 h52 f (L ^ (2 * C)) hκ0 (by positivity) hf_bd hψ hD1 hY1 hM₁1 hR1 hN huniq
      have hcop : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          Nat.Coprime u.1.1 N.natAbs :=
        fun g u hu hf => coprime_first_of_fD_ne_zero hN hFam hB0_pos hL1 hNlam hNz hu hf
      have hnf := normSq_fD_le (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
        (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
        (α := fun m => star (α m)) (β := βc) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
      set sD : ℝ := kappaJ x N k lam J * ((CsetD x N k lam J D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ)) with hsDdef
      have hsD0 : 0 ≤ sD := by positivity
      have hnorm_le : kappaJ x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
          9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
        have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
        have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g,
              ‖f u‖ ^ 2 ≤
            L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetD x N k lam J D Y M₁ b).card : ℝ) := by
          refine hnf.trans ?_
          rw [hLC4]
          have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
          have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
        calc kappaJ x N k lam J *
                ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
            ≤ kappaJ x N k lam J *
                (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
                  ((CsetD x N k lam J D Y M₁ b).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hnf2 hκ0
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
                (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
              rw [hsDdef]
              have hcancel : ((D : ℝ) * (Y : ℝ)) *
                  (kappaJ x N k lam J * ((CsetD x N k lam J D Y M₁ b).card : ℝ) /
                    ((D : ℝ) * (Y : ℝ))) =
                  kappaJ x N k lam J * ((CsetD x N k lam J D Y M₁ b).card : ℝ) :=
                mul_div_cancel₀ _ hDYpos.ne'
              linear_combination
                -(9 * (M₁ : ℝ) * (M₂ : ℝ) * (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ))) * hcancel
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
              rw [hLcomb]
      have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
        have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hpair' : ‖pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖ ≤
          (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
              (1 - 1 / (2 * (R : ℝ))) *
            (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
              ‖TRS x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
        refine hpair.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow
          (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          hnorm_le h1θ0
      have hW0 : 0 ≤ Wpar R D Y := by unfold Wpar; positivity
      have hWle : Wpar R D Y ≤ Wpar R D Y + 20 := by linarith
      have hMsup_bd : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
          ‖MRS x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * F) := by
        intro s hs t₀ ht₀ rv hrv
        have hc : ‖MRS x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * E₀) :=
          hctr_app x hxx_ctr N hN lam hFam_ctr M₁ M₂ Y D hMRS h hh (Wpar R D Y) hW0 hWle
            s hs t₀ ht₀ rv hrv
        refine hc.trans (mul_le_mul_of_nonneg_left ?_ hCctr.le)
        apply Real.rpow_le_rpow_of_exponent_le hL1.le
        have h2R0 : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hF_le_E0 h2R0
        linarith
      have hTR_bd := htr_app x hxx_tr N hN hNle lam hFam M₁ M₂ Y D hMRS h hh
        (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) hMsup_bd
      have hTR_bd' : ‖TRS x N k lam η ψ A₀ h J R D Y M₁ M₂ /
            (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
          Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
        refine hTR_bd.trans_eq ?_
        rw [hMtrdef]; ring
      exact piece4_scale_le (V := V) (κ := kappaJ x N k lam J) (sD := sD) (Mtr := Mtr)
        hL1 (by linarith) hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 (by positivity)
        hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd'
    have hsd_bd := hsd_app x hxx_sd N hN lam hFam Y M₁ b hY1 hAY hM₁1 hb
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Finset.sum_le_sum hper
      _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ∑ r ∈ Dy, (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
          mul_le_mul_of_nonneg_left hsd_bd (by positivity)
      _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring
  have hdecomp :
      ((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y =
        (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
          SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc) +
        (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc -
          ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
            pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)) := by
    have hsplit :
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
            pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)) =
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination -hsplit
  rw [hdecomp]
  have htri1 := norm_add_le
    (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc)
    (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc -
      ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))
  have htri2 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
        pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)))
  have htri3 := norm_add_le
    (((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))) +
      (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
          pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      pairADS x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))
  have hsum_eq :
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) =
      Ctot * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    rw [hCtotdef]; ring
  linarith

end KcShiftUnif
