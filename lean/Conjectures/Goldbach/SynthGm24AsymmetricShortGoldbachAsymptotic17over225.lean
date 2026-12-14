import Mathlib
import Main
import Conjectures.Goldbach.SynthCauchySchwarzAsymmetricGoldbachTransfer
import Conjectures.Goldbach.SynthGm24ShortIntervalPntL2Variance2over15
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace SynthGm24Asym17over225

open Filter Finset

private noncomputable def primeTheta (u : ℕ) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ p ∈ (Finset.Icc 2 u).filter Nat.Prime, Real.log (p : ℝ)

private theorem primeTheta_eq_chebyshev (u : ℕ) :
    primeTheta u = Chebyshev.theta (u : ℝ) := by
  classical
  unfold primeTheta Chebyshev.theta
  rw [Nat.floor_natCast]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨by omega, h2⟩, hp⟩
  · rintro ⟨⟨_, h2⟩, hp⟩
    exact ⟨⟨hp.two_le, h2⟩, hp⟩

private theorem eventually_le_rpow_nat (M s : ℝ) (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, M ≤ (X : ℝ) ^ s := by
  have ht := (tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ht.eventually (eventually_ge_atTop M)

private theorem eventually_log_sq_le_mul_rpow (c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ c * (X : ℝ) ^ s := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 hs).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ho.bound hc, eventually_ge_atTop (2 : ℕ)] with X hX hX2
  have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have h0 : (0 : ℝ) ≤ (X : ℝ) := by linarith only [h1]
  have hl0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg h1
  change ‖(Real.log (X : ℝ)) ^ (2 : ℝ)‖ ≤ c * ‖(X : ℝ) ^ s‖ at hX
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg h0 _),
      Real.rpow_two] at hX
  exact hX

private theorem theta_interval_err
    (hpsi : ∀ t : ℝ, 30000 ≤ t →
      |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi))
    (X Y : ℕ) (h2Y : 2 * Y ≤ X) (ha30 : 30000 ≤ X - 2 * Y) :
    |Chebyshev.theta ((X - Y : ℕ) : ℝ) - Chebyshev.theta ((X - 2 * Y : ℕ) : ℝ) - (Y : ℝ)| ≤
      6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  set a : ℕ := X - 2 * Y
  set b : ℕ := X - Y
  have hab : a ≤ b := by omega
  have hbX : b ≤ X := by omega
  have hba : (b : ℝ) - (a : ℝ) = (Y : ℝ) := by
    have : a + Y = b := by omega
    have hcast : (a : ℝ) + (Y : ℝ) = (b : ℝ) := by exact_mod_cast this
    linarith only [hcast]
  have hpoint : ∀ u : ℕ, 30000 ≤ u → u ≤ X →
      |Chebyshev.psi (u : ℝ) - (u : ℝ)| + |Chebyshev.psi (u : ℝ) - Chebyshev.theta (u : ℝ)| ≤
        3 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro u hu huX
    have hu_r : (30000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by linarith only [hu_r]
    have huX_r : (u : ℝ) ≤ (X : ℝ) := by exact_mod_cast huX
    have hl_ge1 : (1 : ℝ) ≤ Real.log (u : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith only [hu_r])]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [he, hu_r]
    have hl_le : Real.log (u : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by linarith only [hu_r]) huX_r
    have hl_nonneg : 0 ≤ Real.log (u : ℝ) := by linarith only [hl_ge1]
    have hsq_le : Real.sqrt (u : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt huX_r
    have h1 : |Chebyshev.psi (u : ℝ) - (u : ℝ)| ≤
        Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hp := hpsi (u : ℝ) hu_r
      have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.two_le_pi]
      calc |Chebyshev.psi (u : ℝ) - (u : ℝ)|
          ≤ Real.sqrt (u : ℝ) * (Real.log (u : ℝ)) ^ 2 / (8 * Real.pi) := hp
        _ ≤ Real.sqrt (u : ℝ) * (Real.log (u : ℝ)) ^ 2 :=
            div_le_self (by positivity) hpi
        _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by gcongr
    have h2 : |Chebyshev.psi (u : ℝ) - Chebyshev.theta (u : ℝ)| ≤
        2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Chebyshev.psi (u : ℝ) - Chebyshev.theta (u : ℝ) :=
        sub_nonneg.mpr (Chebyshev.theta_le_psi (u : ℝ))
      rw [abs_of_nonneg hnn]
      have hdiff := Chebyshev.psi_sub_theta_le (x := (u : ℝ)) hu1
      have hl_sq : Real.log (u : ℝ) ≤ (Real.log (u : ℝ)) ^ 2 := by
        nlinarith only [hl_ge1]
      calc Chebyshev.psi (u : ℝ) - Chebyshev.theta (u : ℝ)
          ≤ 2 * Real.sqrt (u : ℝ) * Real.log (u : ℝ) := hdiff
        _ ≤ 2 * Real.sqrt (u : ℝ) * (Real.log (u : ℝ)) ^ 2 := by gcongr
        _ ≤ 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by gcongr
    linarith only [h1, h2]
  have hsplit : Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) - (Y : ℝ) =
      (Chebyshev.psi (b : ℝ) - (b : ℝ)) - (Chebyshev.psi (a : ℝ) - (a : ℝ)) -
      (Chebyshev.psi (b : ℝ) - Chebyshev.theta (b : ℝ)) +
      (Chebyshev.psi (a : ℝ) - Chebyshev.theta (a : ℝ)) := by
    linarith only [hba]
  rw [hsplit]
  have htri : ∀ x y z w : ℝ, |x - y - z + w| ≤ |x| + |y| + |z| + |w| := by
    intro x y z w
    calc |x - y - z + w|
        ≤ |x - y - z| + |w| := abs_add_le _ _
      _ ≤ (|x - y| + |z|) + |w| := by linarith only [abs_sub (x - y) z]
      _ ≤ ((|x| + |y|) + |z|) + |w| := by linarith only [abs_sub x y]
      _ = |x| + |y| + |z| + |w| := by ring
  have hpa := hpoint a ha30 (hab.trans hbX)
  have hpb := hpoint b (ha30.trans hab) hbX
  linarith only [hpa, hpb,
    htri (Chebyshev.psi (b : ℝ) - (b : ℝ)) (Chebyshev.psi (a : ℝ) - (a : ℝ))
      (Chebyshev.psi (b : ℝ) - Chebyshev.theta (b : ℝ))
      (Chebyshev.psi (a : ℝ) - Chebyshev.theta (a : ℝ))]

private theorem combine_bounds
    {W T Y H δ C logX logY S : ℝ}
    (hY0 : 0 ≤ Y) (hH0 : 0 ≤ H) (hδ : 0 < δ) (hC : 0 < C) (hlogX : 0 < logX) (hlogY : 0 < logY)
    (hlogY_ge : (1 / 2 : ℝ) * logX ≤ logY)
    (hlogC : 4 * Real.sqrt C ≤ (δ / 2) * logX)
    (hCS : |W - H * T| ≤ logX * Real.sqrt Y * Real.sqrt S)
    (hVar : S ≤ C * Y * H ^ 2 * logY ^ (-(4 : ℝ)))
    (hT : |T - Y| ≤ (δ / 2) * Y) :
    |W - Y * H| ≤ δ * Y * H := by
  have hpow4 : logY ^ (-(4 : ℝ)) = ((logY ^ 2)⁻¹) ^ 2 := by
    rw [Real.rpow_neg hlogY.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hsqrt_rhs : Real.sqrt (C * Y * H ^ 2 * logY ^ (-(4 : ℝ))) =
      Real.sqrt C * Real.sqrt Y * H * (logY ^ 2)⁻¹ := by
    rw [hpow4]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul hC.le, Real.sqrt_sq hH0,
        Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg _))]
  have h1 : |W - H * T| ≤ logX * Real.sqrt Y * (Real.sqrt C * Real.sqrt Y * H * (logY ^ 2)⁻¹) := by
    calc |W - H * T|
        ≤ logX * Real.sqrt Y * Real.sqrt S := hCS
      _ ≤ logX * Real.sqrt Y * Real.sqrt (C * Y * H ^ 2 * logY ^ (-(4 : ℝ))) := by gcongr
      _ = _ := by rw [hsqrt_rhs]
  have hsqY : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0
  have hsimp : logX * Real.sqrt Y * (Real.sqrt C * Real.sqrt Y * H * (logY ^ 2)⁻¹) =
      (Real.sqrt C * logX / logY ^ 2) * (Y * H) := by
    calc logX * Real.sqrt Y * (Real.sqrt C * Real.sqrt Y * H * (logY ^ 2)⁻¹)
        = Real.sqrt C * logX * (logY ^ 2)⁻¹ * ((Real.sqrt Y * Real.sqrt Y) * H) := by ring
      _ = _ := by rw [hsqY, div_eq_mul_inv]
  have hcoeff : Real.sqrt C * logX / logY ^ 2 ≤ δ / 2 := by
    have hden : (1 / 4 : ℝ) * logX ^ 2 ≤ logY ^ 2 := by
      nlinarith only [hlogY_ge, hlogX]
    rw [div_le_iff₀ (sq_pos_of_pos hlogY)]
    calc Real.sqrt C * logX
        = (1 / 4 : ℝ) * (4 * Real.sqrt C) * logX := by ring
      _ ≤ (1 / 4 : ℝ) * ((δ / 2) * logX) * logX := by nlinarith only [hlogC, hlogX]
      _ = (δ / 2) * ((1 / 4 : ℝ) * logX ^ 2) := by ring
      _ ≤ (δ / 2) * logY ^ 2 := by nlinarith only [hden, hδ]
  have hterm1 : |W - H * T| ≤ (δ / 2) * Y * H := by
    calc |W - H * T|
        ≤ (Real.sqrt C * logX / logY ^ 2) * (Y * H) := by rwa [hsimp] at h1
      _ ≤ (δ / 2) * (Y * H) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (δ / 2) * Y * H := by ring
  have hterm2 : |H * (T - Y)| ≤ (δ / 2) * Y * H := by
    rw [abs_mul, abs_of_nonneg hH0]
    have hm := mul_le_mul_of_nonneg_left hT hH0
    linarith only [hm]
  have hcomb : W - Y * H = (W - H * T) + H * (T - Y) := by ring
  rw [hcomb]
  linarith only [abs_add_le (W - H * T) (H * (T - Y)), hterm1, hterm2]

private theorem main_of_inputs
    (hpsi : ∀ t : ℝ, 30000 ≤ t →
      |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi))
    (hvar : letI := Classical.propDecidable;
      ∀ (δ A : ℝ), 0 < δ → 0 < A →
        ∃ (C : ℝ), 0 < C ∧
          ∀ (Y H : ℕ), 16 ≤ Y → 1 ≤ H → H ≤ Y →
            ((Y : ℝ) ^ (((2 : ℝ) / 15) + δ)) ≤ (H : ℝ) →
            let theta : ℕ → ℝ := fun u =>
              ∑ p ∈ (Finset.Icc 2 u).filter Nat.Prime, Real.log (p : ℝ);
            (∑ m ∈ Finset.Ico Y (2 * Y),
              ((theta (m + H) - theta m) - (H : ℝ)) ^ 2) ≤
              C * (Y : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (Y : ℝ)) ^ (-A))) :
    (letI := Classical.propDecidable;
    ∀ (ε δ : ℝ), 0 < ε → ε < (1 : ℝ) / 10 → 0 < δ →
      ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
        ∀ (X : ℕ), X₀ ≤ X →
          let Y : ℕ := Nat.floor ((X : ℝ) ^ (((17 : ℝ) / 30) + ε / 2));
          let H : ℕ := Nat.floor ((X : ℝ) ^ (((17 : ℝ) / 225) + ε));
          let W : ℝ :=
            ∑ p₁ ∈ (Finset.Ioc (X - 2 * Y) (X - Y)).filter Nat.Prime,
              ∑ p₂ ∈ (Finset.Ioc (X - p₁) (X - p₁ + H)).filter Nat.Prime,
                Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ);
          |W - (Y : ℝ) * (H : ℝ)| ≤ δ * (Y : ℝ) * (H : ℝ)) := by
  classical
  intro ε δ hε hε10 hδ
  obtain ⟨C, hC, hCbound⟩ := hvar (ε / 2) 4 (by linarith only [hε]) (by norm_num)
  set α : ℝ := (17 : ℝ) / 30 + ε / 2
  set β : ℝ := (17 : ℝ) / 225 + ε
  set γ : ℝ := ε / 2
  set η : ℝ := β - α * ((2 : ℝ) / 15 + γ)
  have hα_pos : 0 < α := by dsimp [α]; linarith only [hε]
  have hβ_pos : 0 < β := by dsimp [β]; linarith only [hε]
  have hβα : β ≤ α := by dsimp [α, β]; linarith only [hε10]
  have h1α_pos : 0 < 1 - α := by dsimp [α]; linarith only [hε10]
  have hη_pos : 0 < η := by
    have heq : η = ε * ((13 : ℝ) / 20 - ε / 4) := by dsimp [η, α, β, γ]; ring
    rw [heq]
    nlinarith only [hε, hε10]
  have hev_all : ∀ᶠ X : ℕ in atTop,
      60000 ≤ X ∧
      (16 : ℝ) ≤ (X : ℝ) ^ α ∧
      (2 : ℝ) ≤ (X : ℝ) ^ β ∧
      (4 : ℝ) ≤ (X : ℝ) ^ (1 - α) ∧
      (2 : ℝ) ≤ (X : ℝ) ^ η ∧
      (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 15) ∧
      4 * Real.sqrt C ≤ (δ / 2) * Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ 2 ≤ (δ / 24) * (X : ℝ) ^ ((1 : ℝ) / 15) := by
    have hlog_ev : ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt C ≤ (δ / 2) * Real.log (X : ℝ) := by
      have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [ht.eventually (eventually_ge_atTop (8 * Real.sqrt C / δ))] with X hX
      dsimp only [Function.comp_apply] at hX
      have hmul := mul_le_mul_of_nonneg_left hX (show 0 ≤ δ / 2 by linarith only [hδ])
      have heq : (δ / 2) * (8 * Real.sqrt C / δ) = 4 * Real.sqrt C := by field_simp; ring
      linarith only [hmul, heq]
    filter_upwards
      [eventually_ge_atTop (60000 : ℕ),
       eventually_le_rpow_nat 16 α hα_pos,
       eventually_le_rpow_nat 2 β hβ_pos,
       eventually_le_rpow_nat 4 (1 - α) h1α_pos,
       eventually_le_rpow_nat 2 η hη_pos,
       eventually_le_rpow_nat 2 ((1 : ℝ) / 15) (by norm_num),
       hlog_ev,
       eventually_log_sq_le_mul_rpow (δ / 24) ((1 : ℝ) / 15) (by positivity) (by norm_num)]
      with X h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev_all
  refine ⟨max 16 X₁, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hX60, hXα16, hXβ2, hX1α4, hXη2, hX15, hlogC, hlog2⟩ :=
    hX₁ X ((le_max_right _ _).trans hX)
  set Y : ℕ := Nat.floor ((X : ℝ) ^ α)
  set H : ℕ := Nat.floor ((X : ℝ) ^ β)
  have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hY16 : 16 ≤ Y := Nat.le_floor (by simpa using hXα16)
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith only [hXβ2])
  have hY_le_rpow : (Y : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hY_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ α ≤ (Y : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ α)
    change (X : ℝ) ^ α < (Y : ℝ) + 1 at hlt
    linarith only [hlt, hXα16]
  have hH_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ β ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ β)
    change (X : ℝ) ^ β < (H : ℝ) + 1 at hlt
    linarith only [hlt, hXβ2]
  have hHY : H ≤ Y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hXr1 hβα)
  have h4Y_le_X : 4 * Y ≤ X := by
    have hmul : 4 * (X : ℝ) ^ α ≤ (X : ℝ) := by
      calc 4 * (X : ℝ) ^ α
          ≤ (X : ℝ) ^ (1 - α) * (X : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right hX1α4 (by positivity)
        _ = (X : ℝ) ^ ((1 - α) + α) := (Real.rpow_add hXr_pos _ _).symm
        _ = (X : ℝ) := by rw [sub_add_cancel, Real.rpow_one]
    have h4Y : (4 * Y : ℝ) ≤ (X : ℝ) := by linarith only [hY_le_rpow, hmul]
    exact_mod_cast h4Y
  have h2Y_lt_X : 2 * Y < X := by omega
  have ha30 : 30000 ≤ X - 2 * Y := by omega
  have hYH_exp : (Y : ℝ) ^ ((2 : ℝ) / 15 + γ) ≤ (H : ℝ) := by
    have h1 : (Y : ℝ) ^ ((2 : ℝ) / 15 + γ) ≤ ((X : ℝ) ^ α) ^ ((2 : ℝ) / 15 + γ) :=
      Real.rpow_le_rpow (by positivity) hY_le_rpow (by dsimp [γ]; linarith only [hε])
    have h2 : ((X : ℝ) ^ α) ^ ((2 : ℝ) / 15 + γ) = (X : ℝ) ^ (β - η) := by
      rw [← Real.rpow_mul hXr_pos.le]
      congr 1
      dsimp [η]
      ring
    have h3 : (X : ℝ) ^ (β - η) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ β := by
      rw [Real.rpow_sub hXr_pos]
      have hηp : 0 < (X : ℝ) ^ η := Real.rpow_pos_of_pos hXr_pos _
      rw [div_le_iff₀ hηp]
      nlinarith only [hXη2, Real.rpow_pos_of_pos hXr_pos β]
    linarith only [h1, h2, h3, hH_ge_half]
  have hY_ge_sqrt : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) := by
    have hpow : (X : ℝ) ^ ((1 : ℝ) / 2) * 2 ≤ (X : ℝ) ^ α := by
      calc (X : ℝ) ^ ((1 : ℝ) / 2) * 2
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 15) :=
            mul_le_mul_of_nonneg_left hX15 (by positivity)
        _ = (X : ℝ) ^ (((1 : ℝ) / 2) + ((1 : ℝ) / 15)) := (Real.rpow_add hXr_pos _ _).symm
        _ = (X : ℝ) ^ ((17 : ℝ) / 30) := by norm_num
        _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hXr1 (by dsimp [α]; linarith only [hε])
    linarith only [hpow, hY_ge_half]
  have hlogY_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXr_pos _) hY_ge_sqrt
    rw [Real.log_rpow hXr_pos] at h1
    exact h1
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith only [hlogX_pos, hlogY_ge]
  have hCS := Conjectures.Goldbach.SynthCauchySchwarzAsymmetricGoldbachTransfer
    X Y H (by omega) h2Y_lt_X hH1
  have hVar := hCbound Y H hY16 hH1 hHY hYH_exp
  have hT : |(primeTheta (X - Y) - primeTheta (X - 2 * Y)) - (Y : ℝ)| ≤ (δ / 2) * (Y : ℝ) := by
    rw [primeTheta_eq_chebyshev (X - Y), primeTheta_eq_chebyshev (X - 2 * Y)]
    have herr := theta_interval_err hpsi X Y (by omega) ha30
    have h6 : 6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (δ / 2) * (Y : ℝ) := by
      have hsqX : Real.sqrt (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (X : ℝ)
      have hY17 : (1 / 2 : ℝ) * (X : ℝ) ^ ((17 : ℝ) / 30) ≤ (Y : ℝ) := by
        have hpow : (X : ℝ) ^ ((17 : ℝ) / 30) ≤ (X : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hXr1 (by dsimp [α]; linarith only [hε])
        linarith only [hpow, hY_ge_half]
      calc 6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
          = 6 * (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2 := by rw [hsqX]
        _ ≤ 6 * (X : ℝ) ^ ((1 : ℝ) / 2) * ((δ / 24) * (X : ℝ) ^ ((1 : ℝ) / 15)) := by gcongr
        _ = (δ / 4) * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 15)) := by ring
        _ = (δ / 4) * (X : ℝ) ^ (((1 : ℝ) / 2) + ((1 : ℝ) / 15)) := by
            rw [← Real.rpow_add hXr_pos]
        _ = (δ / 4) * (X : ℝ) ^ ((17 : ℝ) / 30) := by norm_num
        _ = (δ / 2) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((17 : ℝ) / 30)) := by ring
        _ ≤ (δ / 2) * (Y : ℝ) := by gcongr
    exact herr.trans h6
  exact combine_bounds (Nat.cast_nonneg Y) (Nat.cast_nonneg H) hδ hC hlogX_pos hlogY_pos
    hlogY_ge hlogC hCS hVar hT

end SynthGm24Asym17over225

theorem Conjectures.Goldbach.SynthGm24AsymmetricShortGoldbachAsymptotic17over225 : (letI := Classical.propDecidable;
∀ (ε δ : ℝ), 0 < ε → ε < (1 : ℝ) / 10 → 0 < δ →
  ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
    ∀ (X : ℕ), X₀ ≤ X →
      let Y : ℕ := Nat.floor ((X : ℝ) ^ (((17 : ℝ) / 30) + ε / 2));
      let H : ℕ := Nat.floor ((X : ℝ) ^ (((17 : ℝ) / 225) + ε));
      let W : ℝ :=
        ∑ p₁ ∈ (Finset.Ioc (X - 2 * Y) (X - Y)).filter Nat.Prime,
          ∑ p₂ ∈ (Finset.Ioc (X - p₁) (X - p₁ + H)).filter Nat.Prime,
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ);
      |W - (Y : ℝ) * (H : ℝ)| ≤ δ * (Y : ℝ) * (H : ℝ)) :=
  SynthGm24Asym17over225.main_of_inputs
    (fun t ht => (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis t ht).le)
    Conjectures.Goldbach.SynthGm24ShortIntervalPntL2Variance2over15
