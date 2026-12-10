import Conjectures.Cuts.Task31e1f893f221331ee19710f3

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)
open PSScratch.TypeI (typeI_method1_inner weyl_A_process_sum_m)
open PSScratch.CompensatedPowerBound (conj_eK)

/-! The analytic estimates below use the verified BF inner-sum bounds.
The Weyl argument follows the public proof of PSScratch.TypeIBeta.bf_prop3_beta
in Task31e1f893f221331ee19710f3. Its exponent comparisons are redone
with a variable saving d in the interval 23/27 < g ≤ 9/10. -/

private lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((j : ℝ)) ^ (-(1 : ℝ) / 2) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsq_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
      have hdiff : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
        rw [eq_div_iff hsq_pos.ne']
        have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1.le
        have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        push_cast at hsq1 ⊢; nlinarith
      rw [hdiff, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hk1.le, ← Real.sqrt_eq_rpow]
      have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)
        linarith
      calc
        (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ = 2 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hk1).ne']
        _ ≤ 2 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) hsq_pos hle
        _ = 2 * (1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by ring
    linarith

set_option maxHeartbeats 1200000 in
theorem typeI_weighted_cutoff {g d : ℝ} (hgmax : g ≤ 9/10) (hd : 0 < d)
    (hmargin : 100*d ≤ 27*g-23)
    :
    ∃ C X0 : ℝ, 0 < C ∧ 16 ≤ X0 ∧
      ∀ {x α β u : ℝ} {H M : ℕ} (x' : ℕ → ℝ),
        X0 ≤ x → 0 ≤ u → u ≤ 1 →
        1 ≤ H → (H : ℝ) ≤ x ^ (1 - g + 2*d) →
        1 ≤ M → (M : ℝ) ≤ x ^ (1 - 4 * (1 - g) - 20*d) →
        (∀ h ∈ Finset.Ico H (2 * H), x ≤ x' h ∧ x' h ≤ 2 * x) →
        ∀ (a : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) →
        min 1 (x ^ (1 - g) / (H : ℝ)) *
          ∑ h ∈ Finset.Ico H (2 * H),
            ‖∑ m ∈ Finset.Ioc M (2 * M), a m *
              ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
                eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)‖ ≤
          C * x ^ (1 - 3*d : ℝ) := by
  set γ : ℝ := 1 - g
  have hγ0 : 0 < γ := by linarith
  have hγlower : 1/10 ≤ γ := by linarith
  have hγ1 : γ < 4/27 := by linarith
  have hg_hi : g < 1 := by linarith
  have hg0 : 0 < g := by linarith
  obtain ⟨C2, hC2_pos, hM2⟩ := PSScratch.TypeIMethod2.typeI_method2_inner hg0 hg_hi
  let C1 : ℝ := 256 + 64 / Real.sqrt (g * (1 - g))
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  let X0 : ℝ := max 16 ((128 : ℝ) ^ (2000 : ℕ))
  let C_main : ℝ := 16 * C1 + 64 + 32 * Real.sqrt (16 + 16 * C2 * (4 + 8000))
  refine ⟨C_main, X0, by dsimp [C_main]; positivity, le_max_left _ _, ?_⟩
  intro x α β u H M x' hx hu0 hu1 hH hH_hi hM hM_hi hx' a ha
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hHr : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hx_tiny : 128 ≤ x ^ ((1 : ℝ) / 2000) := by
    have h128 : (128 : ℝ) ^ (2000 : ℕ) ≤ x := (le_max_right _ _).trans hx
    calc
      (128 : ℝ) = ((128 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h128 (by norm_num)
  have hW_def : 0 ≤ min 1 (x ^ γ / (H : ℝ)) := le_min (by norm_num) (by positivity)
  have hW_H : min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) ≤ x ^ γ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hW_sqH : min 1 (x ^ γ / (H : ℝ)) * Real.sqrt (H : ℝ) ≤ x ^ (γ / 2) := by
    by_cases hHγ : (H : ℝ) ≤ x ^ γ
    · calc
        min 1 (x ^ γ / (H : ℝ)) * Real.sqrt (H : ℝ) ≤ 1 * Real.sqrt (H : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = Real.sqrt (H : ℝ) := one_mul _
        _ ≤ Real.sqrt (x ^ γ) := Real.sqrt_le_sqrt hHγ
        _ = x ^ (γ / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 1; ring
    · push Not at hHγ
      have hsq : Real.sqrt (x ^ γ) ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt hHγ.le
      calc
        min 1 (x ^ γ / (H : ℝ)) * Real.sqrt (H : ℝ) ≤ (x ^ γ / (H : ℝ)) * Real.sqrt (H : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = x ^ γ / Real.sqrt (H : ℝ) := by
            have hsqH : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt (by positivity)
            field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (H : ℝ))).ne']; linarith
        _ ≤ x ^ γ / Real.sqrt (x ^ γ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ = Real.sqrt (x ^ γ) := by
            have hsqx : Real.sqrt (x ^ γ) * Real.sqrt (x ^ γ) = x ^ γ := Real.mul_self_sqrt (by positivity)
            field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < x ^ γ)).ne']; linarith
        _ = x ^ (γ / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 1; ring
  have hM_x8 : (2 * (M : ℝ)) ≤ x / 4 := by
    have h1 : (M : ℝ) ≤ x ^ (1 - 1 / 2000 : ℝ) :=
      hM_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    rw [Real.rpow_sub hxpos, Real.rpow_one] at h1
    have h3 : x / x ^ ((1 : ℝ) / 2000) ≤ x / 128 := div_le_div_of_nonneg_left hxpos.le (by norm_num) hx_tiny
    linarith
  by_cases hMsmall : (M:ℝ) < x^((1:ℝ)/3)
  · 
    have hper_h : ∀ h ∈ Finset.Ico H (2 * H),
        ‖∑ m ∈ Finset.Ioc M (2 * M), a m *
          ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
            eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)‖ ≤
        x^((1:ℝ)/3) * C1 * (Real.sqrt (2 * (H : ℝ)) * x ^ (g / 2) + (1 / Real.sqrt (H : ℝ)) * x ^ (1 - g / 2)) := by
      intro h hh
      have hh1 : (H : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh).1
      have hh2 : (h : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh).2.le
      have hxh := hx' h hh
      refine (norm_sum_le _ _).trans ?_
      have hper_m : ∀ m ∈ Finset.Ioc M (2 * M),
          ‖a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
            eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)‖ ≤
          C1 * (Real.sqrt (2 * (H : ℝ)) * x ^ (g / 2) + (1 / Real.sqrt (H : ℝ)) * x ^ (1 - g / 2)) := by
        intro m hm
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        have hm2 : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).2
        have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)).trans ?_
        rw [one_mul]
        have hrew : ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
              eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g) =
            ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
              eK ((α + β / (m : ℝ)) * (m : ℝ) * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g) := by
          refine Finset.sum_congr rfl fun n _ => by congr 1; field_simp [(by positivity : (m : ℝ) ≠ 0)]
        rw [hrew]
        have hab : ⌊x / (m : ℝ)⌋₊ ≤ ⌊x' h / (m : ℝ)⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right hxh.1 (by positivity))
        have ha_lo : x / (2 * (m : ℝ)) ≤ (⌊x / (m : ℝ)⌋₊ : ℝ) := by
          have h1 : x / (m : ℝ) - 1 < (⌊x / (m : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / (m : ℝ))]
          have h2 : (1 : ℝ) ≤ x / (2 * (m : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
          have h3 : x / (m : ℝ) = 2 * (x / (2 * (m : ℝ))) := by ring
          linarith
        have hb_hi : (⌊x' h / (m : ℝ)⌋₊ : ℝ) ≤ 2 * x / (m : ℝ) :=
          (Nat.floor_le (div_nonneg (by linarith [hxh.1]) (by positivity))).trans
            (div_le_div_of_nonneg_right hxh.2 (by positivity))
        have hm1_bd := typeI_method1_inner (α := α + β / (m : ℝ)) hg0 hg_hi hu0 hu1 hx16
          (hH.trans (Finset.mem_Ico.mp hh).1) hm1 hab ha_lo hb_hi (by linarith)
        refine hm1_bd.trans (mul_le_mul_of_nonneg_left ?_ hC1_pos.le)
        gcongr
        calc Real.sqrt (H : ℝ) ≤ Real.sqrt (h : ℝ) * 1 := by rw [mul_one]; exact Real.sqrt_le_sqrt hh1
          _ ≤ Real.sqrt (h : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_pos (by positivity)
      calc
        _ ≤ ∑ _m ∈ Finset.Ioc M (2 * M), _ := Finset.sum_le_sum hper_m
        _ = (M : ℝ) * _ := by rw [Finset.sum_const, Nat.card_Ioc, show 2 * M - M = M by omega, nsmul_eq_mul]
        _ ≤ x^((1:ℝ)/3) * _ := mul_le_mul_of_nonneg_right hMsmall.le (by positivity)
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hper_h
    rw [Finset.sum_const, Nat.card_Ico, show 2 * H - H = H by omega, nsmul_eq_mul] at hsum
    have h1 : min 1 (x ^ γ / (H : ℝ)) * ((H : ℝ) * (x^((1:ℝ)/3) * C1 * (Real.sqrt (2 * (H : ℝ)) * x ^ (g / 2) +
          (1 / Real.sqrt (H : ℝ)) * x ^ (1 - g / 2)))) ≤
        16 * C1 * x ^ (1 - 3*d : ℝ) := by
      have hterm1 : min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) * (Real.sqrt (2 * (H : ℝ)) * x ^ (g / 2)) ≤
          2 * x ^ (1 - 3*d - 1/3 : ℝ) := by
        have hsq2H : Real.sqrt (2 * (H : ℝ)) ≤ 2 * x ^ ((γ + 2*d) / 2) := by
          rw [Real.sqrt_mul (by norm_num)]
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hsqH : Real.sqrt (H : ℝ) ≤ x ^ ((γ + 2*d) / 2) := by
            calc Real.sqrt (H : ℝ) ≤ Real.sqrt (x ^ (γ + 2*d)) := Real.sqrt_le_sqrt hH_hi
              _ = x ^ ((γ + 2*d) / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 1; ring
          exact mul_le_mul hsq2 hsqH (by positivity) (by norm_num)
        calc
          _ ≤ x ^ γ * (2 * x ^ ((γ + 2*d) / 2) * x ^ (g / 2)) :=
              mul_le_mul hW_H (mul_le_mul_of_nonneg_right hsq2H (by positivity)) (by positivity) (by positivity)
          _ = 2 * (x ^ γ * x ^ ((γ + 2*d) / 2) * x ^ (g / 2)) := by ring
          _ = 2 * x ^ (γ + (γ + 2*d) / 2 + g / 2) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          _ ≤ 2 * x ^ (1 - 3*d - 1/3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
      have hterm2 : min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) * ((1 / Real.sqrt (H : ℝ)) * x ^ (1 - g / 2)) ≤
          x ^ (1 - 3*d - 1/3 : ℝ) := by
        have hrew : min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) * ((1 / Real.sqrt (H : ℝ)) * x ^ (1 - g / 2)) =
            (min 1 (x ^ γ / (H : ℝ)) * Real.sqrt (H : ℝ)) * x ^ (1 - g / 2) := by
          have hsqH : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt (by positivity)
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (H : ℝ))).ne']; linarith
        rw [hrew]
        calc
          _ ≤ x ^ (γ / 2) * x ^ (1 - g / 2) := mul_le_mul_of_nonneg_right hW_sqH (by positivity)
          _ = x ^ (γ / 2 + (1 - g / 2)) := (Real.rpow_add hxpos _ _).symm
          _ ≤ x ^ (1 - 3*d - 1/3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hterm := add_le_add hterm1 hterm2
      have hterm' := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ x^((1:ℝ)/3)*C1)
      have hmer : x^((1:ℝ)/3)*x^(1-3*d-1/3) = x^(1-3*d) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have hposX : 0 ≤ C1 * x ^ (1 - 3*d : ℝ) := by positivity
      rw [← hmer] at hposX ⊢
      linarith only [hterm',hposX]
    have hC_ge : 16 * C1 ≤ C_main := by
      dsimp [C_main]; linarith [show 0 ≤ 64 + 32 * Real.sqrt (16 + 16 * C2 * (4 + 8000)) by positivity]
    exact (mul_le_mul_of_nonneg_left hsum hW_def).trans (h1.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity)))
  · 
    push Not at hMsmall
    have hM4 : 4 ≤ M := by
      have hle := (hx_tiny.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1:ℝ)/2000 ≤ 1/3))).trans hMsmall
      exact_mod_cast (show (4:ℝ) ≤ M by linarith)

    let J_real : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ (-(1 : ℝ) / 2) * x ^ (1 - g / 2)
    have hJr_ge4 : 4 ≤ J_real := by
      dsimp [J_real]
      have hH_pow : x ^ (-(γ + 2*d) / 2) ≤ (H : ℝ) ^ (-(1 : ℝ) / 2) := by
        calc
          x ^ (-(γ + 2*d) / 2) = (x ^ (γ + 2*d)) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hxpos.le]; congr 1; ring
          _ ≤ (H : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos (by positivity) hH_hi (by norm_num)
      have hM_pow : x ^ (-(1 - 4 * γ - 20*d) / 2) ≤ (M : ℝ) ^ (-(1 : ℝ) / 2) := by
        calc
          x ^ (-(1 - 4 * γ - 20*d) / 2) = (x ^ (1 - 4 * γ - 20*d)) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hxpos.le]; congr 1; ring
          _ ≤ (M : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos (by positivity) hM_hi (by norm_num)
      calc
        (4 : ℝ) ≤ 128 := by norm_num
        _ ≤ x ^ ((1 : ℝ) / 2000) := hx_tiny
        _ ≤ x ^ (-(γ + 2*d) / 2 + -(1 - 4 * γ - 20*d) / 2 + (1 - g / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x ^ (-(γ + 2*d) / 2) * x ^ (-(1 - 4 * γ - 20*d) / 2) * x ^ (1 - g / 2) := by
            rw [Real.rpow_add hxpos, Real.rpow_add hxpos]
        _ ≤ (H : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ (-(1 : ℝ) / 2) * x ^ (1 - g / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hH_pow hM_pow (by positivity) (by positivity)) (by positivity)
    let J : ℕ := ⌊J_real⌋₊
    have hJ_ge2 : 2 ≤ J := Nat.le_floor (by rw [Nat.cast_ofNat]; linarith)
    have hJ_le : (J : ℝ) ≤ J_real := Nat.floor_le (by linarith)
    have hJ_lo : J_real / 2 ≤ (J : ℝ) := by
      have : J_real - 1 < (J : ℝ) := by dsimp [J]; linarith [Nat.lt_floor_add_one J_real]
      linarith
    have h64MJ : 64 * (M : ℝ) * (J : ℝ) ≤ x := by
      have hMJ : (M : ℝ) * J_real ≤ x ^ (1 - 1 / 2000 : ℝ) := by
        dsimp [J_real]
        have hH1 : (H : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hHr (by norm_num)
        have hM_eq : (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ ((1 : ℝ) / 2) := by
          calc (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
            _ = (M : ℝ) ^ (1 + -(1 : ℝ) / 2) := (Real.rpow_add (by positivity) _ _).symm
            _ = (M : ℝ) ^ ((1 : ℝ) / 2) := by congr 1; ring
        have hM_sq : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ x ^ ((1 - 4 * γ - 20*d) / 2) := by
          calc (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (x ^ (1 - 4 * γ - 20*d)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hM_hi (by norm_num)
            _ = x ^ ((1 - 4 * γ - 20*d) / 2) := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
        calc
          (M : ℝ) * ((H : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ (-(1 : ℝ) / 2) * x ^ (1 - g / 2))
            = (H : ℝ) ^ (-(1 : ℝ) / 2) * ((M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2)) * x ^ (1 - g / 2) := by ring
          _ ≤ 1 * x ^ ((1 - 4 * γ - 20*d) / 2) * x ^ (1 - g / 2) := by
              rw [hM_eq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul hH1 hM_sq (by positivity) (by norm_num)) (by positivity)
          _ = x ^ ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2)) := by rw [one_mul, ← Real.rpow_add hxpos]
          _ ≤ x ^ (1 - 1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hdiv : x ^ (1 - 1 / 2000 : ℝ) ≤ x / 128 := by
        rw [Real.rpow_sub hxpos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hxpos.le (by norm_num) hx_tiny
      have h1 : (M : ℝ) * (J : ℝ) ≤ (M : ℝ) * J_real := mul_le_mul_of_nonneg_left hJ_le (by positivity)
      linarith
    have hper_h : ∀ h ∈ Finset.Ico H (2 * H),
        ‖∑ m ∈ Finset.Ioc M (2 * M), a m *
          ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
            eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)‖ ≤
        16 * (M : ℝ) * (J : ℝ) +
        Real.sqrt ((16 + 16 * C2 * (4 + 8000)) *
          ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
           x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
           (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4))) := by
      intro h hh
      have hh1 : (H : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh).1
      have hh2 : (h : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh).2.le
      have hxh := hx' h hh
      by_cases hgap : x' h - x ≤ 8 * (M : ℝ) * (J : ℝ) + 8 * (M : ℝ)
      · refine (norm_sum_le _ _).trans ?_
        have hper_m : ∀ m ∈ Finset.Ioc M (2 * M),
            ‖a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
              eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)‖ ≤ 16 * (J : ℝ) := by
          intro m hm
          have hm1 : (M : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)).trans ?_
          rw [one_mul]
          calc
            _ ≤ ∑ _n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, (1 : ℝ) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by rw [eK_norm])
            _ = ((Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊).card : ℝ) := by simp
            _ ≤ x' h / (m : ℝ) - x / (m : ℝ) + 1 := by
                rw [Nat.card_Ioc]
                have hfl : ⌊x / (m : ℝ)⌋₊ ≤ ⌊x' h / (m : ℝ)⌋₊ :=
                  Nat.floor_mono (div_le_div_of_nonneg_right hxh.1 (by positivity))
                rw [Nat.cast_sub hfl]
                have h1 : (⌊x' h / (m : ℝ)⌋₊ : ℝ) ≤ x' h / (m : ℝ) :=
                  Nat.floor_le (div_nonneg (by linarith [hxh.1]) (by positivity))
                have h2 : x / (m : ℝ) - 1 < (⌊x / (m : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / (m : ℝ))]
                linarith
            _ = (x' h - x) / (m : ℝ) + 1 := by ring
            _ ≤ (8 * (M : ℝ) * (J : ℝ) + 8 * (M : ℝ)) / (M : ℝ) + 1 := by gcongr
            _ = 8 * (J : ℝ) + 9 := by field_simp [(by positivity : (M : ℝ) ≠ 0)]; ring
            _ ≤ 16 * (J : ℝ) := by have : (2 : ℝ) ≤ (J : ℝ) := (by exact_mod_cast hJ_ge2); linarith
        have htriv : ∑ m ∈ Finset.Ioc M (2 * M),
              ‖a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊,
                eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)‖ ≤
            16 * (M : ℝ) * (J : ℝ) := by
          calc _ ≤ ∑ _m ∈ Finset.Ioc M (2 * M), (16 * (J : ℝ)) := Finset.sum_le_sum hper_m
            _ = (M : ℝ) * (16 * (J : ℝ)) := by rw [Finset.sum_const, Nat.card_Ioc, show 2 * M - M = M by omega, nsmul_eq_mul]
            _ = 16 * (M : ℝ) * (J : ℝ) := by ring
        linarith only [htriv, Real.sqrt_nonneg ((16 + 16 * C2 * (4 + 8000)) *
          ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
           x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
           (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4)))]
      · push Not at hgap
        let z : ℕ → ℕ → ℂ := fun m n => eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)
        let L : ℕ := ⌊2 * x / (M : ℝ)⌋₊
        have hL_le : (L : ℝ) ≤ 2 * x / (M : ℝ) := Nat.floor_le (by positivity)
        have hL_ge : (J : ℝ) ≤ (L : ℝ) := by
          have h1 : (J : ℝ) ≤ 2 * x / (M : ℝ) - 1 := by
            have hJa : (J : ℝ) ≤ x / (64 * (M : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
            have h1a : (1 : ℝ) ≤ x / (M : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
            have heq1 : x / (64 * (M : ℝ)) = (1 / 64) * (x / (M : ℝ)) := by ring
            have heq2 : 2 * x / (M : ℝ) = 2 * (x / (M : ℝ)) := by ring
            linarith only [hJa, h1a, heq1, heq2]
          have h2 : 2 * x / (M : ℝ) - 1 < (L : ℝ) := by dsimp [L]; linarith [Nat.lt_floor_add_one (2 * x / (M : ℝ))]
          linarith
        have hL_bound : ∀ m ∈ Finset.Ioc M (2 * M), ⌊x' h / (m : ℝ)⌋₊ - ⌊x / (m : ℝ)⌋₊ ≤ L := by
          intro m hm
          have hm1 : (M : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1
          exact (Nat.sub_le _ _).trans (Nat.floor_mono
            ((div_le_div_of_nonneg_right hxh.2 (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hm1.le)))
        have hCS : ‖∑ m ∈ Finset.Ioc M (2 * M), a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, z m n‖ ^ 2 ≤
            (M : ℝ) * ∑ m ∈ Finset.Ioc M (2 * M), ‖∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, z m n‖ ^ 2 := by
          have h1 : ‖∑ m ∈ Finset.Ioc M (2 * M), a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, z m n‖ ≤
              ∑ m ∈ Finset.Ioc M (2 * M), ‖∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, z m n‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)).trans (by rw [one_mul])
          have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc M (2 * M))
            (f := fun m => ‖∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, z m n‖)
          rw [Nat.card_Ioc, show 2 * M - M = M by omega] at h2
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
        have hWeyl := weyl_A_process_sum_m (S := Finset.Ioc M (2 * M))
          (fun m => ⌊x / (m : ℝ)⌋₊) (fun m => ⌊x' h / (m : ℝ)⌋₊) L J (by omega) hL_bound z (fun _ _ => eK_norm _)
        have hj_bd : ∀ j ∈ Finset.Icc 1 (J - 1),
            ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ (⌊x' h / (m : ℝ)⌋₊ - j),
              z m (n + j) * starRingEnd ℂ (z m n)‖ ≤
            C2 * ((2 * (H : ℝ)) * (J : ℝ) * (M : ℝ) * x ^ (g - 1) +
                  (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000) +
                  ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * (j : ℝ) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)) := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjJ : j ≤ J := by have := (Finset.mem_Icc.mp hj).2; omega
          have hjr : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
          have hshift_eq : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ (⌊x' h / (m : ℝ)⌋₊ - j),
              z m (n + j) * starRingEnd ℂ (z m n) =
              eK (β * (j : ℝ)) * eK (α * (j : ℝ) * (m : ℝ) +
                (h : ℝ) * (((m : ℝ) * ((n : ℝ) + (j : ℝ)) + u) ^ g - ((m : ℝ) * (n : ℝ) + u) ^ g)) := by
            intro m _ n _
            dsimp [z]
            rw [conj_eK, ← eK_add, ← eK_add]
            congr 1; push_cast; ring
          have hrew_sum : ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ (⌊x' h / (m : ℝ)⌋₊ - j),
                z m (n + j) * starRingEnd ℂ (z m n) =
              eK (β * (j : ℝ)) * ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ (⌊x' h / (m : ℝ)⌋₊ - j),
                eK (α * (j : ℝ) * (m : ℝ) +
                  (h : ℝ) * (((m : ℝ) * ((n : ℝ) + (j : ℝ)) + u) ^ g - ((m : ℝ) * (n : ℝ) + u) ^ g)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n hn => hshift_eq m hm n hn
          rw [hrew_sum, norm_mul, eK_norm, one_mul]
          have h64Mj : 64 * (M : ℝ) * (j : ℝ) ≤ x :=
            (mul_le_mul_of_nonneg_left hjr (by positivity)).trans h64MJ
          have hgapj : 8 * (M : ℝ) * (j : ℝ) + 8 * (M : ℝ) ≤ x' h - x := by
            have hmj := mul_le_mul_of_nonneg_left hjr (show 0 ≤ 8 * (M : ℝ) by positivity)
            linarith only [hmj, hgap]
          have hM2_res := hM2 (α := α) hx16 hxh.1 hxh.2 hu0 hu1 (hH.trans (Finset.mem_Ico.mp hh).1) hj1 hM4 h64Mj hgapj
          refine hM2_res.trans (mul_le_mul_of_nonneg_left ?_ hC2_pos.le)
          have ht1 : (h : ℝ) * (j : ℝ) * (M : ℝ) * x ^ (g - 1) ≤ (2 * (H : ℝ)) * (J : ℝ) * (M : ℝ) * x ^ (g - 1) := by gcongr
          have ht2 : (M : ℝ) * (1 + Real.log (2 * (h : ℝ) * (j : ℝ) * (M : ℝ) ^ 2 * x ^ (g - 2) + 2)) ≤
              (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000) := by
            have harg : 2 * (h : ℝ) * (j : ℝ) * (M : ℝ) ^ 2 * x ^ (g - 2) + 2 ≤ 4 * x ^ (4 : ℕ) := by
              have h1 : (h : ℝ) ≤ 2 * x := by
                have : (H : ℝ) ≤ x := hH_hi.trans
                  ((Real.rpow_le_rpow_of_exponent_le hx1 (show γ + 2*d ≤ (1 : ℝ) by linarith)).trans (by rw [Real.rpow_one]))
                linarith
              have h4 : x ^ (g - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
              have h5 : 2 * (h : ℝ) * ((M : ℝ) * (j : ℝ)) * (M : ℝ) * x ^ (g - 2) ≤ 2 * (2 * x) * x * x * 1 := by
                have h2 : (M : ℝ) * (j : ℝ) ≤ x := by linarith
                have h3 : (M : ℝ) ≤ x := by linarith
                gcongr
              have h6 : 4 * x ^ (3 : ℕ) + 2 ≤ 4 * x ^ (4 : ℕ) := by
                have hx3 : 1 ≤ x ^ (3 : ℕ) := one_le_pow₀ hx1
                have hx4 : x ^ (4 : ℕ) = x * x ^ (3 : ℕ) := by ring
                nlinarith only [hx16, hx3, hx4]
              have heq5 : 2 * (2 * x) * x * x * 1 = 4 * x ^ (3 : ℕ) := by ring
              have heqL : 2 * (h : ℝ) * (j : ℝ) * (M : ℝ) ^ 2 * x ^ (g - 2) =
                  2 * (h : ℝ) * ((M : ℝ) * (j : ℝ)) * (M : ℝ) * x ^ (g - 2) := by ring
              linarith only [h5, h6, heq5, heqL]
            have hlog_le : 1 + Real.log (2 * (h : ℝ) * (j : ℝ) * (M : ℝ) ^ 2 * x ^ (g - 2) + 2) ≤
                (4 + 8000) * x ^ ((1 : ℝ) / 2000) := by
              have hlog4 : Real.log 4 ≤ 3 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]
                have h1e := Real.add_one_le_exp (1 : ℝ)
                have h3e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
                nlinarith only [h1e, h3e]
              have hlogx : Real.log x ≤ 2000 * x ^ ((1 : ℝ) / 2000) := by
                have h1 : Real.log (x ^ ((1 : ℝ) / 2000)) ≤ x ^ ((1 : ℝ) / 2000) := by
                  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 2000))]
                rw [Real.log_rpow hxpos] at h1; linarith
              have h1 : Real.log (2 * (h : ℝ) * (j : ℝ) * (M : ℝ) ^ 2 * x ^ (g - 2) + 2) ≤ 3 + 4 * Real.log x := by
                calc
                  _ ≤ Real.log (4 * x ^ (4 : ℕ)) := Real.log_le_log (by positivity) harg
                  _ = Real.log 4 + Real.log (x ^ (4 : ℕ)) := Real.log_mul (by norm_num) (by positivity)
                  _ = Real.log 4 + 4 * Real.log x := by rw [Real.log_pow]; norm_num
                  _ ≤ 3 + 4 * Real.log x := by linarith
              have hxpow_ge1 : 1 ≤ x ^ ((1 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
              linarith only [h1, hlogx, hxpow_ge1]
            calc
              (M : ℝ) * (1 + Real.log (2 * (h : ℝ) * (j : ℝ) * (M : ℝ) ^ 2 * x ^ (g - 2) + 2))
                ≤ (M : ℝ) * ((4 + 8000) * x ^ ((1 : ℝ) / 2000)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
              _ = (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000) := by ring
          have ht3 : ((h : ℝ) * (j : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2) ≤
              ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * (j : ℝ) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2) := by
            have h1 : ((h : ℝ) * (j : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) ≤ ((H : ℝ) * (j : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
            have h2 : ((H : ℝ) * (j : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) =
                ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * (j : ℝ) ^ (-(1 : ℝ) / 2) := by
              rw [show (H : ℝ) * (j : ℝ) * (M : ℝ) = ((H : ℝ) * (M : ℝ)) * (j : ℝ) by ring,
                Real.mul_rpow (by positivity) (by positivity)]
            rw [h2] at h1
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith only [ht1, ht2, ht3]
        have hsum_j : ∑ j ∈ Finset.Icc 1 (J - 1),
              ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ (⌊x' h / (m : ℝ)⌋₊ - j),
                z m (n + j) * starRingEnd ℂ (z m n)‖ ≤
            C2 * (2 * (H : ℝ) * (J : ℝ) ^ 2 * (M : ℝ) * x ^ (g - 1) +
                  (J : ℝ) * (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000) +
                  2 * Real.sqrt (J : ℝ) * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)) := by
          calc
            _ ≤ ∑ j ∈ Finset.Icc 1 (J - 1), _ := Finset.sum_le_sum hj_bd
            _ = C2 * (((J - 1 : ℕ) : ℝ) * ((2 * (H : ℝ)) * (J : ℝ) * (M : ℝ) * x ^ (g - 1) +
                      (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000)) +
                      ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2) *
                        ∑ j ∈ Finset.Icc 1 (J - 1), ((j : ℝ)) ^ (-(1 : ℝ) / 2)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                  show J - 1 + 1 - 1 = J - 1 by omega, nsmul_eq_mul]
                congr 1; congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ ≤ C2 * ((J : ℝ) * ((2 * (H : ℝ)) * (J : ℝ) * (M : ℝ) * x ^ (g - 1) +
                      (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000)) +
                      ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2) * (2 * Real.sqrt (J : ℝ))) := by
                refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC2_pos.le
                · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le J 1) (by positivity)
                · refine mul_le_mul_of_nonneg_left ((sum_inv_sqrt_le (J - 1)).trans ?_) (by positivity)
                  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le J 1)) (by norm_num)
            _ = _ := by ring
        have hsq_bd : ‖∑ m ∈ Finset.Ioc M (2 * M), a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, z m n‖ ^ 2 ≤
            (16 + 16 * C2 * (4 + 8000)) *
              ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
               x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
               (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4)) := by
          have hfac : (M : ℝ) * (((L : ℝ) + (J : ℝ)) / (J : ℝ)) ≤ 4 * x / (J : ℝ) := by
            have h1 : (L : ℝ) + (J : ℝ) ≤ 4 * x / (M : ℝ) := by
              have h4 : 2 * x / (M : ℝ) + 2 * x / (M : ℝ) = 4 * x / (M : ℝ) := by ring
              linarith only [hL_le, hL_ge, h4]
            calc
              (M : ℝ) * (((L : ℝ) + (J : ℝ)) / (J : ℝ)) ≤ (M : ℝ) * ((4 * x / (M : ℝ)) / (J : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity)
              _ = 4 * x / (J : ℝ) := by field_simp [(by positivity : (M : ℝ) ≠ 0)]
          have hML : ((Finset.Ioc M (2 * M)).card : ℝ) * (L : ℝ) ≤ 2 * x := by
            rw [Nat.card_Ioc, show 2 * M - M = M by omega]
            calc (M : ℝ) * (L : ℝ) ≤ (M : ℝ) * (2 * x / (M : ℝ)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
              _ = 2 * x := by field_simp [(by positivity : (M : ℝ) ≠ 0)]
          have hStep1 : ‖∑ m ∈ Finset.Ioc M (2 * M), a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊x' h / (m : ℝ)⌋₊, z m n‖ ^ 2 ≤
              8 * x ^ 2 / (J : ℝ) +
              8 * C2 * (2 * (H : ℝ) * (J : ℝ) * (M : ℝ) * x ^ g +
                        (M : ℝ) * (4 + 8000) * x ^ (1 + 1 / 2000 : ℝ) +
                        2 * (x / Real.sqrt (J : ℝ)) * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)) := by
            have hcomb := hCS.trans (mul_le_mul_of_nonneg_left hWeyl (by positivity))
            have h2 : (M : ℝ) * ((((L : ℝ) + (J : ℝ)) / (J : ℝ)) *
                  (((Finset.Ioc M (2 * M)).card : ℝ) * (L : ℝ) +
                   2 * ∑ j ∈ Finset.Icc 1 (J - 1),
                     ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ (⌊x' h / (m : ℝ)⌋₊ - j),
                       z m (n + j) * starRingEnd ℂ (z m n)‖)) ≤
                (4 * x / (J : ℝ)) * (2 * x + 2 * (C2 * (2 * (H : ℝ) * (J : ℝ) ^ 2 * (M : ℝ) * x ^ (g - 1) +
                  (J : ℝ) * (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000) +
                  2 * Real.sqrt (J : ℝ) * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)))) := by
              rw [← mul_assoc]
              exact mul_le_mul hfac (add_le_add hML (mul_le_mul_of_nonneg_left hsum_j (by norm_num))) (by positivity) (by positivity)
            refine hcomb.trans (h2.trans (le_of_eq ?_))
            have hxxg : x * x ^ (g - 1) = x ^ g := by
              calc x * x ^ (g - 1) = x ^ (1 : ℝ) * x ^ (g - 1) := by rw [Real.rpow_one]
                _ = x ^ (1 + (g - 1)) := (Real.rpow_add hxpos _ _).symm
                _ = x ^ g := by congr 1; ring
            have hxx2000 : x * x ^ ((1 : ℝ) / 2000) = x ^ (1 + 1 / 2000 : ℝ) := by
              calc x * x ^ ((1 : ℝ) / 2000) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2000) := by rw [Real.rpow_one]
                _ = x ^ (1 + 1 / 2000 : ℝ) := (Real.rpow_add hxpos _ _).symm
            have hsqJ : Real.sqrt (J : ℝ) / (J : ℝ) = 1 / Real.sqrt (J : ℝ) := by
              have hsq : Real.sqrt (J : ℝ) * Real.sqrt (J : ℝ) = (J : ℝ) := Real.mul_self_sqrt (by positivity)
              field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (J : ℝ))).ne']; linarith
            calc
              (4 * x / (J : ℝ)) * (2 * x + 2 * (C2 * (2 * (H : ℝ) * (J : ℝ) ^ 2 * (M : ℝ) * x ^ (g - 1) +
                  (J : ℝ) * (M : ℝ) * (4 + 8000) * x ^ ((1 : ℝ) / 2000) +
                  2 * Real.sqrt (J : ℝ) * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2))))
                = 8 * x ^ 2 / (J : ℝ) + 8 * C2 *
                    (2 * (H : ℝ) * (J : ℝ) * (M : ℝ) * (x * x ^ (g - 1)) +
                     (M : ℝ) * (4 + 8000) * (x * x ^ ((1 : ℝ) / 2000)) +
                     2 * (x * (Real.sqrt (J : ℝ) / (J : ℝ))) * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)) := by
                  field_simp [(by positivity : (J : ℝ) ≠ 0)]; ring
              _ = _ := by rw [hxxg, hxx2000, hsqJ]; ring
          have hDiag : 8 * x ^ 2 / (J : ℝ) ≤ 16 * ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2)) := by
            calc
              8 * x ^ 2 / (J : ℝ) ≤ 8 * x ^ 2 / (J_real / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_lo
              _ = 16 * (x ^ 2 / J_real) := by ring
              _ = 16 * ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2)) := by
                  congr 1; dsimp [J_real]
                  have hHinv : 1 / (H : ℝ) ^ (-(1 : ℝ) / 2) = (H : ℝ) ^ ((1 : ℝ) / 2) := by
                    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), one_div, inv_inv]
                  have hMinv : 1 / (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ ((1 : ℝ) / 2) := by
                    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), one_div, inv_inv]
                  have hxdiv : x ^ 2 / x ^ (1 - g / 2) = x ^ (3 / 2 - γ / 2) := by
                    rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hxpos]; congr 1; push_cast; linarith
                  calc
                    x ^ 2 / ((H : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ (-(1 : ℝ) / 2) * x ^ (1 - g / 2))
                      = (1 / (H : ℝ) ^ (-(1 : ℝ) / 2)) * (1 / (M : ℝ) ^ (-(1 : ℝ) / 2)) * (x ^ 2 / x ^ (1 - g / 2)) := by ring
                    _ = _ := by rw [hHinv, hMinv, hxdiv]
          have hOff1 : 2 * (H : ℝ) * (J : ℝ) * (M : ℝ) * x ^ g ≤
              2 * ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2)) := by
            calc
              2 * (H : ℝ) * (J : ℝ) * (M : ℝ) * x ^ g ≤ 2 * (H : ℝ) * J_real * (M : ℝ) * x ^ g := by gcongr
              _ = 2 * ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2)) := by
                  dsimp [J_real]
                  have hH1 : (H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2) = (H : ℝ) ^ ((1 : ℝ) / 2) := by
                    calc (H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2) = (H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
                      _ = (H : ℝ) ^ (1 + -(1 : ℝ) / 2) := (Real.rpow_add (by positivity) _ _).symm
                      _ = _ := by congr 1; ring
                  have hM1 : (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ ((1 : ℝ) / 2) := by
                    calc (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
                      _ = (M : ℝ) ^ (1 + -(1 : ℝ) / 2) := (Real.rpow_add (by positivity) _ _).symm
                      _ = _ := by congr 1; ring
                  have hx1' : x ^ (1 - g / 2) * x ^ g = x ^ (3 / 2 - γ / 2) := by
                    rw [← Real.rpow_add hxpos]; congr 1; linarith
                  calc
                    2 * (H : ℝ) * ((H : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ (-(1 : ℝ) / 2) * x ^ (1 - g / 2)) * (M : ℝ) * x ^ g
                      = 2 * (((H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2)) * ((M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2)) * (x ^ (1 - g / 2) * x ^ g)) := by ring
                    _ = _ := by rw [hH1, hM1, hx1']
          have hOff3 : 2 * (x / Real.sqrt (J : ℝ)) * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2) ≤
              4 * ((H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4)) := by
            have hsq_inv : 1 / Real.sqrt (J : ℝ) ≤ 2 * J_real ^ (-(1 : ℝ) / 2) := by
              have h1 : Real.sqrt (J_real / 2) ≤ Real.sqrt (J : ℝ) := Real.sqrt_le_sqrt hJ_lo
              have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              calc
                1 / Real.sqrt (J : ℝ) ≤ 1 / Real.sqrt (J_real / 2) := one_div_le_one_div_of_le (by positivity) h1
                _ = Real.sqrt 2 / Real.sqrt J_real := by rw [Real.sqrt_div (by linarith), one_div_div]
                _ ≤ 2 / Real.sqrt J_real := div_le_div_of_nonneg_right h2 (by positivity)
                _ = 2 * J_real ^ (-(1 : ℝ) / 2) := by
                    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by linarith)]; ring
            have hJr_neg : J_real ^ (-(1 : ℝ) / 2) =
                (H : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) * x ^ (-(1 - g / 2) / 2) := by
              dsimp [J_real]
              rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul hxpos.le]
              congr 1; congr 1
              · congr 1; ring
              · congr 1; ring
              · congr 1; ring
            calc
              2 * (x / Real.sqrt (J : ℝ)) * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)
                = 2 * (1 / Real.sqrt (J : ℝ)) * (x * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)) := by ring
              _ ≤ 2 * (2 * J_real ^ (-(1 : ℝ) / 2)) * (x * ((H : ℝ) * (M : ℝ)) ^ (-(1 : ℝ) / 2) * x ^ (3 / 2 - g / 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_inv (by norm_num)) (by positivity)
              _ = 4 * ((H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4)) := by
                  rw [hJr_neg, Real.mul_rpow (by positivity) (by positivity)]
                  have hH4 : (H : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ (-(1 : ℝ) / 2) = (H : ℝ) ^ (-(1 : ℝ) / 4) := by
                    rw [← Real.rpow_add (by positivity)]; congr 1; ring
                  have hM4 : (M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ (-(1 : ℝ) / 4) := by
                    rw [← Real.rpow_add (by positivity)]; congr 1; ring
                  have hx4 : x ^ (-(1 - g / 2) / 2) * x * x ^ (3 / 2 - g / 2) = x ^ (7 / 4 + γ / 4) := by
                    calc
                      x ^ (-(1 - g / 2) / 2) * x * x ^ (3 / 2 - g / 2)
                        = x ^ (-(1 - g / 2) / 2) * x ^ (1 : ℝ) * x ^ (3 / 2 - g / 2) := by rw [Real.rpow_one]
                      _ = x ^ (-(1 - g / 2) / 2 + 1 + (3 / 2 - g / 2)) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
                      _ = _ := by congr 1; linarith
                  calc
                    2 * (2 * ((H : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) * x ^ (-(1 - g / 2) / 2))) *
                        (x * ((H : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ (-(1 : ℝ) / 2)) * x ^ (3 / 2 - g / 2))
                      = 4 * (((H : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ (-(1 : ℝ) / 2)) *
                             ((M : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 2)) *
                             (x ^ (-(1 - g / 2) / 2) * x * x ^ (3 / 2 - g / 2))) := by ring
                    _ = _ := by rw [hH4, hM4, hx4]
          have hP1 : 0 ≤ (H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) := by positivity
          have hP2 : 0 ≤ x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) := by positivity
          have hP3 : 0 ≤ (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4) := by positivity
          refine hStep1.trans ?_
          nlinarith only [hDiag, hOff1, hOff3, hC2_pos, hP1, hP2, hP3]
        have hsqrt := Real.sqrt_le_sqrt hsq_bd
        rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
        linarith only [hsqrt, show 0 ≤ 16 * (M : ℝ) * (J : ℝ) by positivity]
    have hsum := Finset.sum_le_sum hper_h
    rw [Finset.sum_const, Nat.card_Ico, show 2 * H - H = H by omega, nsmul_eq_mul] at hsum
    refine (mul_le_mul_of_nonneg_left hsum hW_def).trans ?_
    have hPart1 : min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) * (16 * (M : ℝ) * (J : ℝ)) ≤
        64 * x ^ (1 - 3*d : ℝ) := by
      have h1 : (M : ℝ) * (J : ℝ) ≤ (H : ℝ) ^ (-(1 : ℝ) / 2) * x ^ ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2)) := by
        have hMJ : (M : ℝ) * (J : ℝ) ≤ (M : ℝ) * J_real := mul_le_mul_of_nonneg_left hJ_le (by positivity)
        have hM_eq : (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ ((1 : ℝ) / 2) := by
          calc (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
            _ = (M : ℝ) ^ (1 + -(1 : ℝ) / 2) := (Real.rpow_add (by positivity) _ _).symm
            _ = _ := by congr 1; ring
        have hM_sq : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ x ^ ((1 - 4 * γ - 20*d) / 2) := by
          calc (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (x ^ (1 - 4 * γ - 20*d)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hM_hi (by norm_num)
            _ = x ^ ((1 - 4 * γ - 20*d) / 2) := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
        calc
          (M : ℝ) * (J : ℝ) ≤ (M : ℝ) * J_real := hMJ
          _ = (H : ℝ) ^ (-(1 : ℝ) / 2) * ((M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 2)) * x ^ (1 - g / 2) := by dsimp [J_real]; ring
          _ ≤ (H : ℝ) ^ (-(1 : ℝ) / 2) * x ^ ((1 - 4 * γ - 20*d) / 2) * x ^ (1 - g / 2) := by
              rw [hM_eq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_sq (by positivity)) (by positivity)
          _ = (H : ℝ) ^ (-(1 : ℝ) / 2) * x ^ ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2)) := by
              rw [mul_assoc, ← Real.rpow_add hxpos]
      have hH_rew : (H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2) = Real.sqrt (H : ℝ) := by
        calc (H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2) = (H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (H : ℝ) ^ (1 + -(1 : ℝ) / 2) := (Real.rpow_add (by positivity) _ _).symm
          _ = Real.sqrt (H : ℝ) := by rw [show (1 : ℝ) + -(1 : ℝ) / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
      calc
        min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) * (16 * (M : ℝ) * (J : ℝ))
          ≤ 16 * (min 1 (x ^ γ / (H : ℝ)) * ((H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 2)) *
              x ^ ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2))) := by
            have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * (min 1 (x ^ γ / (H : ℝ)) * (H : ℝ)) by positivity)
            linarith only [this]
        _ = 16 * ((min 1 (x ^ γ / (H : ℝ)) * Real.sqrt (H : ℝ)) * x ^ ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2))) := by
            rw [hH_rew]
        _ ≤ 16 * (x ^ (γ / 2) * x ^ ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW_sqH (by positivity)) (by norm_num)
        _ = 16 * x ^ (γ / 2 + ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2))) := by rw [← Real.rpow_add hxpos]
        _ ≤ 64 * x ^ (1 - 3*d : ℝ) := by
            have hle := Real.rpow_le_rpow_of_exponent_le hx1 (show γ / 2 + ((1 - 4 * γ - 20*d) / 2 + (1 - g / 2)) ≤ 1 - 3*d by linarith)
            have hpos := Real.rpow_pos_of_pos hxpos (1 - 3*d : ℝ)
            linarith only [hle, hpos]
    have hPart2 : (min 1 (x ^ γ / (H : ℝ)) * (H : ℝ)) ^ 2 *
          ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
           x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
           (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4)) ≤
        3 * (x ^ (1 - 3*d : ℝ)) ^ 2 := by
      have hsq_tgt : (x ^ (1 - 3*d : ℝ)) ^ 2 = x ^ (2 - 6*d : ℝ) := by
        rw [sq, ← Real.rpow_add hxpos]; congr 1; ring
      rw [hsq_tgt]
      have hW2 : (min 1 (x ^ γ / (H : ℝ)) * (H : ℝ)) ^ 2 ≤ x ^ (2 * γ) := by
        calc _ ≤ (x ^ γ) ^ 2 := pow_le_pow_left₀ (by positivity) hW_H 2
          _ = x ^ (2 * γ) := by rw [sq, ← Real.rpow_add hxpos]; congr 1; ring
      have hA : (min 1 (x ^ γ / (H : ℝ)) * (H : ℝ)) ^ 2 *
            ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2)) ≤ x ^ (2 - 6*d : ℝ) := by
        have hH12 : (H : ℝ) ^ ((1 : ℝ) / 2) ≤ x ^ ((γ + 2*d) / 2) := by
          calc _ ≤ (x ^ (γ + 2*d)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hH_hi (by norm_num)
            _ = _ := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
        have hM12 : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ x ^ ((1 - 4 * γ - 20*d) / 2) := by
          calc _ ≤ (x ^ (1 - 4 * γ - 20*d)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hM_hi (by norm_num)
            _ = _ := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
        calc
          _ ≤ x ^ (2 * γ) * (x ^ ((γ + 2*d) / 2) * x ^ ((1 - 4 * γ - 20*d) / 2) * x ^ (3 / 2 - γ / 2)) :=
              mul_le_mul hW2 (mul_le_mul_of_nonneg_right (mul_le_mul hH12 hM12 (by positivity) (by positivity)) (by positivity)) (by positivity) (by positivity)
          _ = x ^ (2 * γ + (γ + 2*d) / 2 + (1 - 4 * γ - 20*d) / 2 + (3 / 2 - γ / 2)) := by
              rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          _ ≤ x ^ (2 - 6*d : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hB : (min 1 (x ^ γ / (H : ℝ)) * (H : ℝ)) ^ 2 * (x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ)) ≤ x ^ (2 - 6*d : ℝ) := by
        calc
          _ ≤ x ^ (2 * γ) * (x ^ (1 + 1 / 2000 : ℝ) * x ^ (1 - 4 * γ - 20*d)) :=
              mul_le_mul hW2 (mul_le_mul_of_nonneg_left hM_hi (by positivity)) (by positivity) (by positivity)
          _ = x ^ (2 * γ + (1 + 1 / 2000) + (1 - 4 * γ - 20*d)) := by
              rw [← mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          _ ≤ x ^ (2 - 6*d : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hC : (min 1 (x ^ γ / (H : ℝ)) * (H : ℝ)) ^ 2 *
            ((H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4)) ≤ x ^ (2 - 6*d : ℝ) := by
        have hHneg : (H : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hHr (by norm_num)
        have hMneg : (M:ℝ)^(-(1:ℝ)/4) ≤ x^(-(1:ℝ)/12) := by
          apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxpos _) hMsmall (by norm_num : -(1:ℝ)/4 ≤ 0)).trans_eq
          rw [← Real.rpow_mul hxpos.le]; norm_num
        calc
          _ ≤ x ^ (2 * γ) * (1 * x^(-(1:ℝ)/12) * x ^ (7 / 4 + γ / 4)) :=
              mul_le_mul hW2 (mul_le_mul_of_nonneg_right (mul_le_mul hHneg hMneg (by positivity) (by norm_num)) (by positivity)) (by positivity) (by positivity)
          _ = x ^ (2 * γ + -(1:ℝ)/12 + (7 / 4 + γ / 4)) := by
            rw [one_mul,← mul_assoc,← Real.rpow_add hxpos,← Real.rpow_add hxpos]
          _ ≤ x ^ (2 - 6*d : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith only [hA, hB, hC]
    have hPart2_rt : min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) *
          Real.sqrt ((16 + 16 * C2 * (4 + 8000)) *
            ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
             x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
             (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4))) ≤
        32 * Real.sqrt (16 + 16 * C2 * (4 + 8000)) * x ^ (1 - 3*d : ℝ) := by
      rw [Real.sqrt_mul (by positivity)]
      have hsq : min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) *
            Real.sqrt ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
              x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
              (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4)) ≤
          Real.sqrt 3 * x ^ (1 - 3*d : ℝ) := by
        rw [← Real.sqrt_sq (show 0 ≤ min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) by positivity), ← Real.sqrt_mul (sq_nonneg _)]
        calc
          _ ≤ Real.sqrt (3 * (x ^ (1 - 3*d : ℝ)) ^ 2) := Real.sqrt_le_sqrt hPart2
          _ = Real.sqrt 3 * x ^ (1 - 3*d : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have hsq3 : Real.sqrt 3 ≤ 32 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h1 : Real.sqrt (16 + 16 * C2 * (4 + 8000)) * (min 1 (x ^ γ / (H : ℝ)) * (H : ℝ) *
            Real.sqrt ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
              x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
              (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4))) ≤
          Real.sqrt (16 + 16 * C2 * (4 + 8000)) * (32 * x ^ (1 - 3*d : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right hsq3 (by positivity))) (by positivity)
      linarith only [h1]
    have hC_ge : 64 + 32 * Real.sqrt (16 + 16 * C2 * (4 + 8000)) ≤ C_main := by dsimp [C_main]; linarith
    have hcomb : min 1 (x ^ γ / (H : ℝ)) *
          ((H : ℝ) * (16 * (M : ℝ) * (J : ℝ) +
            Real.sqrt ((16 + 16 * C2 * (4 + 8000)) *
              ((H : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * x ^ (3 / 2 - γ / 2) +
               x ^ (1 + 1 / 2000 : ℝ) * (M : ℝ) +
               (H : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) ^ (-(1 : ℝ) / 4) * x ^ (7 / 4 + γ / 4))))) ≤
        (64 + 32 * Real.sqrt (16 + 16 * C2 * (4 + 8000))) * x ^ (1 - 3*d : ℝ) := by
      linarith only [hPart1, hPart2_rt]
    exact hcomb.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))


end
end RivatSargos2001

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)
open PSScratch.TypeI (abel_summation_monotone)

/-! Abel summation for the logarithm on the free factor follows the public
proof of PSScratch.TypeIBeta.bf_prop3_log_beta. -/

set_option maxHeartbeats 800000 in
theorem typeI_weighted_log {g d : ℝ} (hgmax : g ≤ 9/10) (hd : 0 < d)
    (hmargin : 100*d ≤ 27*g-23) :
    ∃ C X0 : ℝ, 0 < C ∧ 16 ≤ X0 ∧
      ∀ {x y α β u : ℝ} {H M : ℕ},
        X0 ≤ x → x ≤ y → y ≤ 2 * x → 0 ≤ u → u ≤ 1 →
        1 ≤ H → (H : ℝ) ≤ x ^ (1 - g + 2*d) →
        1 ≤ M → (M : ℝ) ≤ x ^ (1 - 4 * (1 - g) - 20*d) →
        ∀ (a : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) →
        min 1 (x ^ (1 - g) / (H : ℝ)) *
          ∑ h ∈ Finset.Ico H (2 * H),
            ‖∑ m ∈ Finset.Ioc M (2 * M), a m *
              ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊y / (m : ℝ)⌋₊,
                (Real.log (n : ℝ) : ℂ) *
                  eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)‖ ≤
          C * x ^ (1 - 2*d : ℝ) := by
  obtain ⟨C3, X0, hC3_pos, hX0_16, hP3⟩ := typeI_weighted_cutoff hgmax hd hmargin
  refine ⟨3*(1+1/d) * C3, X0, by positivity, hX0_16, ?_⟩
  intro x y α β u H M hx hxy hy2x hu0 hu1 hH hH_hi hM hM_hi a ha
  have hx16 : 16 ≤ x := hX0_16.trans hx
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlog2x_le : Real.log (2*x) ≤ (1+1/d)*x^d := by
    have hxpow := Real.one_le_rpow hx1 hd.le
    have hlogx := PSScratch.CompensatedPowerBound.log_le_rpow_div hxpos hd
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1:ℝ)]
    rw [Real.log_mul (by norm_num) hxpos.ne']
    linear_combination hlog2 + hlogx + hxpow
  have hMx : (M : ℝ) ≤ x := hM_hi.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 (show 1 - 4 * (1 - g) - 20*d ≤ (1 : ℝ) by linarith)).trans (by rw [Real.rpow_one]))
  let L := Real.log (2 * x)
  let E : ℕ → ℕ → ℂ := fun h k => eK (α * (k : ℝ) + (h : ℝ) * ((k : ℝ) + u) ^ g)
  let Z : ℕ → ℕ → ℂ := fun h k =>
    (∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => m ∣ k), a m * eK (β * ((k / m : ℕ) : ℝ))) * E h k
  let A : (ℕ → ℂ) → ℕ → ℝ → ℂ := fun b h z =>
    ∑ m ∈ Finset.Ioc M (2 * M), b m *
      ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊z / (m : ℝ)⌋₊, eK (β * (n : ℝ)) * E h (m * n)
  let aLog : ℕ → ℂ := fun m =>
    if (m : ℝ) ≤ 2 * x then a m * ((Real.log (m : ℝ) / L : ℝ) : ℂ) else 0
  have haLog : ∀ m, ‖aLog m‖ ≤ 1 := by
    intro m; dsimp [aLog]
    split_ifs with hm
    · by_cases hm0 : m = 0
      · subst m; simp
      · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hlog_le : Real.log (m : ℝ) ≤ L := Real.log_le_log hmpos hm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg m) hlog2x_pos.le)]
        exact (mul_le_mul (ha m) ((div_le_one hlog2x_pos).2 hlog_le)
          (div_nonneg (Real.log_natCast_nonneg m) hlog2x_pos.le) (by norm_num)).trans_eq (one_mul 1)
    · simp
  have hreindex (z : ℝ) (hxz : x ≤ z) (F : ℕ → ℂ) :
      ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊z⌋₊,
        (∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => m ∣ k), a m * eK (β * ((k / m : ℕ) : ℝ))) * F k =
      ∑ m ∈ Finset.Ioc M (2 * M), a m *
        ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊z / (m : ℝ)⌋₊, eK (β * (n : ℝ)) * F (m * n) := by
    have hzpos : 0 ≤ z := hxpos.le.trans hxz
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k / m) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk, hdvd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hklo, hkhi⟩ := Finset.mem_Ioc.mp hk
      have hkm : (m : ℝ) * ((k / m : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · apply (Nat.floor_lt (by positivity)).2; rw [div_lt_iff₀ hmreal, mul_comm, hkm]; exact (Nat.floor_lt hxpos.le).mp hklo
      · apply Nat.le_floor; rw [le_div_iff₀ hmreal, mul_comm, hkm]; exact (Nat.le_floor_iff hzpos).mp hkhi
    · intro k₁ hk₁ k₂ hk₂ he
      have h₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2
      have h₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2
      exact h₁.symm.trans ((congrArg (m * ·) he).trans h₂)
    · intro n hn
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.mp hn
      refine ⟨m * n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right m n⟩, Nat.mul_div_cancel_left n hmpos⟩
      · apply (Nat.floor_lt hxpos.le).2; push_cast; rw [mul_comm, ← div_lt_iff₀ hmreal]; exact (Nat.floor_lt (by positivity)).mp hnlo
      · apply Nat.le_floor; push_cast; rw [mul_comm, ← le_div_iff₀ hmreal]; exact (Nat.le_floor_iff (by positivity)).mp hnhi
    · intro k hk
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2]; ring
  let B := ⌊y⌋₊
  have hAB : ⌊x⌋₊ ≤ B := Nat.floor_mono hxy
  have hr_exists (h : ℕ) : ∃ r ∈ Finset.Icc ⌊x⌋₊ B,
      ∀ k ∈ Finset.Icc ⌊x⌋₊ B, ‖∑ j ∈ Finset.Ioc ⌊x⌋₊ k, Z h j‖ ≤ ‖∑ j ∈ Finset.Ioc ⌊x⌋₊ r, Z h j‖ :=
    Finset.exists_max_image _ _ ⟨_, Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩⟩
  choose r hr_mem hr_max using hr_exists
  let upper : ℕ → ℝ := fun h => if r h = ⌊x⌋₊ then x else (r h : ℝ)
  have hupper (h : ℕ) : x ≤ upper h ∧ upper h ≤ 2 * x := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hr_mem h)
    dsimp [upper]
    split_ifs with hr
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨((Nat.floor_lt hxpos.le).mp (lt_of_le_of_ne hlo (Ne.symm hr))).le,
        ((Nat.le_floor_iff (by linarith)).mp hhi).trans hy2x⟩
  have hfloor (h : ℕ) : ⌊upper h⌋₊ = r h := by
    dsimp [upper]; split_ifs with hr <;> [exact hr.symm; simp]
  have hlog_prefix (h : ℕ) :
      ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ B, (Real.log (k : ℝ) : ℂ) * Z h k‖ ≤ 2 * L * ‖A a h (upper h)‖ := by
    have hS (j : ℕ) (hj₁ : ⌊x⌋₊ ≤ j) (hj₂ : j ≤ B) : ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ j, Z h k‖ ≤ ‖A a h (upper h)‖ := by
      have h1 := hreindex (upper h) (hupper h).1 (E h)
      rw [hfloor] at h1
      dsimp only [A, Z]; rw [← h1]; exact hr_max h j (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩)
    have hlogB : Real.log (B : ℝ) ≤ L := by
      by_cases hB : B = 0
      · simp [hB]; exact hlog2x_pos.le
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hB) ((Nat.floor_le (by linarith)).trans hy2x)
    have hmono : ∀ k : ℕ, ⌊x⌋₊ < k → k < B → Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := fun k hk _ =>
      Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
    exact (abel_summation_monotone hAB (Real.log_natCast_nonneg B)
      (fun k _ _ => Real.log_natCast_nonneg k) hmono (Z h) (norm_nonneg _) hS).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogB (by norm_num)) (norm_nonneg _))
  let V : ℕ → ℂ := fun h =>
    ∑ m ∈ Finset.Ioc M (2 * M), a m *
      ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊y / (m : ℝ)⌋₊, (Real.log (n : ℝ) : ℂ) * (eK (β * (n : ℝ)) * E h (m * n))
  have hV (h : ℕ) : V h = (∑ k ∈ Finset.Ioc ⌊x⌋₊ B, (Real.log (k : ℝ) : ℂ) * Z h k) - (L : ℂ) * A aLog h y := by
    have hlog_reindex : ∑ k ∈ Finset.Ioc ⌊x⌋₊ B, (Real.log (k : ℝ) : ℂ) * Z h k =
        ∑ m ∈ Finset.Ioc M (2 * M), a m *
          ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊y / (m : ℝ)⌋₊, (Real.log ((m * n : ℕ) : ℝ) : ℂ) * (eK (β * (n : ℝ)) * E h (m * n)) := by
      have h1 := hreindex y hxy (fun k => (Real.log (k : ℝ) : ℂ) * E h k)
      trans (∑ k ∈ Finset.Ioc ⌊x⌋₊ B,
        (∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => m ∣ k), a m * eK (β * ((k / m : ℕ) : ℝ))) *
          ((Real.log (k : ℝ) : ℂ) * E h k))
      · refine Finset.sum_congr rfl fun k _ => by dsimp [Z]; ring
      · rw [h1]
        refine Finset.sum_congr rfl fun m _ => congrArg (a m * ·) (Finset.sum_congr rfl fun n _ => by ring)
    rw [hlog_reindex]; dsimp only [V, A]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hMr : (m : ℝ) ≤ 2 * x := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2 : (m : ℝ) ≤ 2 * (M : ℝ)).trans (by linarith)
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from (Nat.zero_le M).trans_lt (Finset.mem_Ioc.mp hm).1)
    have haL : (L : ℂ) * aLog m = a m * (Real.log (m : ℝ) : ℂ) := by
      simp only [aLog, ite_eq_left hMr, Complex.ofReal_div]
      have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hlog2x_pos.ne'
      field_simp [hLne]
    rw [← mul_assoc, haL]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)
    rw [Nat.cast_mul, Real.log_mul hmpos.ne' hnpos.ne', Complex.ofReal_add]; ring
  have hbound (h : ℕ) : ‖V h‖ ≤ 2 * L * ‖A a h (upper h)‖ + L * ‖A aLog h y‖ := by
    rw [hV]; refine (norm_sub_le _ _).trans (add_le_add (hlog_prefix h) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog2x_pos.le]
  let W := min 1 (x ^ (1 - g) / (H : ℝ))
  have hW : 0 ≤ W := le_min (by norm_num) (by positivity)
  have hA_eq : ∀ (b : ℕ → ℂ) (h : ℕ) (z : ℝ), A b h z =
      ∑ m ∈ Finset.Ioc M (2 * M), b m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊z / (m : ℝ)⌋₊,
        eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g) := by
    intro b h z; refine Finset.sum_congr rfl fun m _ => congrArg (b m * ·) (Finset.sum_congr rfl fun n _ => ?_)
    dsimp [E]; rw [← eK_add]; congr 1; push_cast; ring
  have hupper_est : W * ∑ h ∈ Finset.Ico H (2 * H), ‖A a h (upper h)‖ ≤ C3 * x ^ (1 - 3*d : ℝ) := by
    simp_rw [hA_eq]; exact hP3 upper hx hu0 hu1 hH hH_hi hM hM_hi (fun h _ => hupper h) a ha
  have htop_est : W * ∑ h ∈ Finset.Ico H (2 * H), ‖A aLog h y‖ ≤ C3 * x ^ (1 - 3*d : ℝ) := by
    simp_rw [hA_eq]; exact hP3 (fun _ => y) hx hu0 hu1 hH hH_hi hM hM_hi (fun _ _ => ⟨hxy, hy2x⟩) aLog haLog
  have hV_eq : ∀ h, V h = ∑ m ∈ Finset.Ioc M (2 * M), a m * ∑ n ∈ Finset.Ioc ⌊x / (m : ℝ)⌋₊ ⌊y / (m : ℝ)⌋₊,
      (Real.log (n : ℝ) : ℂ) * eK (α * (m : ℝ) * (n : ℝ) + β * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g) := by
    intro h; refine Finset.sum_congr rfl fun m _ => congrArg (a m * ·) (Finset.sum_congr rfl fun n _ => ?_)
    dsimp [E]; rw [← eK_add]; congr 2; push_cast; ring
  simp_rw [← hV_eq]
  calc
    W * ∑ h ∈ Finset.Ico H (2 * H), ‖V h‖
      ≤ W * ∑ h ∈ Finset.Ico H (2 * H), (2 * L * ‖A a h (upper h)‖ + L * ‖A aLog h y‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hbound h) hW
    _ = 2 * L * (W * ∑ h ∈ Finset.Ico H (2 * H), ‖A a h (upper h)‖) +
        L * (W * ∑ h ∈ Finset.Ico H (2 * H), ‖A aLog h y‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 3 * L * (C3 * x ^ (1 - 3*d : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hupper_est (by positivity : 0 ≤ 2 * L)
        have h2 := mul_le_mul_of_nonneg_left htop_est hlog2x_pos.le
        linarith only [h1, h2]
    _ ≤ 3 * ((1+1/d) * x ^ d) * (C3 * x ^ (1 - 3*d : ℝ)) := by gcongr
    _ = (3*(1+1/d)) * C3 * x ^ (1 - 2*d : ℝ) := by
        rw [show (3 : ℝ) * ((1+1/d) * x ^ d) * (C3 * x ^ (1 - 3*d : ℝ)) =
          (3*(1+1/d)) * C3 * (x ^ d * x ^ (1 - 3*d : ℝ)) by ring, ← Real.rpow_add hxpos]
        congr 2; ring


/-- Removing the cutoff weight loses at most one power d throughout the
    slightly smaller frequency window. -/
private theorem remove_typeI_cutoff {g d x H A S : ℝ} (hd : 0 ≤ d) (hx : 1 ≤ x)
    (hH : 0 < H) (hHmax : H ≤ x^(1-g+d)) (hS : 0 ≤ S)
    (hs : min 1 (x^(1-g)/H)*S ≤ A*x^(1-2*d)) : S ≤ A*x^(1-d) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have h1 : x^(-d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have h2 : x^(-d) ≤ x^(1-g)/H := by
    apply (le_div_iff₀ hH).mpr
    calc
      _ ≤ x^(-d)*x^(1-g+d) := mul_le_mul_of_nonneg_left hHmax (Real.rpow_nonneg hxpos.le _)
      _ = _ := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hlow := (mul_le_mul_of_nonneg_right (le_min h1 h2) hS).trans hs
  have hscaled := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hxpos.le d)
  calc
    S = x^d*(x^(-d)*S) := by rw [← mul_assoc,← Real.rpow_add hxpos]; simp
    _ ≤ x^d*(A*x^(1-2*d)) := hscaled
    _ = _ := by rw [mul_left_comm,← Real.rpow_add hxpos]; congr 2; ring

/-- The logarithm-weighted Type I bound with no exterior cutoff weight. -/
theorem long_typeI_log {g d : ℝ} (hgmax : g ≤ 9/10) (hd : 0 < d)
    (hmargin : 100*d ≤ 27*g-23) :
    ∃ A x₀ : ℝ, 0 < A ∧ 16 ≤ x₀ ∧ ∀ {x y : ℝ} {H M : ℕ},
      x₀ ≤ x → x ≤ y → y ≤ 2*x → 1 ≤ H → (H:ℝ) ≤ x^(1-g+d) →
      1 ≤ M → (M:ℝ) ≤ x^(1-4*(1-g)-20*d) →
      ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) →
      (∑ h ∈ Ico H (2*H), ‖∑ m ∈ Ioc M (2*M), a m *
        ∑ n ∈ Ioc ⌊x/(m:ℝ)⌋₊ ⌊y/(m:ℝ)⌋₊,
          (Real.log n : ℂ)*eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^g)‖) ≤ A*x^(1-d) := by
  obtain ⟨A,x₀,hA,h₀,h⟩ := typeI_weighted_log hgmax hd hmargin
  refine ⟨A,x₀,hA,h₀,?_⟩
  intro x y H M hx hxy hy hH hHmax hM hMmax a ha
  have hx1 : 1 ≤ x := by linarith
  apply remove_typeI_cutoff hd.le hx1 (by exact_mod_cast hH : (0:ℝ)<H) hHmax (sum_nonneg (fun _ _ => norm_nonneg _))
  have hH' := hHmax.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1-g+d ≤ 1-g+2*d))
  simpa using h (α := 0) (β := 0) (u := 0) hx hxy hy (le_refl _) zero_le_one hH hH' hM hMmax a ha

/-- Unweighted free variable, without a compensating frequency weight. -/
theorem long_typeI_plain {g d : ℝ} (hgmax : g ≤ 9/10) (hd : 0 < d)
    (hmargin : 100*d ≤ 27*g-23) :
    ∃ A x₀ : ℝ, 0 < A ∧ 16 ≤ x₀ ∧ ∀ {x y : ℝ} {H M : ℕ},
      x₀ ≤ x → x ≤ y → y ≤ 2*x → 1 ≤ H → (H:ℝ) ≤ x^(1-g+d) →
      1 ≤ M → (M:ℝ) ≤ x^(1-4*(1-g)-20*d) →
      ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) →
      (∑ h ∈ Ico H (2*H), ‖∑ m ∈ Ioc M (2*M), a m *
        ∑ n ∈ Ioc ⌊x/(m:ℝ)⌋₊ ⌊y/(m:ℝ)⌋₊, eK ((h:ℝ)*((m:ℝ)*(n:ℝ))^g)‖) ≤ A*x^(1-d) := by
  obtain ⟨A,x₀,hA,h₀,h⟩ := typeI_weighted_cutoff hgmax hd hmargin
  refine ⟨A,x₀,hA,h₀,?_⟩
  intro x y H M hx hxy hy hH hHmax hM hMmax a ha
  have hx1 : 1 ≤ x := by linarith
  apply remove_typeI_cutoff hd.le hx1 (by exact_mod_cast hH : (0:ℝ)<H) hHmax (sum_nonneg (fun _ _ => norm_nonneg _))
  have hH' := hHmax.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1-g+d ≤ 1-g+2*d))
  have h' := h (x := x) (α := 0) (β := 0) (u := 0) (fun _ => y) hx (le_refl _) zero_le_one hH hH' hM hMmax (fun _ _ => ⟨hxy,hy⟩) a ha
  have hraw := h'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1-3*d ≤ 1-2*d)) hA.le)
  simpa using hraw

/-- At the top frequency, the Weyl diagonal and its derivative term can
    simultaneously save a power only if the free exponent exceeds 4(1-g). -/
theorem typeI_shifts_require {g n j : ℝ}
    (hdiagonal : 2*(1-g)+2-j < 2)
    (hderivative : 3*(1-g)+j+(1-n)+g < 2) : 4*(1-g) < n := by linarith

theorem typeI_combination_threshold (g : ℝ) :
    4*(1-g) < g/2 ↔ 8/9 < g := by constructor <;> intro h <;> linarith

/-- Choice of a strictly positive saving for the combinatorial threshold
    N ≥ x^((g-η)/2), with room to absorb fixed dyadic constants. -/
theorem typeI_combination_saving {g η : ℝ} (hg : 8/9 < g) (hη : η < 9*g-8) :
    ∃ d : ℝ, 0 < d ∧ 100*d ≤ 27*g-23 ∧ 4*(1-g)+20*d < (g-η)/2 := by
  let d := min ((27*g-23)/200) ((9*g-8-η)/80)
  have hL : d ≤ (27*g-23)/200 := min_le_left _ _
  have hR : d ≤ (9*g-8-η)/80 := min_le_right _ _
  exact ⟨d,lt_min (by linarith) (by linarith),by linarith,by linarith⟩

/-- A point in the target exponent interval where the two Weyl conditions
    are incompatible at the required free scale. -/
theorem typeI_method2_obstruction_at_seven_eighths :
    (2426/2817 : ℝ) < 7/8 ∧ (7/8 : ℝ) < 9/10 ∧
    ¬ ∃ j : ℝ, 2*(1-(7/8:ℝ))+2-j < 2 ∧
      3*(1-(7/8:ℝ))+j+(1-7/16)+7/8 < 2 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  rintro ⟨j,h₁,h₂⟩
  linarith

end
end RivatSargos2001
