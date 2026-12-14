import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2B1

/-!
`Part2DispStage2B2`: Zero-mode (`m₀ = 0`) Ramanujan bound (`stage2Off2Zero_bound`)
and high-frequency (`|m₀| > 2^J_M`) Fourier tail bound (`stage2Off2Tail_bound`).
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2B

open Finset Filter MeasureTheory Set ArithmeticFunction
open scoped BigOperators FourierTransform SchwartzMap Real Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2A

/-! ### 4. Zero-mode (`m₀ = 0`) Ramanujan bound and `|m₀| > 2^J_M` tail bound -/

private theorem sum_gcd_div_le {D N : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((D.gcd n : ℕ) : ℝ) / (n : ℝ)) ≤
      (D.divisors.card : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      ((D.gcd n : ℕ) : ℝ) / (n : ℝ) ≤
        ∑ d ∈ D.divisors, if d ∣ n then (d : ℝ) / (n : ℝ) else 0 := by
    intro n _
    have hg_mem : D.gcd n ∈ D.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left D n, by omega⟩
    refine le_trans ?_ (Finset.single_le_sum (fun d _ => by split_ifs <;> positivity) hg_mem)
    rw [ite_eq_left (Nat.gcd_dvd_right D n)]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hd_each : ∀ d ∈ D.divisors,
      (∑ n ∈ Finset.Icc 1 N, if d ∣ n then (d : ℝ) / (n : ℝ) else 0) ≤ 1 + Real.log (N : ℝ) := by
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter]
    let S := (Finset.Icc 1 N).filter (fun n => d ∣ n)
    have hbij :
        (∑ n ∈ S, (d : ℝ) / (n : ℝ)) = ∑ m ∈ S.image (fun n => n / d), ((m : ℝ))⁻¹ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hdn : d ∣ n := (Finset.mem_filter.mp hn).2
        have hn_eq : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdn).symm
        rw [hn_eq, div_mul_eq_div_div, div_self (by positivity : (d : ℝ) ≠ 0), one_div]
      · intro x hx y hy hxy
        dsimp only at hxy
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy]
    rw [hbij]
    have hsub : S.image (fun n => n / d) ⊆ Finset.Icc 1 N := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      have hni := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hdn := (Finset.mem_filter.mp hn).2
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hni.1 hdn) hd_pos, (Nat.div_le_self n d).trans hni.2⟩
    simp_rw [← one_div]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (harmonic_sum_le_one_add_log hN)
  refine (Finset.sum_le_sum hd_each).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

private theorem natAbs_det_gcd_le_left {v₁' v₂' h₁ h₂ : ℕ} (hcop : v₁'.Coprime v₂') :
    (((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs).gcd v₁' ≤ h₁.gcd v₁' := by
  set D := ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs
  by_cases hv : v₁' = 0
  · subst hv
    have hv2 : v₂' = 1 := by simpa [Nat.Coprime] using hcop
    subst hv2; simp [D]
  have hd_pos : 0 < h₁.gcd v₁' := Nat.gcd_pos_of_pos_right h₁ (Nat.pos_of_ne_zero hv)
  refine Nat.le_of_dvd hd_pos (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right D v₁'))
  set d := D.gcd v₁'
  have hd_v1 : d ∣ v₁' := Nat.gcd_dvd_right D v₁'
  have hd_D : (d : ℤ) ∣ (h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ) :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_left D v₁')
  have hd_hv : (d : ℤ) ∣ (h₁ : ℤ) * (v₂' : ℤ) := by
    have h1 : (d : ℤ) ∣ (h₂ : ℤ) * (v₁' : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd_v1) _
    have hadd := dvd_add hd_D h1
    rwa [sub_add_cancel] at hadd
  have hd_hvN : d ∣ h₁ * v₂' := Int.ofNat_dvd.mp (by exact_mod_cast hd_hv)
  exact (hcop.coprime_dvd_left hd_v1).dvd_of_dvd_mul_right hd_hvN

private theorem natAbs_det_gcd_le_right {v₁' v₂' h₁ h₂ : ℕ} (hcop : v₁'.Coprime v₂') :
    (((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs).gcd v₂' ≤ h₂.gcd v₂' := by
  have heq : ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs =
      ((h₂ : ℤ) * (v₁' : ℤ) - (h₁ : ℤ) * (v₂' : ℤ)).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [heq]
  exact natAbs_det_gcd_le_left hcop.symm

private theorem gcd_mul_le_mul_gcd (a b c : ℕ) : a.gcd (b * c) ≤ a.gcd b * a.gcd c := by
  by_cases ha : a = 0
  · subst ha; simp
  have hpos : 0 < a.gcd b * a.gcd c :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha))
      (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha))
  refine Nat.le_of_dvd hpos ?_
  set g := a.gcd b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : (a / g).Coprime (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have heq : a.gcd (b * c) = g * ((a / g).gcd ((b / g) * c)) := by
    conv_lhs => rw [← ha_eq, ← hb_eq, mul_assoc]
    exact Nat.gcd_mul_left g (a / g) ((b / g) * c)
  rw [heq]
  refine mul_dvd_mul_left g (Nat.dvd_gcd ?_ ?_)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  · exact (hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)

private theorem gcd_mul_left_le {a : ℕ} (ha : 1 ≤ a) (b c : ℕ) : (a * b).gcd c ≤ a * (b.gcd c) := by
  rw [Nat.gcd_comm, Nat.gcd_comm b c]
  exact (gcd_mul_le_mul_gcd c a b).trans (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right c a)))

/-- Bound for the `m₀ = 0` Ramanujan contribution `stage2Off2Zero`. -/
theorem stage2Off2Zero_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r' g_k g_kv : ℕ} {a' s_h : ℤ} {B ξ U_eff V_eff K_j : ℝ}
        {V₁set : Finset ℕ} {c_V : ℕ → ℂ},
        s_h = 1 ∨ s_h = -1 →
        1 ≤ r' → 1 ≤ g_k → 1 ≤ g_kv → a' ≠ 0 →
        1 ≤ U_eff → 1 ≤ V_eff → 1 ≤ B → 0 < K_j →
        (∀ v ∈ V₁set, V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff) →
        (∀ v ∈ V₁set, ‖c_V v‖ ≤ 1) →
        ‖stage2Off2Zero r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
          C * (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * B ^ 2 *
            ((a'.natAbs : ℝ) * U_eff * V_eff * B) ^ δ := by
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_card_le_rpow (δ := δ / 9) (by linarith)
  have hClog_pos : 0 < (1 + Real.log 12 + (δ / 9)⁻¹) := by
    have : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    positivity
  set Clog : ℝ := 1 + Real.log 12 + (δ / 9)⁻¹
  set C_F0 : ℝ := ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1
  set C : ℝ := 4 * C_F0 * Cd ^ 5 * Clog ^ 4 * ((4 : ℝ) ^ (δ / 9)) ^ 5
  refine ⟨C, by unfold C C_F0; positivity, ?_⟩
  intro r' g_k g_kv a' s_h B ξ U_eff V_eff K_j V₁set c_V hs_h hr' hgk hgkv ha' hU1 hV1 hB1 hK hV₁ hcV
  have ha'_pos : 1 ≤ a'.natAbs := Int.natAbs_pos.mpr ha'
  have ha'_ge1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) := by exact_mod_cast ha'_pos
  have hsh_abs : s_h.natAbs = 1 := by rcases hs_h with rfl | rfl <;> rfl
  set X_tot : ℝ := (a'.natAbs : ℝ) * U_eff * V_eff * B
  have hX1 : 1 ≤ X_tot := by
    dsimp only [X_tot]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ha'_ge1 hU1) hV1) hB1
  have hXpos : 0 < X_tot := lt_of_lt_of_le zero_lt_one hX1
  have hlog_le : ∀ z : ℝ, 1 ≤ z → z ≤ 12 * X_tot → 1 + Real.log z ≤ Clog * X_tot ^ (δ / 9) := by
    intro z hz1 hz2
    have h1 : Real.log z ≤ Real.log 12 + Real.log X_tot := by
      have h := Real.log_le_log (by linarith) hz2
      rwa [Real.log_mul (by norm_num) hXpos.ne'] at h
    have h2 : Real.log X_tot ≤ (δ / 9)⁻¹ * X_tot ^ (δ / 9) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (δ / 9))
      rw [Real.log_rpow hXpos] at h
      have hpos9 : 0 < δ / 9 := by linarith
      rw [← mul_le_mul_iff_right₀ hpos9, ← mul_assoc, mul_inv_cancel₀ hpos9.ne', one_mul]
      linarith
    have h3 : 1 ≤ X_tot ^ (δ / 9) := Real.one_le_rpow hX1 (by positivity)
    have h4 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    have h5 : 1 + Real.log 12 ≤ (1 + Real.log 12) * X_tot ^ (δ / 9) :=
      le_mul_of_one_le_right (by linarith) h3
    dsimp only [Clog]; linarith
  have hU_fl_pos : 1 ≤ ⌊3 * U_eff⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hV_fl_pos : 1 ≤ ⌊2 * V_eff⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogU : 1 + Real.log (⌊3 * U_eff⌋₊ : ℝ) ≤ Clog * X_tot ^ (δ / 9) :=
    hlog_le _ (by exact_mod_cast hU_fl_pos) ((Nat.floor_le (by positivity)).trans (by
      dsimp only [X_tot]
      calc 3 * U_eff = 3 * (1 * U_eff * 1 * 1) := by ring
        _ ≤ 12 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) := by gcongr; norm_num))
  have hlogV : 1 + Real.log (⌊2 * V_eff⌋₊ : ℝ) ≤ Clog * X_tot ^ (δ / 9) :=
    hlog_le _ (by exact_mod_cast hV_fl_pos) ((Nat.floor_le (by positivity)).trans (by
      dsimp only [X_tot]
      calc 2 * V_eff = 2 * (1 * 1 * V_eff * 1) := by ring
        _ ≤ 12 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) := by gcongr; norm_num))
  have hWbd : ∀ h : ℕ, ‖stage2WeightB B ξ (h : ℝ)‖ ≤ 1 := fun h => by
    unfold stage2WeightB stage2WeightUnit
    rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_dyadicBump_le_one _
  set D_bd : ℝ := Cd * (4 : ℝ) ^ (δ / 9) * X_tot ^ (δ / 9)
  have hD_bd_pos : 0 < D_bd := by dsimp only [D_bd]; positivity
  have hdiv_4X : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * X_tot → (m.divisors.card : ℝ) ≤ D_bd := fun m hm hle => by
    refine (hdiv m hm).trans ?_
    calc Cd * (m : ℝ) ^ (δ / 9) ≤ Cd * (4 * X_tot) ^ (δ / 9) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)) hCd.le
      _ = D_bd := by dsimp only [D_bd]; rw [Real.mul_rpow (by norm_num) hXpos.le]; ring
  have hCF0_ge : ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ C_F0 := by dsimp only [C_F0]; linarith
  have hCF0_pos : 0 < C_F0 := by dsimp only [C_F0]; positivity
  have hpair_bd : ∀ v₁ ∈ V₁set, ∀ v₂ ∈ V₁set,
      let g_vv := v₁.gcd v₂; let v₁' := v₁ / g_vv; let v₂' := v₂ / g_vv
      ‖(c_V v₁ * starRingEnd ℂ (c_V v₂)) *
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ ≠ h₂ * v₁ then
            (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) *
                (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
                (𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  kloostermanSumSafe Q_mod 0
                    (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ))))
          else 0‖ ≤
      C_F0 * (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * D_bd ^ 2 * (Clog * X_tot ^ (δ / 9)) *
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂' ≠ h₂ * v₁' then
            (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ)) *
            (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) *
            (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ))
          else 0 := by
    intro v₁ hv₁ v₂ hv₂ g_vv v₁' v₂'
    have hv1_pos : 1 ≤ v₁ := by exact_mod_cast (show (0 : ℝ) < (v₁ : ℝ) by linarith [(hV₁ v₁ hv₁).1])
    have hv2_pos : 1 ≤ v₂ := by exact_mod_cast (show (0 : ℝ) < (v₂ : ℝ) by linarith [(hV₁ v₂ hv₂).1])
    have hg_vv_pos : 1 ≤ g_vv := Nat.gcd_pos_of_pos_left v₂ hv1_pos
    have hv1'_pos : 1 ≤ v₁' := Nat.div_pos (Nat.le_of_dvd hv1_pos (Nat.gcd_dvd_left v₁ v₂)) hg_vv_pos
    have hv2'_pos : 1 ≤ v₂' := Nat.div_pos (Nat.le_of_dvd hv2_pos (Nat.gcd_dvd_right v₁ v₂)) hg_vv_pos
    have hcop_v : v₁'.Coprime v₂' := Nat.coprime_div_gcd_div_gcd hg_vv_pos
    have hv1_eq : g_vv * v₁' = v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left v₁ v₂)
    have hv2_eq : g_vv * v₂' = v₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ v₂)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hc12 : ‖c_V v₁‖ * ‖c_V v₂‖ ≤ 1 :=
      (mul_le_mul (hcV v₁ hv₁) (hcV v₂ hv₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    refine (mul_le_mul_of_nonneg_right hc12 (norm_nonneg _)).trans ?_
    rw [one_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ hh₁ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ hh₂ => ?_)
    have hne_iff : (h₁ * v₂ ≠ h₂ * v₁) ↔ (h₁ * v₂' ≠ h₂ * v₁') := by
      have h1 : h₁ * v₂ = g_vv * (h₁ * v₂') := by rw [← hv2_eq]; ring
      have h2 : h₂ * v₁ = g_vv * (h₂ * v₁') := by rw [← hv1_eq]; ring
      rw [h1, h2]; exact not_congr ⟨fun h => Nat.eq_of_mul_eq_mul_left hg_vv_pos h, fun h => by rw [h]⟩
    by_cases hne : h₁ * v₂' ≠ h₂ * v₁'
    · rw [ite_eq_left (hne_iff.mpr hne), ite_eq_left hne, norm_mul, norm_mul, RCLike.norm_conj]
      have hW12 : ‖stage2WeightB B ξ (h₁ : ℝ)‖ * ‖stage2WeightB B ξ (h₂ : ℝ)‖ ≤ 1 :=
        (mul_le_mul (hWbd h₁) (hWbd h₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      refine (mul_le_mul_of_nonneg_right hW12 (norm_nonneg _)).trans ?_
      rw [one_mul]
      set detZ : ℤ := (h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)
      set D : ℕ := detZ.natAbs
      have hdet_ne : detZ ≠ 0 := by
        dsimp only [detZ]; intro h0; apply hne
        have : (h₁ : ℤ) * (v₂' : ℤ) = (h₂ : ℤ) * (v₁' : ℤ) := sub_eq_zero.mp h0
        exact_mod_cast this
      have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr hdet_ne
      have hh1_le : (h₁ : ℝ) ≤ 2 * B := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₁).2
      have hh2_le : (h₂ : ℝ) ≤ 2 * B := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₂).2
      have hv1'_le : (v₁' : ℝ) ≤ 2 * V_eff :=
        (by exact_mod_cast Nat.div_le_self v₁ g_vv : (v₁' : ℝ) ≤ (v₁ : ℝ)).trans (hV₁ v₁ hv₁).2
      have hv2'_le : (v₂' : ℝ) ≤ 2 * V_eff :=
        (by exact_mod_cast Nat.div_le_self v₂ g_vv : (v₂' : ℝ) ≤ (v₂ : ℝ)).trans (hV₁ v₂ hv₂).2
      have hD_le_4BV : (D : ℝ) ≤ 4 * B * V_eff := by
        have hD_R : (D : ℝ) = |(detZ : ℝ)| := by
          dsimp only [D]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hD_R]; dsimp only [detZ]; push_cast
        have h1 : (h₁ : ℝ) * (v₂' : ℝ) ≤ 4 * B * V_eff := by
          have := mul_le_mul hh1_le hv2'_le (by positivity) (by positivity); linarith
        have h2 : (h₂ : ℝ) * (v₁' : ℝ) ≤ 4 * B * V_eff := by
          have := mul_le_mul hh2_le hv1'_le (by positivity) (by positivity); linarith
        have h1nn : (0 : ℝ) ≤ (h₁ : ℝ) * (v₂' : ℝ) := by positivity
        have h2nn : (0 : ℝ) ≤ (h₂ : ℝ) * (v₁' : ℝ) := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hD_le_4X : (D : ℝ) ≤ 4 * X_tot := hD_le_4BV.trans (by
        dsimp only [X_tot]
        calc 4 * B * V_eff = 4 * (1 * 1 * V_eff * B) := by ring
          _ ≤ 4 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) := by gcongr)
      set E : ℤ := -s_h * a' * detZ
      have hE_natAbs : E.natAbs = a'.natAbs * D := by
        dsimp only [E, D]
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, hsh_abs, one_mul]
      have hE_ne : E ≠ 0 := Int.natAbs_ne_zero.mp (by rw [hE_natAbs]; exact Nat.mul_ne_zero (by omega) (by omega))
      have hE_pos : 1 ≤ E.natAbs := Int.natAbs_pos.mpr hE_ne
      have hE_le_4X : (E.natAbs : ℝ) ≤ 4 * X_tot := by
        rw [hE_natAbs, Nat.cast_mul]
        calc (a'.natAbs : ℝ) * (D : ℝ) ≤ (a'.natAbs : ℝ) * (4 * B * V_eff) :=
              mul_le_mul_of_nonneg_left hD_le_4BV (Nat.cast_nonneg _)
          _ = 4 * ((a'.natAbs : ℝ) * 1 * V_eff * B) := by ring
          _ ≤ 4 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) := by gcongr
      have htau_E : (E.natAbs.divisors.card : ℝ) ≤ D_bd := hdiv_4X E.natAbs hE_pos hE_le_4X
      have htau_D : (D.divisors.card : ℝ) ≤ D_bd := hdiv_4X D hD_pos hD_le_4X
      refine (norm_sum_le _ _).trans ?_
      have hu1_each : ∀ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
          let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
          ‖(dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
              (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSumSafe Q_mod 0 E)‖ ≤
          (C_F0 * (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * D_bd *
            (((D.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ)) *
            (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) *
            (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ))) *
            (((D.gcd u₁ : ℕ) : ℝ) / (u₁ : ℝ)) := by
        intro u₁ hu₁ Q_mod
        have hu1_pos : 1 ≤ u₁ := (Finset.mem_Icc.mp hu₁).1
        have hQ_pos : 1 ≤ Q_mod := Nat.succ_le_of_lt (by dsimp only [Q_mod]; positivity)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _), abs_of_nonneg (by positivity)]
        have hk_bd : ‖kloostermanSumSafe Q_mod 0 E‖ ≤ D_bd * ((E.natAbs.gcd Q_mod : ℕ) : ℝ) := by
          refine (norm_kloostermanSumSafe_zero_le hQ_pos hE_ne).trans ?_
          have h1 : (∑ d ∈ E.natAbs.divisors, if d ∣ Q_mod then (d : ℝ) else 0) ≤
              ∑ _d ∈ E.natAbs.divisors, ((E.natAbs.gcd Q_mod : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            split_ifs with hdQ
            · exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left Q_mod hE_pos)
                (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hdQ)
            · positivity
          refine h1.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right htau_E (Nat.cast_nonneg _)
        have hgcd_Q : E.natAbs.gcd Q_mod ≤
            (g_k * g_kv) * a'.natAbs * (D.gcd g_vv) * (h₁.gcd v₁') * (h₂.gcd v₂') * (D.gcd u₁) := by
          have hQ_grp : Q_mod = (g_k * g_kv) * (g_vv * (v₁' * (v₂' * u₁))) := by dsimp only [Q_mod]; ring
          rw [hQ_grp]
          have h1 : E.natAbs.gcd ((g_k * g_kv) * (g_vv * (v₁' * (v₂' * u₁)))) ≤
              (g_k * g_kv) * (E.natAbs.gcd (g_vv * (v₁' * (v₂' * u₁)))) :=
            (gcd_mul_le_mul_gcd _ _ _).trans (Nat.mul_le_mul_right _
              (Nat.le_of_dvd (Nat.mul_pos hgk hgkv) (Nat.gcd_dvd_right _ _)))
          have h2 : E.natAbs.gcd (g_vv * (v₁' * (v₂' * u₁))) ≤
              a'.natAbs * (D.gcd (g_vv * (v₁' * (v₂' * u₁)))) := by
            rw [hE_natAbs]; exact gcd_mul_left_le ha'_pos _ _
          have h3 : D.gcd (g_vv * (v₁' * (v₂' * u₁))) ≤
              (D.gcd g_vv) * ((D.gcd v₁') * ((D.gcd v₂') * (D.gcd u₁))) := by
            refine (gcd_mul_le_mul_gcd D g_vv _).trans (Nat.mul_le_mul_left _ ?_)
            refine (gcd_mul_le_mul_gcd D v₁' _).trans (Nat.mul_le_mul_left _ ?_)
            exact gcd_mul_le_mul_gcd D v₂' u₁
          have h4 : (D.gcd g_vv) * ((D.gcd v₁') * ((D.gcd v₂') * (D.gcd u₁))) ≤
              (D.gcd g_vv) * ((h₁.gcd v₁') * ((h₂.gcd v₂') * (D.gcd u₁))) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (natAbs_det_gcd_le_left hcop_v)
              (Nat.mul_le_mul (natAbs_det_gcd_le_right hcop_v) le_rfl))
          calc E.natAbs.gcd ((g_k * g_kv) * (g_vv * (v₁' * (v₂' * u₁))))
              ≤ (g_k * g_kv) * (a'.natAbs * ((D.gcd g_vv) * ((h₁.gcd v₁') * ((h₂.gcd v₂') * (D.gcd u₁))))) :=
                h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ (h3.trans h4))))
            _ = _ := by ring
        have hgcd_Q_R : ((E.natAbs.gcd Q_mod : ℕ) : ℝ) / (Q_mod : ℝ) ≤
            (a'.natAbs : ℝ) * (((D.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ)) *
              (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
              (((D.gcd u₁ : ℕ) : ℝ) / (u₁ : ℝ)) := by
          have hleR : ((E.natAbs.gcd Q_mod : ℕ) : ℝ) ≤
              (((g_k * g_kv : ℕ) : ℝ) * (a'.natAbs : ℝ) * ((D.gcd g_vv : ℕ) : ℝ) *
                ((h₁.gcd v₁' : ℕ) : ℝ) * ((h₂.gcd v₂' : ℕ) : ℝ) * ((D.gcd u₁ : ℕ) : ℝ)) := by
            exact_mod_cast hgcd_Q
          calc ((E.natAbs.gcd Q_mod : ℕ) : ℝ) / (Q_mod : ℝ)
              ≤ (((g_k * g_kv : ℕ) : ℝ) * (a'.natAbs : ℝ) * ((D.gcd g_vv : ℕ) : ℝ) *
                  ((h₁.gcd v₁' : ℕ) : ℝ) * ((h₂.gcd v₂' : ℕ) : ℝ) * ((D.gcd u₁ : ℕ) : ℝ)) / (Q_mod : ℝ) :=
                div_le_div_of_nonneg_right hleR (Nat.cast_nonneg _)
            _ = _ := by
                dsimp only [Q_mod]; push_cast
                have hg_pos : (0 : ℝ) < (g_k : ℝ) := by positivity
                have hgkv_pos : (0 : ℝ) < (g_kv : ℝ) := by positivity
                have hgvv_pos : (0 : ℝ) < (g_vv : ℝ) := by positivity
                have hv1p : (0 : ℝ) < (v₁' : ℝ) := by positivity
                have hv2p : (0 : ℝ) < (v₂' : ℝ) := by positivity
                have hu1p : (0 : ℝ) < (u₁ : ℝ) := by positivity
                field_simp [hg_pos.ne', hgkv_pos.ne', hgvv_pos.ne', hv1p.ne', hv2p.ne', hu1p.ne']
        calc dispPhi ((u₁ : ℝ) / U_eff) * (K_j / ((r' * Q_mod : ℕ) : ℝ)) *
              (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖kloostermanSumSafe Q_mod 0 E‖)
            ≤ 1 * (K_j / ((r' * Q_mod : ℕ) : ℝ)) * (C_F0 * (D_bd * ((E.natAbs.gcd Q_mod : ℕ) : ℝ))) := by
              gcongr; exact dispPhi_le_one _
          _ = C_F0 * (K_j / (r' : ℝ)) * D_bd * (((E.natAbs.gcd Q_mod : ℕ) : ℝ) / (Q_mod : ℝ)) := by
              rw [Nat.cast_mul]; ring
          _ ≤ C_F0 * (K_j / (r' : ℝ)) * D_bd *
                ((a'.natAbs : ℝ) * (((D.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ)) *
                  (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
                  (((D.gcd u₁ : ℕ) : ℝ) / (u₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left hgcd_Q_R (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum hu1_each).trans ?_
      rw [← Finset.mul_sum]
      have hsu := (sum_gcd_div_le hD_pos hU_fl_pos).trans
        (mul_le_mul htau_D hlogU (by positivity) hD_bd_pos.le)
      calc _ ≤ (C_F0 * (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * D_bd *
                  (((D.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ)) *
                  (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) *
                  (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ))) *
                (D_bd * (Clog * X_tot ^ (δ / 9))) :=
            mul_le_mul_of_nonneg_left hsu (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right (mt hne_iff.mp hne), ite_eq_right hne, norm_zero, mul_zero]
  unfold stage2Off2Zero
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun v₁ hv₁ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₂ hv₂ => hpair_bd v₁ hv₁ v₂ hv₂)).trans ?_)
  -- Reindex `(v₁, v₂) ∈ V₁set ×ˢ V₁set` injectively into `(g_vv, v₁', v₂') ∈ (Icc 1 ⌊2*V_eff⌋₊)^3`!
  set IV : Finset ℕ := Finset.Icc 1 ⌊2 * V_eff⌋₊
  set C_pref : ℝ := C_F0 * (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * D_bd ^ 2 * (Clog * X_tot ^ (δ / 9))
  have hCpref_nn : 0 ≤ C_pref := by dsimp only [C_pref]; positivity
  simp_rw [← Finset.mul_sum]
  let termGV (g_vv v₁' v₂' : ℕ) : ℝ :=
    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      if h₁ * v₂' ≠ h₂ * v₁' then
        (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ)) *
        (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) *
        (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ))
      else 0
  have hterm_nn : ∀ g_vv v₁' v₂', 0 ≤ termGV g_vv v₁' v₂' := fun g_vv v₁' v₂' =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hreidx :
      (∑ v₁ ∈ V₁set, ∑ v₂ ∈ V₁set, termGV (v₁.gcd v₂) (v₁ / v₁.gcd v₂) (v₂ / v₁.gcd v₂)) ≤
      ∑ g_vv ∈ IV, ∑ v₁' ∈ IV, ∑ v₂' ∈ IV, termGV g_vv v₁' v₂' := by
    rw [← Finset.sum_product']
    let emb : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p => (p.1.gcd p.2, (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2))
    have hinj : Set.InjOn emb ((V₁set ×ˢ V₁set : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := fun p _ q _ hEq => by
      dsimp only [emb] at hEq
      have h1 : p.1.gcd p.2 = q.1.gcd q.2 := congrArg Prod.fst hEq
      have h2 : p.1 / p.1.gcd p.2 = q.1 / q.1.gcd q.2 := congrArg (fun x => x.2.1) hEq
      have h3 : p.2 / p.1.gcd p.2 = q.2 / q.1.gcd q.2 := congrArg (fun x => x.2.2) hEq
      exact Prod.ext
        (calc p.1 = p.1.gcd p.2 * (p.1 / p.1.gcd p.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
          _ = q.1.gcd q.2 * (q.1 / q.1.gcd q.2) := by rw [h2, h1]
          _ = q.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left q.1 q.2))
        (calc p.2 = p.1.gcd p.2 * (p.2 / p.1.gcd p.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
          _ = q.1.gcd q.2 * (q.2 / q.1.gcd q.2) := by rw [h3, h1]
          _ = q.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right q.1 q.2))
    have hsub : (V₁set ×ˢ V₁set).image emb ⊆ IV ×ˢ (IV ×ˢ IV) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hv1_pos : 1 ≤ p.1 := by exact_mod_cast (show (0 : ℝ) < (p.1 : ℝ) by linarith [(hV₁ p.1 hp1).1])
      have hv2_pos : 1 ≤ p.2 := by exact_mod_cast (show (0 : ℝ) < (p.2 : ℝ) by linarith [(hV₁ p.2 hp2).1])
      have hv1_le : p.1 ≤ ⌊2 * V_eff⌋₊ := Nat.le_floor (hV₁ p.1 hp1).2
      have hv2_le : p.2 ≤ ⌊2 * V_eff⌋₊ := Nat.le_floor (hV₁ p.2 hp2).2
      have hg_pos : 1 ≤ p.1.gcd p.2 := Nat.gcd_pos_of_pos_left p.2 hv1_pos
      have hg_le : p.1.gcd p.2 ≤ ⌊2 * V_eff⌋₊ := (Nat.le_of_dvd hv1_pos (Nat.gcd_dvd_left _ _)).trans hv1_le
      have hv1'_pos : 1 ≤ p.1 / p.1.gcd p.2 := Nat.div_pos (Nat.le_of_dvd hv1_pos (Nat.gcd_dvd_left _ _)) hg_pos
      have hv2'_pos : 1 ≤ p.2 / p.1.gcd p.2 := Nat.div_pos (Nat.le_of_dvd hv2_pos (Nat.gcd_dvd_right _ _)) hg_pos
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv1'_pos, (Nat.div_le_self _ _).trans hv1_le⟩,
          Finset.mem_Icc.mpr ⟨hv2'_pos, (Nat.div_le_self _ _).trans hv2_le⟩⟩⟩
    have hsum_img :
        (∑ p ∈ V₁set ×ˢ V₁set, termGV (p.1.gcd p.2) (p.1 / p.1.gcd p.2) (p.2 / p.1.gcd p.2)) =
        ∑ x ∈ (V₁set ×ˢ V₁set).image emb, termGV x.1 x.2.1 x.2.2 :=
      (Finset.sum_image (f := fun x : ℕ × (ℕ × ℕ) => termGV x.1 x.2.1 x.2.2) (g := emb)
        (fun a ha b hb h => hinj ha hb h)).symm
    rw [hsum_img]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hterm_nn x.1 x.2.1 x.2.2)).trans_eq ?_
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_product _ _ _
  -- Swap `g_vv` inside `(v₁', v₂', h₁, h₂)`, sum over `g_vv`, then factor `v₁'` and `v₂'`.
  have htriple_bd :
      (∑ g_vv ∈ IV, ∑ v₁' ∈ IV, ∑ v₂' ∈ IV, termGV g_vv v₁' v₂') ≤
      4 * B ^ 2 * D_bd ^ 3 * (Clog * X_tot ^ (δ / 9)) ^ 3 := by
    have hswap_gv :
        (∑ g_vv ∈ IV, ∑ v₁' ∈ IV, ∑ v₂' ∈ IV, termGV g_vv v₁' v₂') =
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          ∑ v₁' ∈ IV, ∑ v₂' ∈ IV,
            if h₁ * v₂' ≠ h₂ * v₁' then
              (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
                ∑ g_vv ∈ IV,
                  (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ))
            else 0 := by
      -- Push `g_vv` inside `(v₁', v₂', h₁, h₂)`.
      dsimp only [termGV]
      rw [Finset.sum_comm]
      have h1 : ∀ v₁' ∈ IV, (∑ g_vv ∈ IV, ∑ v₂' ∈ IV, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂' ≠ h₂ * v₁' then
              (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ)) *
              (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ))
            else 0) =
          ∑ v₂' ∈ IV, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂' ≠ h₂ * v₁' then
              (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
                ∑ g_vv ∈ IV,
                  (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ))
            else 0 := fun v₁' _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hne : h₁ * v₂' ≠ h₂ * v₁'
        · rw [ite_eq_left hne, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g_vv _ => by rw [ite_eq_left hne]; ring
        · rw [ite_eq_right hne]
          exact Finset.sum_eq_zero fun g_vv _ => ite_eq_right hne
      rw [Finset.sum_congr rfl h1]
      -- Swap `(v₁', v₂')` and `(h₁, h₂)`.
      have h2 : ∀ v₁' ∈ IV, (∑ v₂' ∈ IV, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * v₂' ≠ h₂ * v₁' then
              (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
                ∑ g_vv ∈ IV,
                  (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ))
            else 0) =
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ v₂' ∈ IV,
            if h₁ * v₂' ≠ h₂ * v₁' then
              (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
                ∑ g_vv ∈ IV,
                  (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ))
            else 0 := fun v₁' _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    rw [hswap_gv]
    have hh_each : ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        (∑ v₁' ∈ IV, ∑ v₂' ∈ IV,
          if h₁ * v₂' ≠ h₂ * v₁' then
            (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
              ∑ g_vv ∈ IV,
                (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ))
          else 0) ≤
        D_bd ^ 3 * (Clog * X_tot ^ (δ / 9)) ^ 3 := by
      intro h₁ hh₁ h₂ hh₂
      have hh1_pos : 1 ≤ h₁ := (Finset.mem_Icc.mp hh₁).1
      have hh2_pos : 1 ≤ h₂ := (Finset.mem_Icc.mp hh₂).1
      have hh1_le : (h₁ : ℝ) ≤ 2 * B := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₁).2
      have hh2_le : (h₂ : ℝ) ≤ 2 * B := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₂).2
      have hh1_4X : (h₁ : ℝ) ≤ 4 * X_tot := hh1_le.trans (by
        dsimp only [X_tot]
        calc 2 * B = 2 * (1 * 1 * 1 * B) := by ring
          _ ≤ 4 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) := by gcongr; norm_num)
      have hh2_4X : (h₂ : ℝ) ≤ 4 * X_tot := hh2_le.trans (by
        dsimp only [X_tot]
        calc 2 * B = 2 * (1 * 1 * 1 * B) := by ring
          _ ≤ 4 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) := by gcongr; norm_num)
      have hv_inner : ∀ v₁' ∈ IV, ∀ v₂' ∈ IV,
          (if h₁ * v₂' ≠ h₂ * v₁' then
            (((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)) *
              ∑ g_vv ∈ IV,
                (((((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)).natAbs.gcd g_vv : ℕ) : ℝ) / (g_vv : ℝ))
          else 0) ≤
          (D_bd * (Clog * X_tot ^ (δ / 9))) *
            ((((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) * (((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ))) := by
        intro v₁' hv₁' v₂' hv₂'
        by_cases hne : h₁ * v₂' ≠ h₂ * v₁'
        · rw [ite_eq_left hne]
          set detZ : ℤ := (h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)
          set D : ℕ := detZ.natAbs
          have hdet_ne : detZ ≠ 0 := by
            dsimp only [detZ]; intro h0; apply hne
            have : (h₁ : ℤ) * (v₂' : ℤ) = (h₂ : ℤ) * (v₁' : ℤ) := sub_eq_zero.mp h0
            exact_mod_cast this
          have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr hdet_ne
          have hv1'_le : (v₁' : ℝ) ≤ 2 * V_eff := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv₁').2
          have hv2'_le : (v₂' : ℝ) ≤ 2 * V_eff := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv₂').2
          have hD_le_4X : (D : ℝ) ≤ 4 * X_tot := by
            have hD_R : (D : ℝ) = |(detZ : ℝ)| := by
              dsimp only [D]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            rw [hD_R]; dsimp only [detZ]; push_cast
            have h1 : (h₁ : ℝ) * (v₂' : ℝ) ≤ 4 * B * V_eff := by
              have := mul_le_mul hh1_le hv2'_le (by positivity) (by positivity); linarith
            have h2 : (h₂ : ℝ) * (v₁' : ℝ) ≤ 4 * B * V_eff := by
              have := mul_le_mul hh2_le hv1'_le (by positivity) (by positivity); linarith
            have h1nn : (0 : ℝ) ≤ (h₁ : ℝ) * (v₂' : ℝ) := by positivity
            have h2nn : (0 : ℝ) ≤ (h₂ : ℝ) * (v₁' : ℝ) := by positivity
            have hab : |(h₁ : ℝ) * (v₂' : ℝ) - (h₂ : ℝ) * (v₁' : ℝ)| ≤ 4 * B * V_eff :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            exact hab.trans (by
              dsimp only [X_tot]
              calc 4 * B * V_eff = 4 * (1 * 1 * V_eff * B) := by ring
                _ ≤ 4 * ((a'.natAbs : ℝ) * U_eff * V_eff * B) := by gcongr)
          have hsg := (sum_gcd_div_le hD_pos hV_fl_pos).trans
            (mul_le_mul (hdiv_4X D hD_pos hD_le_4X) hlogV (by positivity) hD_bd_pos.le)
          exact (mul_le_mul_of_nonneg_left hsg (by positivity)).trans_eq (by ring)
        · rw [ite_eq_right hne]; positivity
      refine (Finset.sum_le_sum fun v₁' hv₁' => Finset.sum_le_sum fun v₂' hv₂' => hv_inner v₁' hv₁' v₂' hv₂').trans ?_
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have hs1 := (sum_gcd_div_le hh1_pos hV_fl_pos).trans
        (mul_le_mul (hdiv_4X h₁ hh1_pos hh1_4X) hlogV (by positivity) hD_bd_pos.le)
      have hs2 := (sum_gcd_div_le hh2_pos hV_fl_pos).trans
        (mul_le_mul (hdiv_4X h₂ hh2_pos hh2_4X) hlogV (by positivity) hD_bd_pos.le)
      calc (D_bd * (Clog * X_tot ^ (δ / 9))) *
            ((∑ v₁' ∈ IV, ((h₁.gcd v₁' : ℕ) : ℝ) / (v₁' : ℝ)) *
              (∑ v₂' ∈ IV, ((h₂.gcd v₂' : ℕ) : ℝ) / (v₂' : ℝ)))
          ≤ (D_bd * (Clog * X_tot ^ (δ / 9))) *
              ((D_bd * (Clog * X_tot ^ (δ / 9))) * (D_bd * (Clog * X_tot ^ (δ / 9)))) := by
            gcongr
        _ = D_bd ^ 3 * (Clog * X_tot ^ (δ / 9)) ^ 3 := by ring
    refine (Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hh_each h₁ hh₁ h₂ hh₂).trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hBfl : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by positivity)
    calc (⌊2 * B⌋₊ : ℝ) * ((⌊2 * B⌋₊ : ℝ) * (D_bd ^ 3 * (Clog * X_tot ^ (δ / 9)) ^ 3))
        ≤ (2 * B) * ((2 * B) * (D_bd ^ 3 * (Clog * X_tot ^ (δ / 9)) ^ 3)) := by gcongr
      _ = 4 * B ^ 2 * D_bd ^ 3 * (Clog * X_tot ^ (δ / 9)) ^ 3 := by ring
  have hcombine := mul_le_mul_of_nonneg_left (hreidx.trans htriple_bd) hCpref_nn
  refine hcombine.trans_eq ?_
  have hpow9 : (X_tot ^ (δ / 9)) ^ 9 = X_tot ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1; ring
  dsimp only [C_pref, D_bd, C]
  calc C_F0 * (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * (Cd * (4 : ℝ) ^ (δ / 9) * X_tot ^ (δ / 9)) ^ 2 *
        (Clog * X_tot ^ (δ / 9)) *
        (4 * B ^ 2 * (Cd * (4 : ℝ) ^ (δ / 9) * X_tot ^ (δ / 9)) ^ 3 * (Clog * X_tot ^ (δ / 9)) ^ 3)
      = (4 * C_F0 * Cd ^ 5 * Clog ^ 4 * ((4 : ℝ) ^ (δ / 9)) ^ 5) *
          (K_j / (r' : ℝ)) * (a'.natAbs : ℝ) * B ^ 2 * (X_tot ^ (δ / 9)) ^ 9 := by ring
    _ = _ := by rw [hpow9]

set_option maxHeartbeats 1200000 in
/-- High-frequency `|m₀| > 2^J_M` Fourier tail bound for `stage2Off2Tail`. -/
theorem stage2Off2Tail_bound {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {J_M : ℕ} {s_r : ℤ} {r_eff g_k r' g_kv v_0 : ℕ}
        (hv0_cop : v_0.Coprime r_eff) (hr_eff : 1 ≤ r_eff)
        {a' s_h : ℤ} {B ξ U_eff V_eff K_j : ℝ}
        {V₁set : Finset ℕ} {c_V : ℕ → ℂ},
        s_r = 1 ∨ s_r = -1 →
        1 ≤ r' → 1 ≤ g_k → 1 ≤ g_kv →
        1 ≤ U_eff → 1 ≤ V_eff → 1 ≤ B → 0 < K_j →
        (∀ v ∈ V₁set, V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff) →
        (∀ v ∈ V₁set, ‖c_V v‖ ≤ 1) →
        ‖stage2Off2Tail J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
          C * ((g_k * g_kv : ℕ) : ℝ) * U_eff ^ 2 * V_eff ^ 4 * B ^ 2 *
            (12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1) := by
  obtain ⟨Cf, hCf, htrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN
  refine ⟨576 * Cf, by positivity, ?_⟩
  intro J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff a' s_h B ξ U_eff V_eff K_j V₁set c_V
    hs_r hr' hgk hgkv hU1 hV1 hB1 hK hV₁ hcV
  let : NeZero r_eff := ⟨by omega⟩
  have hsr_sq : s_r * s_r = 1 := by rcases hs_r with rfl | rfl <;> norm_num
  have hWbd : ∀ h : ℕ, ‖stage2WeightB B ξ (h : ℝ)‖ ≤ 1 := fun h => by
    unfold stage2WeightB stage2WeightUnit
    rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_dyadicBump_le_one _
  set H : ℕ := 2 ^ J_M
  have hH_pos : 1 ≤ H := Nat.one_le_pow J_M 2 (by norm_num)
  have hHR : (H : ℝ) = (2 : ℝ) ^ J_M := by dsimp only [H]; push_cast; rfl
  -- Bound each inner `m₀`-tail term using `fourier_tsum_trunc_bound`.
  have htail_inner : ∀ {Q_mod : ℕ} (hQ : 1 ≤ Q_mod) (b_shift E : ℤ),
      (Q_mod : ℝ) ≤ 12 * ((g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 →
      ‖(((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((∑' m₀ : ℤ,
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
              kloostermanSumSafe Q_mod m₀ E) -
          (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSumSafe Q_mod 0 E) -
          ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
            (smoothFreqCut J_M m₀ : ℂ) *
              𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
              kloostermanSumSafe Q_mod m₀ E)‖ ≤
      12 * Cf * ((g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 *
        (12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1) := by
    intro Q_mod hQ b_shift E hQ_le
    set α : ℝ := K_j / ((r' * Q_mod : ℕ) : ℝ)
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have harg_eq : ∀ m : ℤ, ((m : ℝ) * α) = ((m : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) := fun m => by
      dsimp only [α]; rw [Nat.cast_mul]; ring
    let e : ℤ ≃ ℤ := {
      toFun := fun m => -s_r * m
      invFun := fun m₀ => -s_r * m₀
      left_inv := fun m => by linear_combination m * hsr_sq
      right_inv := fun m₀ => by linear_combination m₀ * hsr_sq
    }
    let c0 (m : ℤ) : ℂ :=
      crossCuspExp ((((-s_r * m) * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
        kloostermanSumSafe Q_mod (-s_r * m) E
    let wcut (m : ℤ) : ℝ := if m = 0 then 0 else 1 - smoothFreqCut J_M m
    let c' (m : ℤ) : ℂ := (wcut m : ℂ) * c0 m
    have hc0_bd : ∀ m : ℤ, ‖c0 m‖ ≤ (Q_mod : ℝ) := fun m => by
      dsimp only [c0]; rw [norm_mul, crossCuspExp_norm, one_mul]
      exact norm_kloostermanSumSafe_le Q_mod _ _
    have hcut_range : ∀ m : ℤ, m ≠ 0 → 0 ≤ smoothFreqCut J_M m ∧ smoothFreqCut J_M m ≤ 1 := by
      intro m hm
      unfold smoothFreqCut
      have hpos : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
      have htele : (∑ j ∈ Finset.range (J_M + 1), dyadicBump ((m.natAbs : ℝ) / (2 : ℝ) ^ j)) =
          dyadicStep (m.natAbs : ℝ) - dyadicStep ((m.natAbs : ℝ) / (2 : ℝ) ^ (J_M + 1)) := by
        clear * -
        induction J_M with
        | zero => simp [dyadicBump]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]; dsimp only [dyadicBump]
          rw [show (m.natAbs : ℝ) / (2 : ℝ) ^ (k + 1) / 2 = (m.natAbs : ℝ) / (2 : ℝ) ^ (k + 2) by
            rw [div_div, ← pow_succ]]
          ring
      rw [htele, dyadicStep_one_of_ge hpos]
      dsimp only [dyadicStep]
      have h0 := Real.smoothTransition.nonneg (2 * ((m.natAbs : ℝ) / (2 : ℝ) ^ (J_M + 1)) - 1)
      have h1 := Real.smoothTransition.le_one (2 * ((m.natAbs : ℝ) / (2 : ℝ) ^ (J_M + 1)) - 1)
      exact ⟨by linarith, by linarith⟩
    have hc'_bd : ∀ m : ℤ, ‖c' m‖ ≤ (Q_mod : ℝ) := fun m => by
      dsimp only [c', wcut]
      by_cases hm : m = 0
      · rw [ite_eq_left hm, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
      · rw [ite_eq_right hm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hr := hcut_range m hm
        have hw1 : |1 - smoothFreqCut J_M m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_mul hw1 (hc0_bd m) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hc'_zero_Icc : ∀ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c' m = 0 := by
      intro m hm
      dsimp only [c', wcut]
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0, Complex.ofReal_zero, zero_mul]
      · rw [ite_eq_right hm0]
        have hI := Finset.mem_Icc.mp hm
        have hab : m.natAbs ≤ H := by omega
        have h1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm0
        have h2 : (m.natAbs : ℝ) ≤ (2 : ℝ) ^ J_M := by rw [← hHR]; exact_mod_cast hab
        have hcut1 : smoothFreqCut J_M m = 1 := sum_dyadicBump_eq_one J_M h1 h2
        rw [hcut1, sub_self, Complex.ofReal_zero, zero_mul]
    have hcut_zero_out : ∀ m : ℤ, m ∉ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m => m ≠ 0) →
        m ≠ 0 → smoothFreqCut J_M m = 0 := by
      intro m hnot hm0
      have hgt : (2 : ℤ) ^ (J_M + 1) < (m.natAbs : ℤ) := by
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with (h1 | h2) | h3
        · omega
        · omega
        · exact False.elim (h3 hm0)
      unfold smoothFreqCut
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ J_M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hgtR : 2 < (m.natAbs : ℝ) / (2 : ℝ) ^ j := by
        rw [lt_div_iff₀ (by positivity)]
        have h1 : (2 : ℝ) ^ (J_M + 1) < (m.natAbs : ℝ) := by exact_mod_cast hgt
        have h2 : 2 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (J_M + 1) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      exact dyadicBump_eq_zero_of_not_mem fun hm => not_lt_of_ge hm.2 hgtR
    -- Express the difference in `htail_inner` as `∑' m : ℤ, 𝓕 dispPhiS (m * α) * c' m`.
    have hsumm_all : Summable (fun m : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c0 m) := by
      set L : ℝ := α⁻¹
      have hLpos : 0 < L := inv_pos.mpr hα_pos
      have h1 := (summable_schwartz_fourier_scaled dispPhiS hLpos).norm
      have h2 : Summable (fun m : ℤ => (Q_mod : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α)‖) := by
        have hrew : (fun m : ℤ => (Q_mod : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α)‖) =
            fun m : ℤ => ((Q_mod : ℝ) * L) * ‖((L⁻¹ : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) / L)‖ := by
          funext m
          rw [show (m : ℝ) * α = (m : ℝ) / L by dsimp only [L]; rw [div_inv_eq_mul],
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos),
            ← mul_assoc, mul_assoc (Q_mod : ℝ), mul_inv_cancel₀ hLpos.ne', mul_one]
        rw [hrew]; exact h1.mul_left _
      exact Summable.of_norm_bounded h2 fun m => by
        rw [norm_mul, mul_comm (Q_mod : ℝ)]; exact mul_le_mul_of_nonneg_left (hc0_bd m) (norm_nonneg _)
    set S_cut : Finset ℤ := (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m => m ≠ 0)
    have hreidx_tsum :
        (∑' m₀ : ℤ,
            𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
              kloostermanSumSafe Q_mod m₀ E) =
        ∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c0 m := by
      rw [← Equiv.tsum_eq e]
      refine tsum_congr fun m => ?_
      have he : e m = -s_r * m := rfl
      rw [he]
      dsimp only [c0]
      have hsr_m : -s_r * (-s_r * m) = m := by linear_combination m * hsr_sq
      rw [hsr_m, harg_eq m, mul_assoc]
    have hreidx_cut :
        (∑ m₀ ∈ S_cut,
            (smoothFreqCut J_M m₀ : ℂ) *
              𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
              crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
              kloostermanSumSafe Q_mod m₀ E) =
        ∑ m ∈ S_cut, (smoothFreqCut J_M m : ℂ) * (𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c0 m) := by
      refine Finset.sum_bij (fun m₀ _ => -s_r * m₀) ?_ ?_ ?_ ?_
      · intro m₀ hm₀
        obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hm₀
        have hI' := Finset.mem_Icc.mp hI
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
        · rcases hs_r with rfl | rfl <;> constructor <;> omega
        · rcases hs_r with rfl | rfl <;> omega
      · intro m₁ _ m₂ _ hEq
        have := congrArg (fun z => -s_r * z) hEq
        linear_combination this - (m₁ - m₂) * hsr_sq
      · intro m hm
        obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hm
        have hI' := Finset.mem_Icc.mp hI
        refine ⟨-s_r * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩, by linear_combination m * hsr_sq⟩
        · rcases hs_r with rfl | rfl <;> constructor <;> omega
        · rcases hs_r with rfl | rfl <;> omega
      · intro m₀ _
        have hsr_m : -s_r * (-s_r * m₀) = m₀ := by linear_combination m₀ * hsr_sq
        have hcut_eq : smoothFreqCut J_M (-s_r * m₀) = smoothFreqCut J_M m₀ := by
          unfold smoothFreqCut
          rw [Int.natAbs_mul, Int.natAbs_neg, show s_r.natAbs = 1 by rcases hs_r with rfl | rfl <;> rfl, one_mul]
        dsimp only [c0]
        rw [hcut_eq, hsr_m, harg_eq (-s_r * m₀)]; ring
    have hzero_term : 𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSumSafe Q_mod 0 E =
        𝓕 (dispPhiS : ℝ → ℂ) (((0 : ℤ) : ℝ) * α) * c0 0 := by
      dsimp only [c0]; simp [crossCuspExp_zero]
    have hdiff_eq :
        ((∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c0 m) -
          (𝓕 (dispPhiS : ℝ → ℂ) (((0 : ℤ) : ℝ) * α) * c0 0) -
          ∑ m ∈ S_cut, (smoothFreqCut J_M m : ℂ) * (𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c0 m)) =
        (∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c' m) -
          ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c' m := by
      have hfin0 : (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c' m) = 0 :=
        Finset.sum_eq_zero fun m hm => by rw [hc'_zero_Icc m hm, mul_zero]
      rw [hfin0, sub_zero]
      let g_sub (m : ℤ) : ℂ :=
        (if m = 0 then (1 : ℂ) else if m ∈ S_cut then (smoothFreqCut J_M m : ℂ) else 0) *
          (𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c0 m)
      have hgsub_sum :
          (𝓕 (dispPhiS : ℝ → ℂ) (((0 : ℤ) : ℝ) * α) * c0 0) +
            ∑ m ∈ S_cut, (smoothFreqCut J_M m : ℂ) * (𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * α) * c0 m) =
          ∑' m : ℤ, g_sub m := by
        have h0not : (0 : ℤ) ∉ S_cut := fun h => (Finset.mem_filter.mp h).2 rfl
        rw [tsum_eq_sum (s := insert (0 : ℤ) S_cut) (fun m hm => by
          dsimp only [g_sub]
          have h1 : m ≠ 0 := fun h0 => hm (h0 ▸ Finset.mem_insert_self _ _)
          have h2 : m ∉ S_cut := fun hs => hm (Finset.mem_insert_of_mem hs)
          rw [ite_eq_right h1, ite_eq_right h2, zero_mul])]
        rw [Finset.sum_insert h0not]
        refine congrArg₂ (· + ·) ?_ ?_
        · dsimp only [g_sub]; rw [ite_eq_left rfl, one_mul]
        · refine Finset.sum_congr rfl fun m hm => ?_
          dsimp only [g_sub]
          rw [ite_eq_right (Finset.mem_filter.mp hm).2, ite_eq_left hm]
      have hsumm_sub : Summable g_sub :=
        summable_of_ne_finset_zero (s := insert (0 : ℤ) S_cut) fun m hm => by
          dsimp only [g_sub]
          have h1 : m ≠ 0 := fun h0 => hm (h0 ▸ Finset.mem_insert_self _ _)
          have h2 : m ∉ S_cut := fun hs => hm (Finset.mem_insert_of_mem hs)
          rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
      rw [sub_sub, hgsub_sum, ← hsumm_all.tsum_sub hsumm_sub]
      refine tsum_congr fun m => ?_
      dsimp only [g_sub, c', wcut]
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]; simp
      · rw [ite_eq_right hm0, ite_eq_right hm0]
        by_cases hms : m ∈ S_cut
        · rw [ite_eq_left hms, Complex.ofReal_sub, Complex.ofReal_one]; ring
        · rw [ite_eq_right hms, hcut_zero_out m hms hm0, sub_zero, Complex.ofReal_one]; ring
    rw [hreidx_tsum, hreidx_cut, hzero_term, hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα_pos]
    have hbd := htrunc hα_pos (Nat.cast_nonneg Q_mod) hH_pos c' hc'_bd
    refine (mul_le_mul_of_nonneg_left hbd hα_pos.le).trans ?_
    have hcancel : α * (Cf * (Q_mod : ℝ) * (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α)) =
        Cf * (Q_mod : ℝ) * (((r' * Q_mod : ℕ) : ℝ) / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1) := by
      rw [hHR]
      have hinv : (α * (2 : ℝ) ^ J_M)⁻¹ = ((r' * Q_mod : ℕ) : ℝ) / (K_j * (2 : ℝ) ^ J_M) := by
        dsimp only [α]; field_simp [hK.ne']
      rw [hinv]; field_simp [hα_pos.ne']
    rw [hcancel]
    have hrQ_le : ((r' * Q_mod : ℕ) : ℝ) ≤ 12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 := by
      rw [Nat.cast_mul]
      calc (r' : ℝ) * (Q_mod : ℝ) ≤ (r' : ℝ) * (12 * ((g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2) :=
            mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _)
        _ = 12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 := by push_cast; ring
    have hpow_le : (((r' * Q_mod : ℕ) : ℝ) / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1) ≤
        (12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hrQ_le (by positivity)) (N - 1)
    calc Cf * (Q_mod : ℝ) * (((r' * Q_mod : ℕ) : ℝ) / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1)
        ≤ Cf * (12 * ((g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2) *
            (12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ_le hCf.le) hpow_le (by positivity) (by positivity)
      _ = _ := by ring
  -- Sum `htail_inner` over `(v₁, v₂, h₁, h₂, u₁)`.
  set M_in : ℝ := 12 * Cf * ((g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 *
      (12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1)
  have hMin_nn : 0 ≤ M_in := by dsimp only [M_in]; positivity
  unfold stage2Off2Tail
  refine (norm_sum_le _ _).trans ?_
  have hv_card : (V₁set.card : ℝ) ≤ 2 * V_eff := by
    have hsub : V₁set ⊆ Finset.Icc 1 ⌊2 * V_eff⌋₊ := fun v hv =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (v : ℝ) by linarith [(hV₁ v hv).1]),
        Nat.le_floor (hV₁ v hv).2⟩
    exact ((by exact_mod_cast Finset.card_le_card hsub : (V₁set.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * V_eff⌋₊).card : ℝ)).trans_eq
      (by simp)).trans (Nat.floor_le (by positivity))
  have hv_each : ∀ v₁ ∈ V₁set, ∀ v₂ ∈ V₁set,
      let g_vv := v₁.gcd v₂; let v₁' := v₁ / g_vv; let v₂' := v₂ / g_vv
      let b_shift : ℤ :=
        -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
      ‖(c_V v₁ * starRingEnd ℂ (c_V v₂)) *
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if h₁ * v₂ ≠ h₂ * v₁ then
            (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((∑' m₀ : ℤ,
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
                  (𝓕 (dispPhiS : ℝ → ℂ) 0 *
                    kloostermanSumSafe Q_mod 0
                      (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
                  ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                    (smoothFreqCut J_M m₀ : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ))))
          else 0‖ ≤
      (2 * B) ^ 2 * (3 * U_eff) * M_in := by
    intro v₁ hv₁ v₂ hv₂ g_vv v₁' v₂' b_shift
    have hv1_pos : 1 ≤ v₁ := by exact_mod_cast (show (0 : ℝ) < (v₁ : ℝ) by linarith [(hV₁ v₁ hv₁).1])
    have hv2_pos : 1 ≤ v₂ := by exact_mod_cast (show (0 : ℝ) < (v₂ : ℝ) by linarith [(hV₁ v₂ hv₂).1])
    have hg_vv_pos : 1 ≤ g_vv := Nat.gcd_pos_of_pos_left v₂ hv1_pos
    have hv1'_pos : 1 ≤ v₁' := Nat.div_pos (Nat.le_of_dvd hv1_pos (Nat.gcd_dvd_left v₁ v₂)) hg_vv_pos
    have hv2'_pos : 1 ≤ v₂' := Nat.div_pos (Nat.le_of_dvd hv2_pos (Nat.gcd_dvd_right v₁ v₂)) hg_vv_pos
    have hgv_prod : g_vv * v₁' * v₂' ≤ v₁ * v₂ := by
      have h1 : g_vv * v₁' = v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left v₁ v₂)
      rw [h1]; exact Nat.mul_le_mul_left v₁ (Nat.div_le_self v₂ g_vv)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hc12 : ‖c_V v₁‖ * ‖c_V v₂‖ ≤ 1 :=
      (mul_le_mul (hcV v₁ hv₁) (hcV v₂ hv₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    refine (mul_le_mul_of_nonneg_right hc12 (norm_nonneg _)).trans ?_
    rw [one_mul]
    have hh_each : ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        ‖if h₁ * v₂ ≠ h₂ * v₁ then
            (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
            ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
              let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
              (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((∑' m₀ : ℤ,
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
                  (𝓕 (dispPhiS : ℝ → ℂ) 0 *
                    kloostermanSumSafe Q_mod 0
                      (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
                  ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                    (smoothFreqCut J_M m₀ : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ))))
          else 0‖ ≤ (3 * U_eff) * M_in := by
      intro h₁ _ h₂ _
      split_ifs with hne
      · rw [norm_mul, norm_mul, RCLike.norm_conj]
        have hW12 : ‖stage2WeightB B ξ (h₁ : ℝ)‖ * ‖stage2WeightB B ξ (h₂ : ℝ)‖ ≤ 1 :=
          (mul_le_mul (hWbd h₁) (hWbd h₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        refine (mul_le_mul_of_nonneg_right hW12 (norm_nonneg _)).trans ?_
        rw [one_mul]
        refine (norm_sum_le _ _).trans ?_
        have hu1_bd : ∀ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
            let Q_mod := g_k * g_kv * g_vv * v₁' * v₂' * u₁
            ‖(dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((K_j / ((r' * Q_mod : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((∑' m₀ : ℤ,
                  𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod m₀
                      (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
                (𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  kloostermanSumSafe Q_mod 0
                    (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ)))) -
                ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                  (smoothFreqCut J_M m₀ : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod m₀
                      (-s_h * a' * ((h₁ : ℤ) * (v₂' : ℤ) - (h₂ : ℤ) * (v₁' : ℤ))))‖ ≤ M_in := by
          intro u₁ hu₁ Q_mod
          have hu1_pos : 1 ≤ u₁ := (Finset.mem_Icc.mp hu₁).1
          have hQ_pos : 1 ≤ Q_mod := Nat.succ_le_of_lt (by dsimp only [Q_mod]; positivity)
          have hu1_le : (u₁ : ℝ) ≤ 3 * U_eff := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hu₁).2
          have hQ_le : (Q_mod : ℝ) ≤ 12 * ((g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 := by
            have h1 : (g_vv * v₁' * v₂' : ℝ) ≤ (v₁ : ℝ) * (v₂ : ℝ) := by exact_mod_cast hgv_prod
            have h2 : (v₁ : ℝ) * (v₂ : ℝ) ≤ (2 * V_eff) * (2 * V_eff) :=
              mul_le_mul (hV₁ v₁ hv₁).2 (hV₁ v₂ hv₂).2 (by positivity) (by positivity)
            dsimp only [Q_mod]
            calc ((g_k * g_kv * g_vv * v₁' * v₂' * u₁ : ℕ) : ℝ)
                = ((g_k * g_kv : ℕ) : ℝ) * ((g_vv : ℝ) * (v₁' : ℝ) * (v₂' : ℝ)) * (u₁ : ℝ) := by push_cast; ring
              _ ≤ ((g_k * g_kv : ℕ) : ℝ) * ((2 * V_eff) * (2 * V_eff)) * (3 * U_eff) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)) hu1_le (by positivity) (by positivity)
              _ = 12 * ((g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 := by ring
          rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
          refine (mul_le_mul (dispPhi_le_one _) (htail_inner hQ_pos b_shift _ hQ_le)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        refine (Finset.sum_le_sum hu1_bd).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hMin_nn
      · rw [norm_zero]; positivity
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun h₁ hh₁ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ hh₂ => hh_each h₁ hh₁ h₂ hh₂)).trans ?_)
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hBfl : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by positivity)
    calc (⌊2 * B⌋₊ : ℝ) * ((⌊2 * B⌋₊ : ℝ) * (3 * U_eff * M_in))
        ≤ (2 * B) * ((2 * B) * (3 * U_eff * M_in)) := by gcongr
      _ = (2 * B) ^ 2 * (3 * U_eff) * M_in := by ring
  refine (Finset.sum_le_sum fun v₁ hv₁ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₂ hv₂ => hv_each v₁ hv₁ v₂ hv₂)).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  calc (V₁set.card : ℝ) * ((V₁set.card : ℝ) * ((2 * B) ^ 2 * (3 * U_eff) * M_in))
      ≤ (2 * V_eff) * ((2 * V_eff) * ((2 * B) ^ 2 * (3 * U_eff) * M_in)) := by gcongr
    _ = 576 * Cf * ((g_k * g_kv : ℕ) : ℝ) * U_eff ^ 2 * V_eff ^ 4 * B ^ 2 *
          (12 * ((r' * g_k * g_kv : ℕ) : ℝ) * U_eff * V_eff ^ 2 / (K_j * (2 : ℝ) ^ J_M)) ^ (N - 1) := by
        dsimp only [M_in]; ring

end MaynardPascadi.Part2DispStage2B
end
