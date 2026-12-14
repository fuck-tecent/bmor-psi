import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2KuzAux

/-!
`Part2KuzSmallN`: Weil bound for `stage2GeomBlockGrouped` in the tiny-`N_dy` regime `N_dy < scale`.
When `N_dy < scale`, only `n_R = scale` survives in `bilDiffCoeff`, each coprime pair `(u, v)` has at most
`2 * K_B + 1 ≤ 3 * K_B` solutions `(h₁, h₂)` to `u * h₁ = 1 + v * h₂`, and the Weil bound on
`kloostermanSumSafe (s * c) m_L (ε_kuz * scale)` saves `√(S_ref * U_eff)` over the trivial bound,
yielding a massive `+3/16` power saving uniformly across all `G, B, Q`.
-/

noncomputable section

namespace MaynardPascadi.Part2Kuznetsov

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate Real
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open PascadiTwf.Bilinear
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2B

/-- Safe Weil bound on `kloostermanSumSafe q a b` for `1 ≤ q` and `b ≠ 0`. -/
theorem norm_kloostermanSumSafe_le_weil {q : ℕ} {a b : ℤ} (hq : 1 ≤ q) (hb : b ≠ 0) :
    ‖kloostermanSumSafe q a b‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (b.natAbs : ℝ) * Real.sqrt (q : ℝ) := by
  let : NeZero q := ⟨by omega⟩
  rw [kloostermanSumSafe_eq]
  refine (norm_kloostermanSum_le_weil (a : ZMod q) (b : ZMod q)).trans ?_
  set d : ℕ := ((a : ZMod q).val.gcd (b : ZMod q).val).gcd q
  have hd_bval : d ∣ (b : ZMod q).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hd_q : d ∣ q := Nat.gcd_dvd_right _ _
  have hcast_eq : ((((b : ZMod q).val : ℤ) : ZMod q)) = (b : ZMod q) := by simp
  have hq_dvd_sub : (q : ℤ) ∣ (b : ℤ) - ((b : ZMod q).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast_eq
  have hd_dvd_sub : (d : ℤ) ∣ b - ((b : ZMod q).val : ℤ) :=
    (Int.ofNat_dvd.mpr hd_q).trans hq_dvd_sub
  have hd_dvd_bZ : (d : ℤ) ∣ b := by
    have h1 := dvd_add hd_dvd_sub (Int.ofNat_dvd.mpr hd_bval)
    simpa only [sub_add_cancel] using h1
  have hd_le : d ≤ b.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp hd_dvd_bZ)
  have hd_leR : (d : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast hd_le
  gcongr

/-- Elementary telescoping bound `∑_{c=1}^N 1 / √c ≤ 2 √N`. -/
theorem sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ c ∈ Finset.Icc 1 N, (1 / Real.sqrt (c : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    refine (add_le_add le_rfl ih).trans ?_
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hs1_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
    have hs0_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
      rw [Real.sq_sqrt hn1_pos.le]; push_cast; ring
    have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [add_comm, ← le_sub_iff_add_le', div_le_iff₀ hs1_pos]
    have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
      linear_combination hsq1 - hsq0
    nlinarith

/-- For coprime `u, v` with `1 ≤ u`, at most `M / u + 1` integers `h₂ ∈ [1, M]` satisfy `u ∣ 1 + v * h₂`. -/
theorem card_coprime_linear_cong_le {u v M : ℕ} (_hu : 1 ≤ u) (hcop : u.Coprime v) :
    ((Finset.Icc 1 M).filter (fun h₂ => u ∣ 1 + v * h₂)).card ≤ M / u + 1 := by
  have hle : ((Finset.Icc 1 M).filter (fun h₂ => u ∣ 1 + v * h₂)).card ≤
      (Finset.range (M / u + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun h₂ => h₂ / u) ?_ ?_
    · intro h₂ hh₂
      have hm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm))
    · intro a ha b hb hdiv
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      have hmod : a % u = b % u := by
        have hstep : ∀ x y : ℕ, x ≤ y → u ∣ 1 + v * x → u ∣ 1 + v * y → x % u = y % u := by
          intro x y hxy hdx hdy
          have hsub : (1 + v * y) - (1 + v * x) = v * (y - x) := by
            rw [Nat.mul_sub]
            have : v * x ≤ v * y := Nat.mul_le_mul_left v hxy
            omega
          have hdvd_mul : u ∣ v * (y - x) := by
            rw [← hsub]; exact Nat.dvd_sub hdy hdx
          have hdvd_diff : u ∣ y - x := hcop.dvd_of_dvd_mul_left hdvd_mul
          obtain ⟨k, hk⟩ := hdvd_diff
          have hy : y = x + u * k := by omega
          rw [hy, Nat.add_mul_mod_self_left]
        rcases le_total a b with hab | hba
        · exact hstep a b hab hda hdb
        · exact (hstep b a hba hdb hda).symm
      have h1 := Nat.div_add_mod a u
      have h2 := Nat.div_add_mod b u
      dsimp only at hdiv
      rw [← h1, ← h2, hdiv, hmod]
  simpa [Finset.card_range] using hle

set_option maxHeartbeats 600000 in
/-- Weil bound for `stage2GeomBlockGrouped` in the tiny-`N_dy` regime `N_dy < scale`. -/
theorem stage2GeomBlockGrouped_smallN_weil_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {g_k g_kv r_eff scale : ℕ} {b_eff ε_kuz : ℤ} {B M_dy N_dy U_eff V_eff G_lo G_hi K_B η ζ : ℝ}
        {W₁ W₂ : ℝ → ℂ} {Gset : Finset ℕ} {PairsOf : ℕ → Finset (ℕ × ℕ)}
        {α_gp : ℕ → (ℕ × ℕ) → ℂ},
        1 ≤ g_k → 1 ≤ g_kv → 1 ≤ scale → 1 ≤ U_eff → 1 ≤ V_eff →
        0 < G_lo → G_lo ≤ G_hi → G_hi ≤ (3 / 2 : ℝ) * G_lo → G_hi ≤ 3 * V_eff →
        1 ≤ K_B → 1 ≤ B → B ≤ K_B * (max 1 ⌊V_eff / G_hi⌋₊ : ℝ) →
        1 ≤ M_dy → 1 ≤ N_dy → N_dy < (scale : ℝ) → |ε_kuz| = 1 →
        (∀ x, ‖W₁ x‖ ≤ 1) → (∀ x, ‖W₂ x‖ ≤ 1) →
        (∀ g_vv ∈ Gset, 1 ≤ g_vv ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi) →
        (∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
          p.1.Coprime p.2 ∧
          V_eff ≤ ((g_vv * p.1 : ℕ) : ℝ) ∧ ((g_vv * p.1 : ℕ) : ℝ) ≤ 2 * V_eff ∧
          V_eff ≤ ((g_vv * p.2 : ℕ) : ℝ) ∧ ((g_vv * p.2 : ℕ) : ℝ) ≤ 2 * V_eff) →
        (∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv, ‖α_gp g_vv p‖ ≤ 1) →
        let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
        let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
        let U_ref : ℝ := max 1 (V_eff / G_hi)
        ‖stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
            Gset PairsOf α_gp‖ ≤
          C * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ *
            (Gset.card : ℝ) * U_ref ^ 2 * M_dy * K_B * Real.sqrt (U_eff / S_ref) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow hδ
  set C : ℝ := 54 * (100 * Cτ * (12006 : ℝ) ^ δ)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy U_eff V_eff G_lo G_hi K_B η ζ
    W₁ W₂ Gset PairsOf α_gp hgk hgkv hscale hU hV1 hGlo hG_le hG_rat hG_3V hKB hB hB_le
    hM hN hN_lt hε hW₁ hW₂ hG hP hα S_ref X_geom U_ref
  have hGhi_pos : 0 < G_hi := lt_of_lt_of_le hGlo hG_le
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  have hMpos : 0 < M_dy := by linarith
  have hNpos : 0 < N_dy := by linarith
  have hsc_posR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hε_ne : ε_kuz ≠ 0 := by intro h; rw [h, abs_zero] at hε; norm_num at hε
  have hεsc_ne : ε_kuz * (scale : ℤ) ≠ 0 := mul_ne_zero hε_ne (by omega)
  have hεsc_abs : (ε_kuz * (scale : ℤ)).natAbs = scale := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : ε_kuz.natAbs = 1 := by
      rcases (abs_eq (show (0 : ℤ) ≤ 1 by norm_num)).mp hε with h | h <;> simp [h]
    rw [h1, one_mul]
  unfold stage2GeomBlockGrouped
  rw [norm_mul, crossCuspExp_norm, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hper_g : ∀ g_vv ∈ Gset,
      ‖∑ p ∈ PairsOf g_vv, α_gp g_vv p *
        ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊, ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
          (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
            crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
          bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
          geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤
      C * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ * U_ref ^ 2 * M_dy * K_B * Real.sqrt (U_eff / S_ref) := by
    intro g_vv hg_vv
    have hgp := hG g_vv hg_vv
    have hg_posR : (0 : ℝ) < (g_vv : ℝ) := Nat.cast_pos.mpr hgp.1
    refine (norm_sum_le _ _).trans ?_
    have hper_p : ∀ p ∈ PairsOf g_vv,
        ‖α_gp g_vv p * ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊, ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
          (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
            crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
          bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
          geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤
        (2 * M_dy) * (3 * K_B) *
          (100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ * Real.sqrt (U_eff / S_ref)) := by
      intro p hp
      have hpp := hP g_vv hg_vv p hp
      have hp1_pos : 1 ≤ p.1 := by
        have hmul : (g_vv : ℝ) * (p.1 : ℝ) = ((g_vv * p.1 : ℕ) : ℝ) := by push_cast; rfl
        exact_mod_cast (show (0 : ℝ) < (p.1 : ℝ) by nlinarith [hpp.2.1, hV1, hg_posR])
      have hp1_ge_U0 : max 1 ⌊V_eff / G_hi⌋₊ ≤ p.1 := by
        have hge : V_eff / G_hi ≤ (p.1 : ℝ) := by
          have h1 : V_eff ≤ (g_vv : ℝ) * (p.1 : ℝ) := by exact_mod_cast hpp.2.1
          have h2 : V_eff ≤ G_hi * (p.1 : ℝ) := h1.trans (mul_le_mul_of_nonneg_right hgp.2.2 (Nat.cast_nonneg _))
          exact (div_le_iff₀ hGhi_pos).mpr (by linarith)
        exact max_le hp1_pos (Nat.floor_le_of_le hge)
      have hB_p1 : B ≤ K_B * (p.1 : ℝ) :=
        hB_le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hp1_ge_U0) (by positivity))
      have hs_bd : S_ref ≤ ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ∧
          ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ≤ 6 * S_ref := by
        have hrew : ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) =
            ((g_k * g_kv : ℕ) : ℝ) * (((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ)) / (g_vv : ℝ) := by
          push_cast; field_simp [hg_posR.ne']
        rw [hrew]; dsimp only [S_ref]
        constructor
        · have hnum : V_eff ^ 2 ≤ ((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ) := by
            rw [sq]; exact mul_le_mul hpp.2.1 hpp.2.2.2.1 (by positivity) (by positivity)
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) hg_posR hgp.2.2
        · have hnum : ((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ) ≤ 4 * V_eff ^ 2 := by
            have := mul_le_mul hpp.2.2.1 hpp.2.2.2.2 (by positivity) (by positivity); linarith
          calc ((g_k * g_kv : ℕ) : ℝ) * (((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ)) / (g_vv : ℝ)
              ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) / G_lo :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) hGlo hgp.2.1
            _ ≤ 6 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) := by
                rw [show 6 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) =
                    ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * (3 / 2) / G_hi by ring,
                  div_le_div_iff₀ hGlo hGhi_pos]
                have hnn : (0 : ℝ) ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) := by positivity
                calc ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * G_hi
                    ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * ((3 / 2 : ℝ) * G_lo) :=
                      mul_le_mul_of_nonneg_left hG_rat hnn
                  _ = _ := by ring
      have hs_pos : 1 ≤ g_k * g_kv * g_vv * p.1 * p.2 := by
        exact_mod_cast (show (0 : ℝ) < ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) by linarith [hs_bd.1])
      rw [norm_mul]
      refine (mul_le_mul (hα g_vv hg_vv p hp) (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      have hbil_sc : ‖bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 scale‖ ≤ 3 * K_B := by
        have hbil_step : ‖bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 scale‖ ≤
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if scale * p.1 * h₁ = scale + scale * p.2 * h₂ then (1 : ℝ) else 0 := by
          unfold bilDiffCoeff; rw [norm_mul]
          have hχ1 : ‖stage2WeightUnit (-ζ / 2) ((scale : ℝ) / N_dy)‖ ≤ 1 := by
            unfold stage2WeightUnit
            rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact abs_dyadicBump_le_one _
          refine (mul_le_mul hχ1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_)))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          split_ifs
          · simp only [zero_mul, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul]
            exact (mul_le_mul (hW₁ _) (hW₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          · rw [norm_zero]
        refine hbil_step.trans ?_
        rw [Finset.sum_comm]
        have hinner_h2 : ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if scale * p.1 * h₁ = scale + scale * p.2 * h₂ then (1 : ℝ) else 0) ≤
            if p.1 ∣ 1 + p.2 * h₂ then (1 : ℝ) else 0 := by
          intro h₂ _
          have hcond : ∀ h₁ : ℕ, (scale * p.1 * h₁ = scale + scale * p.2 * h₂) ↔ (p.1 * h₁ = 1 + p.2 * h₂) := fun h₁ => by
            have h1 : scale * p.1 * h₁ = scale * (p.1 * h₁) := by ring
            have h2 : scale + scale * p.2 * h₂ = scale * (1 + p.2 * h₂) := by ring
            rw [h1, h2]
            exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hscale h, fun h => by rw [h]⟩
          by_cases hdvd : p.1 ∣ 1 + p.2 * h₂
          · rw [ite_eq_left hdvd]
            by_cases hex : ∃ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, p.1 * h₁ = 1 + p.2 * h₂
            · obtain ⟨h₀, hh₀, hEq⟩ := hex
              rw [Finset.sum_eq_single h₀]
              · rw [ite_eq_left ((hcond h₀).mpr hEq)]
              · intro h₁ _ hne; rw [ite_eq_right]
                intro hEq1; apply hne
                exact Nat.eq_of_mul_eq_mul_left hp1_pos (((hcond h₁).mp hEq1).trans hEq.symm)
              · intro hnot; exact absurd hh₀ hnot
            · push Not at hex
              rw [Finset.sum_eq_zero fun h₁ hh₁ => ite_eq_right (mt (hcond h₁).mp (hex h₁ hh₁))]
              norm_num
          · rw [ite_eq_right hdvd]
            rw [Finset.sum_eq_zero fun h₁ _ => ite_eq_right fun hEq => hdvd ⟨h₁, ((hcond h₁).mp hEq).symm⟩]
        refine (Finset.sum_le_sum hinner_h2).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcnt := card_coprime_linear_cong_le hp1_pos hpp.1 (M := ⌊2 * B⌋₊)
        have hdiv_le : ((⌊2 * B⌋₊ / p.1 : ℕ) : ℝ) ≤ 2 * K_B := by
          have h1 : (⌊2 * B⌋₊ / p.1 : ℕ) * p.1 ≤ ⌊2 * B⌋₊ := Nat.div_mul_le_self _ _
          have h2 : ((⌊2 * B⌋₊ / p.1 : ℕ) : ℝ) * (p.1 : ℝ) ≤ 2 * B :=
            (by exact_mod_cast h1 : ((⌊2 * B⌋₊ / p.1 : ℕ) : ℝ) * (p.1 : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))
          have hp1_posR : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp1_pos
          nlinarith [hB_p1]
        calc ((((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h₂ => p.1 ∣ 1 + p.2 * h₂)).card : ℕ) : ℝ)
            ≤ ((⌊2 * B⌋₊ / p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcnt
          _ = ((⌊2 * B⌋₊ / p.1 : ℕ) : ℝ) + 1 := by push_cast; ring
          _ ≤ 2 * K_B + 1 := by linarith
          _ ≤ 3 * K_B := by linarith
      have hper_m : ∀ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
          ‖∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
            (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
              crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
            bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
            geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤
          (3 * K_B) *
            (100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ * Real.sqrt (U_eff / S_ref)) := by
        intro m_L hm_L
        by_cases hm_lo : M_dy / 2 ≤ (m_L : ℝ)
        · have hmL_p : M_dy / 2 ≤ (m_L : ℝ) ∧ (m_L : ℝ) ≤ 2 * M_dy :=
            ⟨hm_lo, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm_L).2⟩
          by_cases hsc_in : scale ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊ ∧ N_dy / 2 ≤ (scale : ℝ)
          · have hsingle :
                (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                  (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                    crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
                  bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
                  geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                    (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) =
                (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                  crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
                bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 scale *
                geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                  (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L scale := by
              rw [Finset.sum_eq_single scale]
              · intro n hn hne
                have hndvd : ¬ scale ∣ n := by
                  rintro ⟨k, hk⟩
                  have hni := Finset.mem_Icc.mp hn
                  have hle : (n : ℝ) ≤ 2 * N_dy := (Nat.le_floor_iff (by positivity)).mp hni.2
                  have hlt2 : n < 2 * scale := by
                    have : (n : ℝ) < ((2 * scale : ℕ) : ℝ) := by push_cast; linarith
                    exact_mod_cast this
                  have hk1 : 1 ≤ k := by rcases k with _ | k' <;> [simp at hk; omega]; omega
                  have hk2 : k < 2 := by nlinarith
                  have : k = 1 := by omega
                  subst this; exact hne (by simpa using hk)
                rw [bilDiffCoeff_scale_eq_zero_of_not_dvd hndvd, mul_zero, zero_mul]
              · intro hnot; exact absurd hsc_in.1 hnot
            rw [hsingle, norm_mul, norm_mul]
            have hwtM : ‖stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))‖ ≤ 1 := by
              unfold stage2WeightB stage2WeightUnit
              rw [norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm, mul_one, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
              exact abs_dyadicBump_le_one _
            have hsc_band : N_dy / 2 ≤ (scale : ℝ) ∧ (scale : ℝ) ≤ 2 * N_dy :=
              ⟨hsc_in.2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hsc_in.1).2⟩
            have hgeom_weil :
                ‖geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                  (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L scale‖ ≤
                100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ *
                  Real.sqrt (U_eff / S_ref) := by
              rw [geom_kuzPhiLog_eq_finset_sum_gen hs_pos hU hSref_pos hM hN hs_bd hmL_p hsc_band]
              refine (norm_sum_le _ _).trans ?_
              set s : ℕ := g_k * g_kv * g_vv * p.1 * p.2
              have hterm_c : ∀ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
                  ‖kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (scale : ℝ)) /
                    ((s * c : ℕ) : ℝ)) / X_geom)) *
                    kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (scale : ℤ)) /
                    (((s * c : ℕ) : ℝ) : ℂ)‖ ≤
                  (Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ / Real.sqrt S_ref) *
                    (1 / Real.sqrt (c : ℝ)) := by
                intro c hc
                have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
                have hsc_pos1 : 1 ≤ s * c := Nat.mul_pos hs_pos hc1
                have hsc_posR' : (0 : ℝ) < ((s * c : ℕ) : ℝ) := Nat.cast_pos.mpr hsc_pos1
                have hc_le : (c : ℝ) ≤ 2001 * U_eff := by
                  have h1 : (c : ℝ) ≤ (⌈2000 * U_eff⌉₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).2
                  have h2 : (⌈2000 * U_eff⌉₊ : ℝ) < 2000 * U_eff + 1 := Nat.ceil_lt_add_one (by positivity)
                  linarith
                have hsc_le : ((s * c : ℕ) : ℝ) ≤ 12006 * (max 1 S_ref * U_eff) := by
                  rw [Nat.cast_mul]
                  calc (s : ℝ) * (c : ℝ) ≤ (6 * max 1 S_ref) * (2001 * U_eff) := by
                        exact mul_le_mul (hs_bd.2.trans (mul_le_mul_of_nonneg_left (le_max_right 1 S_ref) (by norm_num)))
                          hc_le (by positivity) (by positivity)
                    _ = 12006 * (max 1 S_ref * U_eff) := by ring
                rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_posR'.le]
                have hk1 : ‖kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (scale : ℝ)) /
                    ((s * c : ℕ) : ℝ)) / X_geom))‖ ≤ 1 := by
                  unfold kuzPhiLog kuzLogBox
                  rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real,
                    Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
                  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
                    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
                have hweil := norm_kloostermanSumSafe_le_weil (a := (m_L : ℤ)) hsc_pos1 hεsc_ne
                rw [hεsc_abs] at hweil
                have hdiv_sc : ((s * c).divisors.card : ℝ) ≤ Cτ * (12006 : ℝ) ^ δ * (max 1 S_ref * U_eff) ^ δ := by
                  refine (hτ (s * c) hsc_pos1).trans ?_
                  have hrp : ((s * c : ℕ) : ℝ) ^ δ ≤ (12006 : ℝ) ^ δ * (max 1 S_ref * U_eff) ^ δ := by
                    rw [← Real.mul_rpow (by norm_num) (by positivity)]
                    exact Real.rpow_le_rpow (by positivity) hsc_le hδ.le
                  exact (mul_le_mul_of_nonneg_left hrp hCτ.le).trans_eq (by ring)
                have hrt_sc : Real.sqrt (scale : ℝ) ≤ (scale : ℝ) := by
                  have h1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
                  have := Real.sqrt_le_sqrt (show (scale : ℝ) ≤ (scale : ℝ) ^ 2 by nlinarith)
                  rwa [Real.sqrt_sq hsc_posR.le] at this
                have hnum : ‖kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (scale : ℝ)) /
                    ((s * c : ℕ) : ℝ)) / X_geom))‖ *
                    ‖kloostermanSumSafe (s * c) (m_L : ℤ) (ε_kuz * (scale : ℤ))‖ ≤
                    (Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ) *
                    Real.sqrt ((s * c : ℕ) : ℝ) := by
                  refine (mul_le_mul hk1 hweil (norm_nonneg _) zero_le_one).trans ?_
                  rw [one_mul]
                  calc ((s * c).divisors.card : ℝ) * Real.sqrt (scale : ℝ) * Real.sqrt ((s * c : ℕ) : ℝ)
                      ≤ (Cτ * (12006 : ℝ) ^ δ * (max 1 S_ref * U_eff) ^ δ) * (scale : ℝ) *
                          Real.sqrt ((s * c : ℕ) : ℝ) := by gcongr
                    _ = _ := by ring
                have hdiv_rt : Real.sqrt ((s * c : ℕ) : ℝ) / ((s * c : ℕ) : ℝ) =
                    (1 / Real.sqrt (s : ℝ)) * (1 / Real.sqrt (c : ℝ)) := by
                  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg s)]
                  have hsrt : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs_pos)
                  have hcrt : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc1)
                  rw [div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) (by positivity)]
                  calc Real.sqrt (s : ℝ) * Real.sqrt (c : ℝ) * (Real.sqrt (s : ℝ) * Real.sqrt (c : ℝ))
                      = (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) * (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) := by ring
                    _ = 1 * ((s : ℝ) * (c : ℝ)) := by
                      rw [Real.mul_self_sqrt (Nat.cast_nonneg s), Real.mul_self_sqrt (Nat.cast_nonneg c), one_mul]
                calc _ ≤ (Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ) *
                        (Real.sqrt ((s * c : ℕ) : ℝ) / ((s * c : ℕ) : ℝ)) := by
                      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum hsc_posR'.le
                  _ = (Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ / Real.sqrt (s : ℝ)) *
                        (1 / Real.sqrt (c : ℝ)) := by rw [hdiv_rt]; ring
                  _ ≤ (Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ / Real.sqrt S_ref) *
                        (1 / Real.sqrt (c : ℝ)) := by
                      gcongr; exact hs_bd.1
              refine (Finset.sum_le_sum hterm_c).trans ?_
              rw [← Finset.mul_sum]
              have hsum_c : (∑ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊, (1 / Real.sqrt (c : ℝ))) ≤
                  100 * Real.sqrt U_eff := by
                refine (sum_inv_sqrt_Icc_le ⌈2000 * U_eff⌉₊).trans ?_
                have hceil : (⌈2000 * U_eff⌉₊ : ℝ) ≤ 2500 * U_eff := by
                  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2000 * U_eff by positivity); linarith
                calc 2 * Real.sqrt (⌈2000 * U_eff⌉₊ : ℝ) ≤ 2 * Real.sqrt (2500 * U_eff) := by gcongr
                  _ = 2 * (Real.sqrt 2500 * Real.sqrt U_eff) := by rw [Real.sqrt_mul (by norm_num)]
                  _ = 100 * Real.sqrt U_eff := by
                      have h50 : Real.sqrt 2500 = 50 := by
                        rw [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                      rw [h50]; ring
              calc _ ≤ (Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ / Real.sqrt S_ref) *
                      (100 * Real.sqrt U_eff) := mul_le_mul_of_nonneg_left hsum_c (by positivity)
                _ = 100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ *
                      (Real.sqrt U_eff / Real.sqrt S_ref) := by ring
                _ = 100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ *
                      Real.sqrt (U_eff / S_ref) := by rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ U_eff)]
            exact (mul_le_mul (mul_le_mul hwtM hbil_sc (norm_nonneg _) zero_le_one) hgeom_weil
              (norm_nonneg _) (by positivity)).trans_eq (by ring)
          · have hzero : (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                  crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
                bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
                geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                  (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) = 0 := by
              refine Finset.sum_eq_zero fun n hn => ?_
              by_cases hns : n = scale
              · rw [hns]
                have hn_lt : (scale : ℝ) < N_dy / 2 := by
                  by_contra hge; exact hsc_in ⟨hns ▸ hn, not_lt.mp hge⟩
                have h0 : dyadicBump ((scale : ℝ) / N_dy) = 0 :=
                  dyadicBump_eq_zero_of_not_mem fun hm =>
                    not_lt_of_ge ((le_div_iff₀ hNpos).mp hm.1) (by linarith)
                have hb0 : bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 scale = 0 := by
                  unfold bilDiffCoeff stage2WeightUnit; rw [h0, Complex.ofReal_zero]; ring
                rw [hb0, mul_zero, zero_mul]
              · have hndvd : ¬ scale ∣ n := by
                  rintro ⟨k, hk⟩
                  have hni := Finset.mem_Icc.mp hn
                  have hle : (n : ℝ) ≤ 2 * N_dy := (Nat.le_floor_iff (by positivity)).mp hni.2
                  have hlt2 : n < 2 * scale := by
                    have : (n : ℝ) < ((2 * scale : ℕ) : ℝ) := by push_cast; linarith
                    exact_mod_cast this
                  have hk1 : 1 ≤ k := by rcases k with _ | k' <;> [simp at hk; omega]; omega
                  have hk2 : k < 2 := by nlinarith
                  have : k = 1 := by omega
                  subst this; exact hns (by simpa using hk)
                rw [bilDiffCoeff_scale_eq_zero_of_not_dvd hndvd, mul_zero, zero_mul]
            rw [hzero, norm_zero]; positivity
        · have hm0 : dyadicBump ((m_L : ℝ) / M_dy) = 0 :=
            dyadicBump_eq_zero_of_not_mem fun hm =>
              hm_lo ((le_div_iff₀ hMpos).mp hm.1 |>.trans_eq' (by ring))
          have hzero : (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
              (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
              bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
              geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) = 0 :=
            Finset.sum_eq_zero fun _ _ => by
              unfold stage2WeightB stage2WeightUnit; rw [hm0, Complex.ofReal_zero]; ring
          rw [hzero, norm_zero]; positivity
      refine (Finset.sum_le_sum hper_m).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (show (0 : ℝ) ≤ 2 * M_dy by positivity))
        (show (0 : ℝ) ≤ (3 * K_B) *
          (100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ * Real.sqrt (U_eff / S_ref))
          by positivity)).trans_eq (by ring)
    have hPcard : ((PairsOf g_vv).card : ℝ) ≤ 9 * U_ref ^ 2 := by
      have hsub : PairsOf g_vv ⊆ (Finset.Icc 1 ⌊3 * U_ref⌋₊) ×ˢ (Finset.Icc 1 ⌊3 * U_ref⌋₊) := fun p hp => by
        have hpp := hP g_vv hg_vv p hp
        have h1 : (p.1 : ℝ) ≤ 3 * U_ref := by
          have ha : (g_vv : ℝ) * (p.1 : ℝ) ≤ 2 * V_eff := by exact_mod_cast hpp.2.2.1
          have hb : G_lo * (p.1 : ℝ) ≤ 2 * V_eff := (mul_le_mul_of_nonneg_right hgp.2.1 (Nat.cast_nonneg _)).trans ha
          have hc : (p.1 : ℝ) ≤ 2 * V_eff / G_lo := (le_div_iff₀ hGlo).mpr (by linarith)
          have hd : 2 * V_eff / G_lo ≤ 3 * (V_eff / G_hi) := by
            rw [show 3 * (V_eff / G_hi) = 3 * V_eff / G_hi by ring, div_le_div_iff₀ hGlo hGhi_pos]
            nlinarith
          exact hc.trans (hd.trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num)))
        have h2 : (p.2 : ℝ) ≤ 3 * U_ref := by
          have ha : (g_vv : ℝ) * (p.2 : ℝ) ≤ 2 * V_eff := by exact_mod_cast hpp.2.2.2.2
          have hb : G_lo * (p.2 : ℝ) ≤ 2 * V_eff := (mul_le_mul_of_nonneg_right hgp.2.1 (Nat.cast_nonneg _)).trans ha
          have hc : (p.2 : ℝ) ≤ 2 * V_eff / G_lo := (le_div_iff₀ hGlo).mpr (by linarith)
          have hd : 2 * V_eff / G_lo ≤ 3 * (V_eff / G_hi) := by
            rw [show 3 * (V_eff / G_hi) = 3 * V_eff / G_hi by ring, div_le_div_iff₀ hGlo hGhi_pos]
            nlinarith
          exact hc.trans (hd.trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num)))
        have hp1 : 1 ≤ p.1 := by
          have hmul : (g_vv : ℝ) * (p.1 : ℝ) = ((g_vv * p.1 : ℕ) : ℝ) := by push_cast; rfl
          exact_mod_cast (show (0 : ℝ) < (p.1 : ℝ) by nlinarith [hpp.2.1, hV1, hg_posR])
        have hp2 : 1 ≤ p.2 := by
          have hmul : (g_vv : ℝ) * (p.2 : ℝ) = ((g_vv * p.2 : ℕ) : ℝ) := by push_cast; rfl
          exact_mod_cast (show (0 : ℝ) < (p.2 : ℝ) by nlinarith [hpp.2.2.2.1, hV1, hg_posR])
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, Nat.le_floor h1⟩,
          Finset.mem_Icc.mpr ⟨hp2, Nat.le_floor h2⟩⟩
      calc ((PairsOf g_vv).card : ℝ) ≤ (((Finset.Icc 1 ⌊3 * U_ref⌋₊) ×ˢ (Finset.Icc 1 ⌊3 * U_ref⌋₊)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (⌊3 * U_ref⌋₊ : ℝ) * (⌊3 * U_ref⌋₊ : ℝ) := by
            rw [Finset.card_product, Nat.cast_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ (3 * U_ref) * (3 * U_ref) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
        _ = 9 * U_ref ^ 2 := by ring
    refine (Finset.sum_le_sum hper_p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((PairsOf g_vv).card : ℝ) * ((2 * M_dy) * (3 * K_B) *
            (100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ * Real.sqrt (U_eff / S_ref)))
        ≤ (9 * U_ref ^ 2) * ((2 * M_dy) * (3 * K_B) *
            (100 * Cτ * (12006 : ℝ) ^ δ * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ * Real.sqrt (U_eff / S_ref))) :=
          mul_le_mul_of_nonneg_right hPcard (by positivity)
      _ = C * (scale : ℝ) * (max 1 S_ref * U_eff) ^ δ * U_ref ^ 2 * M_dy * K_B * Real.sqrt (U_eff / S_ref) := by
          dsimp only [C]; ring
  refine (Finset.sum_le_sum hper_g).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl

end MaynardPascadi.Part2Kuznetsov
end
