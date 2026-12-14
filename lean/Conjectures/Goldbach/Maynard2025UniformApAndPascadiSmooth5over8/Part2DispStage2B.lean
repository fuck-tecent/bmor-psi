import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2B4

/-!
`Part2DispStage2B`: Master Stage-2B grouped reduction (`norm_stage2Off2Main_le_of_grouped_geom_bound`),
grouping `g_vv` into half-dyadic residue classes `stage2GSet r_eff V_eff j_G b_G g_0`.
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2B

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap Real
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open PascadiTwf.Bilinear
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2A

/-! ### Master Stage-2B grouped reduction: `stage2Off2Main` → `stage2GeomBlockGrouped` -/

set_option maxHeartbeats 1200000 in
theorem norm_stage2Off2Main_le_of_grouped_geom_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {J_M : ℕ} {s_r : ℤ} {r_eff g_k r' g_kv v_0 : ℕ}
        (hv0_cop : v_0.Coprime r_eff) (hr_eff : 1 ≤ r_eff)
        {a' s_h : ℤ} {B ξ U_eff V_eff K_j : ℝ}
        {V₁set : Finset ℕ} {c_V : ℕ → ℂ},
        s_r = 1 ∨ s_r = -1 → s_h = 1 ∨ s_h = -1 →
        1 ≤ g_k → 1 ≤ r' → 1 ≤ g_kv → a' ≠ 0 →
        1 ≤ U_eff → 1 ≤ V_eff → 1 ≤ B → 0 < K_j →
        (∀ v ∈ V₁set, V_eff ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V_eff) →
        (∀ v ∈ V₁set, ‖c_V v‖ ≤ 1) →
        ∀ (E_blk : ℕ → ℕ → ℕ → ℤ → ℕ → ℤ → ℕ → ℝ),
          (∀ j_G b_G g_0 s_m j_M s_n j_N, 0 ≤ E_blk j_G b_G g_0 s_m j_M s_n j_N) →
          (∀ j_G ∈ Finset.range (Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1),
           ∀ b_G ∈ ({(0 : ℕ), 1} : Finset ℕ),
           ∀ g_0 ∈ Finset.range r_eff,
            let Gset := stage2GSet r_eff V_eff j_G b_G g_0
            (Gset.filter fun g_vv => (stage2Pairs V₁set V_eff g_vv).Nonempty).Nonempty →
            let G_lo : ℝ := if b_G = 0 then (2 : ℝ) ^ j_G else (3 / 2 : ℝ) * (2 : ℝ) ^ j_G
            let G_hi : ℝ := if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G
            let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
            let U₀_hi : ℕ := max 1 ⌊2 * V_eff / G_lo⌋₊
            let J_N : ℕ := Nat.clog 2 (max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊)
            ∀ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ),
            ∀ j_M ∈ Finset.range (J_M + 1),
            ∀ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ),
            ∀ j_N ∈ Finset.range (J_N + 1),
            let M_dy : ℝ := (2 : ℝ) ^ j_M
            let N_dy : ℝ := (2 : ℝ) ^ j_N
            let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
            ∀ (b_eff ε_kuz : ℤ) (W₁ W₂ : ℝ → ℂ) (α_gp : ℕ → (ℕ × ℕ) → ℂ) (η ζ : ℝ),
              |ε_kuz| = 1 →
              ((W₁ = stage2WeightB B ξ ∧ W₂ = (fun x => starRingEnd ℂ (stage2WeightB B ξ x))) ∨
               (W₁ = (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) ∧ W₂ = stage2WeightB B ξ)) →
              (∀ g_vv ∈ Gset, ∀ p ∈ stage2Pairs V₁set V_eff g_vv, ‖α_gp g_vv p‖ ≤ 1) →
              ‖stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
                Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) α_gp‖ ≤
                (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * E_blk j_G b_G g_0 s_m j_M s_n j_N) →
          ‖stage2Off2Main J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff a' s_h B ξ U_eff K_j V₁set c_V‖ ≤
            C * (K_j / (r' : ℝ)) *
              ∑ j_G ∈ Finset.range (Nat.clog 2 (max 1 ⌊2 * V_eff⌋₊) + 1),
              ∑ b_G ∈ ({(0 : ℕ), 1} : Finset ℕ),
              ∑ g_0 ∈ Finset.range r_eff,
                let G_lo : ℝ := if b_G = 0 then (2 : ℝ) ^ j_G else (3 / 2 : ℝ) * (2 : ℝ) ^ j_G
                let G_hi : ℝ := if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G
                let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
                let U₀_hi : ℕ := max 1 ⌊2 * V_eff / G_lo⌋₊
                let J_N : ℕ := Nat.clog 2 (max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊)
                ∑ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ j_M ∈ Finset.range (J_M + 1),
                ∑ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ j_N ∈ Finset.range (J_N + 1),
                  (1 + 4 * ((2 : ℝ) ^ j_M) * (K_j / (r' : ℝ)) / (S_ref * U_eff))⁻¹ ^ 4 *
                  E_blk j_G b_G g_0 s_m j_M s_n j_N := by
  obtain ⟨C_sep, hCsep, h2d⟩ := exists_kuz_2d_kernel_L1_decay
  refine ⟨C_sep, hCsep, ?_⟩
  intro J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff a' s_h B ξ U_eff V_eff K_j V₁set c_V
    hs_r hs_h hg_k hr' hg_kv ha' hU1 hV1 hB1 hK hV₁ hcV E_blk hE_nn hE_bd
  let : NeZero r_eff := ⟨by omega⟩
  have ha'_pos : 1 ≤ a'.natAbs := Int.natAbs_pos.mpr ha'
  set s_a : ℤ := if 0 < a' then 1 else -1
  have hsa_pm : s_a = 1 ∨ s_a = -1 := by dsimp only [s_a]; split_ifs <;> simp
  have ha'_sign : a' = s_a * (a'.natAbs : ℤ) := by
    dsimp only [s_a]; split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h.le]
    · push Not at h
      have hneg : 0 ≤ -a' := by omega
      have := Int.natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at this; linarith
  -- Step 1: Reindex `(v₁, v₂) ∈ V₁set × V₁set` by `(g_vv, p)`!
  have hreidx_gvv :
      stage2Off2Main J_M s_r r_eff g_k r' g_kv v_0 hv0_cop hr_eff a' s_h B ξ U_eff K_j V₁set c_V =
      (((K_j / (r' : ℝ)) : ℝ) : ℂ) *
        ∑ g_vv ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊,
          let Pairs := stage2Pairs V₁set V_eff g_vv
          let g_tot := g_k * g_kv * g_vv
          let b_shift : ℤ :=
            -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
          ∑ p ∈ Pairs,
            (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if h₁ * p.2 ≠ h₂ * p.1 then
                (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                    (smoothFreqCut J_M m₀ : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
              else 0 := by
    unfold stage2Off2Main
    rw [← Finset.sum_product', Finset.mul_sum]
    have hsigma :
        (∑ g_vv ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊,
          ∑ p ∈ stage2Pairs V₁set V_eff g_vv,
            let g_tot := g_k * g_kv * g_vv
            let b_shift : ℤ :=
              -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
            (((K_j / (r' : ℝ)) : ℝ) : ℂ) *
              ((c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if h₁ * p.2 ≠ h₂ * p.1 then
                  (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                  ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                    let Q_mod := g_tot * p.1 * p.2 * u₁
                    (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                      (smoothFreqCut J_M m₀ : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                        crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                        kloostermanSumSafe Q_mod m₀
                          (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
                else 0)) =
        ∑ x ∈ (Finset.Icc 1 ⌊2 * V_eff⌋₊).sigma (fun g_vv => stage2Pairs V₁set V_eff g_vv),
          let g_vv := x.1; let p := x.2
          let g_tot := g_k * g_kv * g_vv
          let b_shift : ℤ :=
            -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
          (((K_j / (r' : ℝ)) : ℝ) : ℂ) *
            ((c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if h₁ * p.2 ≠ h₂ * p.1 then
                (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                    (smoothFreqCut J_M m₀ : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
              else 0) := by rw [Finset.sum_sigma]
    have hpull_r :
        (∑ g_vv ∈ Finset.Icc 1 ⌊2 * V_eff⌋₊,
          (((K_j / (r' : ℝ)) : ℝ) : ℂ) *
            ∑ p ∈ stage2Pairs V₁set V_eff g_vv,
              let g_tot := g_k * g_kv * g_vv
              let b_shift : ℤ :=
                -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
              (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if h₁ * p.2 ≠ h₂ * p.1 then
                  (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                  ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                    let Q_mod := g_tot * p.1 * p.2 * u₁
                    (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                    ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                      (smoothFreqCut J_M m₀ : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                        crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                        kloostermanSumSafe Q_mod m₀
                          (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
                else 0) =
        ∑ x ∈ (Finset.Icc 1 ⌊2 * V_eff⌋₊).sigma (fun g_vv => stage2Pairs V₁set V_eff g_vv),
          let g_vv := x.1; let p := x.2
          let g_tot := g_k * g_kv * g_vv
          let b_shift : ℤ :=
            -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
          (((K_j / (r' : ℝ)) : ℝ) : ℂ) *
            ((c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if h₁ * p.2 ≠ h₂ * p.1 then
                (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                    (smoothFreqCut J_M m₀ : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
              else 0) := by
      rw [← hsigma]; exact Finset.sum_congr rfl fun g_vv _ => Finset.mul_sum _ _ _
    rw [hpull_r]
    let fwd : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun v => ⟨v.1.gcd v.2, (v.1 / v.1.gcd v.2, v.2 / v.1.gcd v.2)⟩
    let bwd : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => (x.1 * x.2.1, x.1 * x.2.2)
    refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
      have h1_pos : 1 ≤ v.1 := by exact_mod_cast (show (0 : ℝ) < (v.1 : ℝ) by linarith [(hV₁ v.1 hv1).1])
      have h2_pos : 1 ≤ v.2 := by exact_mod_cast (show (0 : ℝ) < (v.2 : ℝ) by linarith [(hV₁ v.2 hv2).1])
      have h1_le : v.1 ≤ ⌊2 * V_eff⌋₊ := Nat.le_floor (hV₁ v.1 hv1).2
      have h2_le : v.2 ≤ ⌊2 * V_eff⌋₊ := Nat.le_floor (hV₁ v.2 hv2).2
      have hg_pos : 1 ≤ v.1.gcd v.2 := Nat.gcd_pos_of_pos_left v.2 h1_pos
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, (Nat.le_of_dvd h1_pos (Nat.gcd_dvd_left _ _)).trans h1_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1_pos (Nat.gcd_dvd_left _ _)) hg_pos, (Nat.div_le_self _ _).trans h1_le⟩,
           Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2_pos (Nat.gcd_dvd_right _ _)) hg_pos, (Nat.div_le_self _ _).trans h2_le⟩⟩,
          Nat.coprime_div_gcd_div_gcd hg_pos,
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left v.1 v.2)).symm ▸ hv1,
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right v.1 v.2)).symm ▸ hv2⟩⟩
    · intro x hx
      obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hx
      have hf := (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr ⟨hf.2.1, hf.2.2⟩
    · intro v _
      exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left v.1 v.2))
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right v.1 v.2))
    · intro x hx
      obtain ⟨hg_m, hp⟩ := Finset.mem_sigma.mp hx
      have hg_pos : 1 ≤ x.1 := (Finset.mem_Icc.mp hg_m).1
      have hcop : x.2.1.Coprime x.2.2 := (Finset.mem_filter.mp hp).2.1
      have hgcd : (x.1 * x.2.1).gcd (x.1 * x.2.2) = x.1 := by
        rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      rcases x with ⟨g, ⟨a, b⟩⟩
      dsimp only [fwd, bwd] at hgcd ⊢
      simp only [hgcd, Nat.mul_div_cancel_left _ hg_pos]
    · intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
      have h1_pos : 1 ≤ v.1 := by exact_mod_cast (show (0 : ℝ) < (v.1 : ℝ) by linarith [(hV₁ v.1 hv1).1])
      have hg_pos : 1 ≤ v.1.gcd v.2 := Nat.gcd_pos_of_pos_left v.2 h1_pos
      have hv1_eq : v.1.gcd v.2 * (v.1 / v.1.gcd v.2) = v.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hv2_eq : v.1.gcd v.2 * (v.2 / v.1.gcd v.2) = v.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      dsimp only [fwd]
      rw [hv1_eq, hv2_eq]
      conv_rhs => rw [← mul_assoc, mul_comm ((((K_j / (r' : ℝ)) : ℝ) : ℂ)) _, mul_assoc, Finset.mul_sum]
      refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun h₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      have hne_iff : (h₁ * v.2 ≠ h₂ * v.1) ↔ (h₁ * (v.2 / v.1.gcd v.2) ≠ h₂ * (v.1 / v.1.gcd v.2)) := by
        have h1 : h₁ * v.2 = v.1.gcd v.2 * (h₁ * (v.2 / v.1.gcd v.2)) := by
          conv_lhs => rw [← hv2_eq]
          ring
        have h2 : h₂ * v.1 = v.1.gcd v.2 * (h₂ * (v.1 / v.1.gcd v.2)) := by
          conv_lhs => rw [← hv1_eq]
          ring
        rw [h1, h2]; exact not_congr ⟨fun h => Nat.eq_of_mul_eq_mul_left hg_pos h, fun h => by rw [h]⟩
      by_cases hne : h₁ * (v.2 / v.1.gcd v.2) ≠ h₂ * (v.1 / v.1.gcd v.2)
      · rw [ite_eq_left (hne_iff.mpr hne), ite_eq_left hne]
        conv_rhs => rw [← mul_assoc, mul_comm ((((K_j / (r' : ℝ)) : ℝ) : ℂ)) _, mul_assoc, Finset.mul_sum]
        refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u₁ _ => ?_)
        have hfrac : ((((K_j / ((r' * (g_k * g_kv * v.1.gcd v.2 * (v.1 / v.1.gcd v.2) * (v.2 / v.1.gcd v.2) * u₁) : ℕ) : ℝ)) : ℝ) : ℂ)) =
            (((K_j / (r' : ℝ)) : ℝ) : ℂ) * (((g_k * g_kv * v.1.gcd v.2 * (v.1 / v.1.gcd v.2) * (v.2 / v.1.gcd v.2) * u₁ : ℕ) : ℝ) : ℂ)⁻¹ := by
          rw [Nat.cast_mul, ← div_div, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
        rw [hfrac]; ring
      · rw [ite_eq_right (mt hne_iff.mp hne), ite_eq_right hne, mul_zero]
  -- Step 2: Partition `g_vv` by `(j_G, b_G, g_0)`, apply `stage2Off2Main_gvv_eq_integral_gen`, pull `∑ g_vv ∈ Gset` inside `∫ η, ∫ ζ`!
  rw [hreidx_gvv, stage2GSet_partition hr_eff hV1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_comm C_sep (K_j / (r' : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j_G hj_G => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b_G hb_G => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g_0 hg_0 => ?_)
  have hb_pm : b_G = 0 ∨ b_G = 1 := by simpa using hb_G
  set Gset := stage2GSet r_eff V_eff j_G b_G g_0
  set G_lo : ℝ := if b_G = 0 then (2 : ℝ) ^ j_G else (3 / 2 : ℝ) * (2 : ℝ) ^ j_G
  set G_hi : ℝ := if b_G = 0 then (3 / 2 : ℝ) * (2 : ℝ) ^ j_G else 2 * (2 : ℝ) ^ j_G
  set S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
  set U₀_hi : ℕ := max 1 ⌊2 * V_eff / G_lo⌋₊
  set J_N : ℕ := Nat.clog 2 (max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊)
  have hGlo_pos : 0 < G_lo := by rcases hb_pm with rfl | rfl <;> (dsimp only [G_lo]; positivity)
  have hGhi_pos : 0 < G_hi := by rcases hb_pm with rfl | rfl <;> (dsimp only [G_hi]; positivity)
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  by_cases hGne : (Gset.filter fun g_vv => (stage2Pairs V₁set V_eff g_vv).Nonempty).Nonempty
  · set b_0 : ℤ :=
      -s_r * (g_0 : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
    -- Apply `stage2Off2Main_gvv_eq_integral_gen` to each `g_vv ∈ Gset`!
    have hper_gvv : ∀ g_vv ∈ Gset,
        let Pairs := stage2Pairs V₁set V_eff g_vv
        let g_tot := g_k * g_kv * g_vv
        let b_shift : ℤ :=
          -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
        (∑ p ∈ Pairs,
          (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if h₁ * p.2 ≠ h₂ * p.1 then
              (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
              ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                let Q_mod := g_tot * p.1 * p.2 * u₁
                (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                  (smoothFreqCut J_M m₀ : ℂ) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                    crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                    kloostermanSumSafe Q_mod m₀
                      (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
            else 0) =
        (∑ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ),
         ∑ j_M ∈ Finset.range (J_M + 1),
         ∑ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ),
         ∑ j_N ∈ Finset.range (J_N + 1),
           let M_dy : ℝ := (2 : ℝ) ^ j_M
           let N_dy : ℝ := (2 : ℝ) ^ j_N
           let W₁ : ℝ → ℂ := if s_n = 1 then stage2WeightB B ξ else fun x => starRingEnd ℂ (stage2WeightB B ξ x)
           let W₂ : ℝ → ℂ := if s_n = 1 then (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) else stage2WeightB B ξ
           let ε_kuz : ℤ := -s_m * s_h * s_a * s_n
           let y₀ : ℝ := 4 * ((-s_r * s_m : ℤ) : ℝ) * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff)
           let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
           ∫ η : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
             ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
               stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
                 (fun p =>
                   (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
                    else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
                   crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) ∧
        (∀ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ j_M ∈ Finset.range (J_M + 1),
         ∀ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ), ∀ j_N ∈ Finset.range (J_N + 1),
           let M_dy : ℝ := (2 : ℝ) ^ j_M
           let N_dy : ℝ := (2 : ℝ) ^ j_N
           let W₁ : ℝ → ℂ := if s_n = 1 then stage2WeightB B ξ else fun x => starRingEnd ℂ (stage2WeightB B ξ x)
           let W₂ : ℝ → ℂ := if s_n = 1 then (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) else stage2WeightB B ξ
           let ε_kuz : ℤ := -s_m * s_h * s_a * s_n
           let y₀ : ℝ := 4 * ((-s_r * s_m : ℤ) : ℝ) * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff)
           let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
           Integrable (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
             ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
               stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
                 (fun p =>
                   (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
                    else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
                   crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))) ∧
           (∀ η : ℝ, Integrable (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
             stage2GeomBlock g_tot r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂ Pairs
               (fun p =>
                 (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
                  else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
                 crossCuspExp ((η - ζ) * Real.log (((g_tot * p.1 * p.2 : ℕ) : ℝ) / S_ref)))))) := by
      intro g_vv hg_vv
      have hgp := stage2GSet_props hb_pm hg_vv
      refine stage2Off2Main_gvv_eq_integral_gen hv0_cop hr_eff hs_r hs_h hsa_pm ha'_sign ha'_pos
        hg_k hr' hg_kv hgp.1 hgp.2.2.2.2.2 hU1 hV1 hB1 hK hSref_pos hV₁ ?_ ?_
      · intro p hp
        have hf := (Finset.mem_filter.mp hp).2
        have hv1 := hV₁ _ hf.2.1
        have hv2 := hV₁ _ hf.2.2
        have hgpos : (0 : ℝ) < (g_vv : ℝ) := Nat.cast_pos.mpr hgp.1
        have hrew : ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) =
            ((g_k * g_kv : ℕ) : ℝ) * (((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ)) / (g_vv : ℝ) := by
          push_cast; field_simp [hgpos.ne']
        rw [hrew]
        constructor
        · dsimp only [S_ref]
          have hnum : V_eff ^ 2 ≤ ((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ) := by
            rw [sq]; exact mul_le_mul hv1.1 hv2.1 (by positivity) (by positivity)
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) hgpos hgp.2.2.2.1
        · dsimp only [S_ref]
          have hnum : ((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ) ≤ 4 * V_eff ^ 2 := by
            have := mul_le_mul hv1.2 hv2.2 (by positivity) (by positivity); linarith
          have h1 : ((g_k * g_kv : ℕ) : ℝ) * (((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ)) / (g_vv : ℝ) ≤
              ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) / G_lo :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) hGlo_pos hgp.2.2.1
          refine h1.trans ?_
          rw [show 6 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) =
              ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * (3 / 2) / G_hi by ring]
          rw [div_le_div_iff₀ hGlo_pos hGhi_pos]
          have hnonneg : (0 : ℝ) ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) := by positivity
          calc ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * G_hi
              ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * ((3 / 2 : ℝ) * G_lo) :=
                mul_le_mul_of_nonneg_left hgp.2.2.2.2.1 hnonneg
            _ = ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * (3 / 2) * G_lo := by ring
      · intro p hp
        have hf := (Finset.mem_filter.mp hp).2
        have hv1 := hV₁ _ hf.2.1
        have hv2 := hV₁ _ hf.2.2
        have hgpos : (0 : ℝ) < (g_vv : ℝ) := Nat.cast_pos.mpr hgp.1
        have hp1_le : (p.1 : ℝ) ≤ (U₀_hi : ℝ) := by
          have h1 : (p.1 : ℝ) ≤ 2 * V_eff / (g_vv : ℝ) := (le_div_iff₀ hgpos).mpr (by
            have : (g_vv : ℝ) * (p.1 : ℝ) = ((g_vv * p.1 : ℕ) : ℝ) := by push_cast; rfl
            linarith [hv1.2])
          have h2 : 2 * V_eff / (g_vv : ℝ) ≤ 2 * V_eff / G_lo :=
            div_le_div_of_nonneg_left (by positivity) hGlo_pos hgp.2.2.1
          have hnat : p.1 ≤ ⌊2 * V_eff / G_lo⌋₊ := Nat.le_floor (h1.trans h2)
          exact_mod_cast hnat.trans (le_max_right 1 _)
        have hp2_le : (p.2 : ℝ) ≤ (U₀_hi : ℝ) := by
          have h1 : (p.2 : ℝ) ≤ 2 * V_eff / (g_vv : ℝ) := (le_div_iff₀ hgpos).mpr (by
            have : (g_vv : ℝ) * (p.2 : ℝ) = ((g_vv * p.2 : ℕ) : ℝ) := by push_cast; rfl
            linarith [hv2.2])
          have h2 : 2 * V_eff / (g_vv : ℝ) ≤ 2 * V_eff / G_lo :=
            div_le_div_of_nonneg_left (by positivity) hGlo_pos hgp.2.2.1
          have hnat : p.2 ≤ ⌊2 * V_eff / G_lo⌋₊ := Nat.le_floor (h1.trans h2)
          exact_mod_cast hnat.trans (le_max_right 1 _)
        have hpow_ge : 4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ) - 1 ≤ (2 : ℝ) ^ J_N := by
          have hcl_nat : max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ ≤ 2 ^ J_N :=
            Nat.le_pow_clog (by norm_num : 1 < 2) _
          have hcl : ((max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ J_N := by
            exact_mod_cast hcl_nat
          have hfl : 4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ) - 1 < (⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ : ℝ) := by
            have := Nat.lt_floor_add_one (4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)); linarith
          have hmax : (⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ : ℝ) ≤ ((max 1 ⌊4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ)⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast le_max_right 1 _
          linarith
        have hUhi1 : (1 : ℝ) ≤ (U₀_hi : ℝ) := by exact_mod_cast le_max_left 1 _
        have h2le : (a'.natAbs : ℝ) * (2 * B) * (U₀_hi : ℝ) ≤ 4 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ) - 1 := by
          have ha1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) := by exact_mod_cast ha'_pos
          have : (2 : ℝ) ≤ 2 * (a'.natAbs : ℝ) * B * (U₀_hi : ℝ) := by
            have h1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) * B := one_le_mul_of_one_le_of_one_le ha1 hB1
            have h2 : (1 : ℝ) ≤ (a'.natAbs : ℝ) * B * (U₀_hi : ℝ) := one_le_mul_of_one_le_of_one_le h1 hUhi1
            linarith
          linarith
        constructor
        · calc (a'.natAbs : ℝ) * (2 * B) * (p.1 : ℝ) ≤ (a'.natAbs : ℝ) * (2 * B) * (U₀_hi : ℝ) := by gcongr
            _ ≤ (2 : ℝ) ^ J_N := h2le.trans hpow_ge
        · calc (a'.natAbs : ℝ) * (2 * B) * (p.2 : ℝ) ≤ (a'.natAbs : ℝ) * (2 * B) * (U₀_hi : ℝ) := by gcongr
            _ ≤ (2 : ℝ) ^ J_N := h2le.trans hpow_ge
    -- Combine `∑ g_vv ∈ Gset` inside `(s_m, j_M, s_n, j_N)` and inside `∫ η, ∫ ζ`!
    rw [Finset.sum_congr rfl fun g_vv hg_vv => (hper_gvv g_vv hg_vv).1]
    have hswap4 : ∀ (F : ℕ → ℤ → ℕ → ℤ → ℕ → ℂ),
        (∑ g_vv ∈ Gset, ∑ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_M ∈ Finset.range (J_M + 1),
          ∑ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_N ∈ Finset.range (J_N + 1), F g_vv s_m j_M s_n j_N) =
        ∑ s_m ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_M ∈ Finset.range (J_M + 1),
          ∑ s_n ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_N ∈ Finset.range (J_N + 1),
            ∑ g_vv ∈ Gset, F g_vv s_m j_M s_n j_N := fun F => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j_M _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_n _ => Finset.sum_comm
    rw [hswap4]
    simp_rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s_m hs_m =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j_M hj_M =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s_n hs_n =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j_N hj_N => ?_))))
    set M_dy : ℝ := (2 : ℝ) ^ j_M
    set N_dy : ℝ := (2 : ℝ) ^ j_N
    set W₁ : ℝ → ℂ := if s_n = 1 then stage2WeightB B ξ else fun x => starRingEnd ℂ (stage2WeightB B ξ x)
    set W₂ : ℝ → ℂ := if s_n = 1 then (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) else stage2WeightB B ξ
    set ε_kuz : ℤ := -s_m * s_h * s_a * s_n
    set y₀ : ℝ := 4 * ((-s_r * s_m : ℤ) : ℝ) * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff)
    set X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
    have hsm_pm : s_m = 1 ∨ s_m = -1 := by simpa using hs_m
    have hsn_pm : s_n = 1 ∨ s_n = -1 := by simpa using hs_n
    have hε_abs : |ε_kuz| = 1 := by
      dsimp only [ε_kuz]
      rcases hsm_pm with h1 | h1 <;> rcases hs_h with h2 | h2 <;>
        rcases hsa_pm with h3 | h3 <;> rcases hsn_pm with h4 | h4 <;>
        rw [h1, h2, h3, h4] <;> decide
    have hW_cases : (W₁ = stage2WeightB B ξ ∧ W₂ = fun x => starRingEnd ℂ (stage2WeightB B ξ x)) ∨
        (W₁ = (fun x => starRingEnd ℂ (stage2WeightB B ξ x)) ∧ W₂ = stage2WeightB B ξ) := by
      dsimp only [W₁, W₂]
      rcases hsn_pm with rfl | rfl
      · left; simp
      · right; simp
    let α_gp (η ζ : ℝ) (g_vv : ℕ) (p : ℕ × ℕ) : ℂ :=
      (if s_n = 1 then c_V (g_vv * p.2) * starRingEnd ℂ (c_V (g_vv * p.1))
       else c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
      crossCuspExp ((η - ζ) * Real.log (((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) / S_ref))
    have hα_bd : ∀ η ζ : ℝ, ∀ g_vv ∈ Gset, ∀ p ∈ stage2Pairs V₁set V_eff g_vv, ‖α_gp η ζ g_vv p‖ ≤ 1 := by
      intro η ζ g_vv _ p hp
      have hf := (Finset.mem_filter.mp hp).2
      dsimp only [α_gp]
      rw [norm_mul, crossCuspExp_norm, mul_one]
      split_ifs
      · rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_mul (hcV _ hf.2.2) (hcV _ hf.2.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_mul (hcV _ hf.2.1) (hcV _ hf.2.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    -- Pull `∑ g_vv ∈ Gset` inside `∫ η` and `∫ ζ` to form `stage2GeomBlockGrouped`!
    have hgrp_eq : ∀ η ζ : ℝ,
        stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
          Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ) =
        ∑ g_vv ∈ Gset,
          stage2GeomBlock (g_k * g_kv * g_vv) r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
            (stage2Pairs V₁set V_eff g_vv) (α_gp η ζ g_vv) := fun η ζ => by
      unfold stage2GeomBlockGrouped stage2GeomBlock
      rw [Finset.mul_sum]
    have hpull_ζ : ∀ η : ℝ,
        (∑ g_vv ∈ Gset,
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            stage2GeomBlock (g_k * g_kv * g_vv) r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
              (stage2Pairs V₁set V_eff g_vv) (α_gp η ζ g_vv)) =
        ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
            Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ) := fun η => by
      rw [← MeasureTheory.integral_finsetSum Gset fun g_vv hg_vv =>
        (hper_gvv g_vv hg_vv).2 s_m hs_m j_M hj_M s_n hs_n j_N hj_N |>.2 η]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      dsimp only
      rw [hgrp_eq η ζ, Finset.mul_sum]
    have hpull_int :
        (∑ g_vv ∈ Gset,
          ∫ η : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
            ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
              stage2GeomBlock (g_k * g_kv * g_vv) r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
                (stage2Pairs V₁set V_eff g_vv) (α_gp η ζ g_vv)) =
        ∫ η : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
              Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ) := by
      rw [← MeasureTheory.integral_finsetSum Gset fun g_vv hg_vv =>
        (hper_gvv g_vv hg_vv).2 s_m hs_m j_M hj_M s_n hs_n j_N hj_N |>.1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only
      rw [← Finset.mul_sum, hpull_ζ η]
    have hint_η_grp : Integrable (fun η : ℝ =>
        𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
              Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ)) := by
      have heq : (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
              Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ)) =
          fun η : ℝ => ∑ g_vv ∈ Gset,
            𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
              ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
                stage2GeomBlock (g_k * g_kv * g_vv) r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
                  (stage2Pairs V₁set V_eff g_vv) (α_gp η ζ g_vv) :=
        funext fun η => by rw [← hpull_ζ η, Finset.mul_sum]
      rw [heq]
      exact integrable_finsetSum_complex' Gset _ fun g_vv hg_vv =>
        (hper_gvv g_vv hg_vv).2 s_m hs_m j_M hj_M s_n hs_n j_N hj_N |>.1
    have hint_ζ_grp : ∀ η : ℝ, Integrable (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
        stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
          Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ)) := fun η => by
      have heq : (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
          stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
            Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ)) =
          fun ζ : ℝ => ∑ g_vv ∈ Gset, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            stage2GeomBlock (g_k * g_kv * g_vv) r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
              (stage2Pairs V₁set V_eff g_vv) (α_gp η ζ g_vv) :=
        funext fun ζ => by rw [hgrp_eq η ζ, Finset.mul_sum]
      rw [heq]
      exact integrable_finsetSum_complex' Gset _ fun g_vv hg_vv =>
        (hper_gvv g_vv hg_vv).2 s_m hs_m j_M hj_M s_n hs_n j_N hj_N |>.2 η
    rw [hpull_int]
    have hL1 := h2d y₀
    have hE0 : 0 ≤ E_blk j_G b_G g_0 s_m j_M s_n j_N := hE_nn j_G b_G g_0 s_m j_M s_n j_N
    have hpt_η : ∀ η : ℝ,
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * crossCuspExp (η * Real.log 4) *
          ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ *
            stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
              Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ)‖ ≤
        E_blk j_G b_G g_0 s_m j_M s_n j_N *
          ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
            ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ := by
      intro η
      rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one]
      refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono ((hint_ζ_grp η).norm.const_mul _) ((hL1.2.1 η).const_mul _) fun ζ => ?_
      have hblk := hE_bd j_G hj_G b_G hb_G g_0 hg_0 hGne s_m hs_m j_M hj_M s_n hs_n j_N hj_N
        (s_m * b_0) ε_kuz W₁ W₂ (α_gp η ζ) η ζ hε_abs hW_cases (hα_bd η ζ)
      rw [norm_mul, norm_mul]
      calc ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η‖ * (‖𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ *
            ‖stage2GeomBlockGrouped g_k g_kv r_eff a'.natAbs (s_m * b_0) ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
              Gset (fun g_vv => stage2Pairs V₁set V_eff g_vv) (α_gp η ζ)‖)
          ≤ ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η‖ * (‖𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ *
              ((1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * E_blk j_G b_G g_0 s_m j_M s_n j_N)) := by gcongr
        _ = E_blk j_G b_G g_0 s_m j_M s_n j_N *
              ((1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
                (‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η‖ * ‖𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖)) := by ring
    calc ‖∫ η : ℝ, _‖
        ≤ ∫ η : ℝ, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η : ℝ, E_blk j_G b_G g_0 s_m j_M s_n j_N *
            ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
              ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ :=
          integral_mono hint_η_grp.norm (hL1.1.const_mul _) hpt_η
      _ = E_blk j_G b_G g_0 s_m j_M s_n j_N *
            ∫ η : ℝ, ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
              ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ := integral_const_mul _ _
      _ ≤ E_blk j_G b_G g_0 s_m j_M s_n j_N * (C_sep * (1 + |y₀|)⁻¹ ^ 4) := mul_le_mul_of_nonneg_left hL1.2.2 hE0
      _ = C_sep * ((1 + 4 * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff))⁻¹ ^ 4 *
            E_blk j_G b_G g_0 s_m j_M s_n j_N) := by
          have hy0_abs : |y₀| = 4 * M_dy * (K_j / (r' : ℝ)) / (S_ref * U_eff) := by
            have hsm_abs : |((-s_r * s_m : ℤ) : ℝ)| = 1 := by
              rcases hs_r with rfl | rfl <;> rcases hsm_pm with rfl | rfl <;> norm_num
            dsimp only [y₀]
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              hsm_abs, mul_one, abs_of_pos (by positivity : (0 : ℝ) < M_dy),
              abs_of_pos (by positivity : (0 : ℝ) < K_j / (r' : ℝ)),
              abs_of_pos (by positivity : (0 : ℝ) < S_ref * U_eff)]
          rw [hy0_abs]; ring
  · -- Empty nonempty-pairs filter: every `g_vv ∈ Gset` has `stage2Pairs = ∅`, so LHS = 0!
    have hzero : ∀ g_vv ∈ Gset, stage2Pairs V₁set V_eff g_vv = ∅ := by
      intro g_vv hg_vv
      by_contra hne
      exact hGne ⟨g_vv, Finset.mem_filter.mpr ⟨hg_vv, Finset.nonempty_iff_ne_empty.mpr hne⟩⟩
    have hsum0 :
        (∑ g_vv ∈ Gset,
          let Pairs := stage2Pairs V₁set V_eff g_vv
          let g_tot := g_k * g_kv * g_vv
          let b_shift : ℤ :=
            -s_r * (g_vv : ℤ) * ((((↑(ZMod.unitOfCoprime v_0 hv0_cop)⁻¹ : ZMod r_eff)).val : ℕ) : ℤ)
          ∑ p ∈ Pairs,
            (c_V (g_vv * p.1) * starRingEnd ℂ (c_V (g_vv * p.2))) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if h₁ * p.2 ≠ h₂ * p.1 then
                (stage2WeightB B ξ (h₁ : ℝ) * starRingEnd ℂ (stage2WeightB B ξ (h₂ : ℝ))) *
                ∑ u₁ ∈ Finset.Icc 1 ⌊3 * U_eff⌋₊,
                  let Q_mod := g_tot * p.1 * p.2 * u₁
                  (dispPhi ((u₁ : ℝ) / U_eff) : ℂ) * (((Q_mod : ℝ) : ℂ)⁻¹) *
                  ∑ m₀ ∈ (Finset.Icc (-(2 ^ (J_M + 1) : ℤ)) (2 ^ (J_M + 1) : ℤ)).filter (fun m₀ => m₀ ≠ 0),
                    (smoothFreqCut J_M m₀ : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((-s_r * m₀ : ℤ) : ℝ) * (K_j / (r' : ℝ)) / (Q_mod : ℝ)) *
                      crossCuspExp (((m₀ * b_shift : ℤ) : ℝ) / (r_eff : ℝ)) *
                      kloostermanSumSafe Q_mod m₀
                        (-s_h * a' * ((h₁ : ℤ) * (p.2 : ℤ) - (h₂ : ℤ) * (p.1 : ℤ)))
              else 0) = 0 :=
      Finset.sum_eq_zero fun g_vv hg_vv => by dsimp only; rw [hzero g_vv hg_vv, Finset.sum_empty]
    rw [hsum0, norm_zero]
    exact mul_nonneg hCsep.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (hE_nn _ _ _ _ _ _ _))

end MaynardPascadi.Part2DispStage2B
end