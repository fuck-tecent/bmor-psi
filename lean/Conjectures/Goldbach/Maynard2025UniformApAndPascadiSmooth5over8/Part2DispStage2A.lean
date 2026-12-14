import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2A2

/-!
`Part2DispStage2A`: Master Stage-2A reindexing and Cauchy–Schwarz reduction
(`stage1S1OffSmoothRecip_le_of_squared_bound`).
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2A

open Finset Filter MeasureTheory Set ArithmeticFunction
open scoped BigOperators FourierTransform SchwartzMap Real Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth

private theorem stage2A_sum_h_split (J_H : ℕ) (M : ℝ) (a : ℤ) (q u v d_a : ℕ) :
    (∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
      (smoothFreqCut J_H h : ℂ) *
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
        invPhase (u * v) (q / d_a) (-(a / (d_a : ℤ)) * h)) =
    ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
        (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
          invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ)) := by
  set H₁ : ℕ := 2 ^ (J_H + 1)
  have hpair : ({(1 : ℤ), -1} : Finset ℤ) = insert (1 : ℤ) {(-1 : ℤ)} := rfl
  have h1ne : (1 : ℤ) ∉ ({(-1 : ℤ)} : Finset ℤ) := by decide
  have hdisj : Disjoint ((Finset.Icc 1 H₁).image (fun h : ℕ => (h : ℤ)))
      ((Finset.Icc 1 H₁).image (fun h : ℕ => -(h : ℤ))) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨a2, ha2, hEq⟩ := Finset.mem_image.mp hz2
    have := (Finset.mem_Icc.mp ha1).1; have := (Finset.mem_Icc.mp ha2).1; omega
  have hunion : (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0) =
      ((Finset.Icc 1 H₁).image (fun h : ℕ => (h : ℤ))) ∪
      ((Finset.Icc 1 H₁).image (fun h : ℕ => -(h : ℤ))) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    have hH1Z : (H₁ : ℤ) = (2 : ℤ) ^ (J_H + 1) := by unfold H₁; push_cast; rfl
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hne⟩
      by_cases hp : 0 < z
      · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg hp.le⟩
      · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by
          have := Int.toNat_of_nonneg (show 0 ≤ -z by omega); omega⟩
    · rintro (⟨h, ⟨h1, h2⟩, rfl⟩ | ⟨h, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hsplit_sign :
      (∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
        (smoothFreqCut J_H h : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          invPhase (u * v) (q / d_a) (-(a / (d_a : ℤ)) * h)) =
      ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ h₁ ∈ Finset.Icc 1 H₁,
        (smoothFreqCut J_H (h₁ : ℤ) : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
          invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ)) := by
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (g := fun h : ℕ => (h : ℤ)) (fun _ _ _ _ h => Int.ofNat_injective h),
      Finset.sum_image (g := fun h : ℕ => -(h : ℤ)) (fun _ _ _ _ h => Int.ofNat_injective (neg_inj.mp h)),
      hpair, Finset.sum_insert h1ne, Finset.sum_singleton]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun h₁ _ => ?_
      have h1 : (((1 : ℤ) * (h₁ : ℤ) : ℤ) : ℝ) = ((h₁ : ℤ) : ℝ) := by push_cast; ring
      have h2 : -(1 : ℤ) * (a / (d_a : ℤ)) * (h₁ : ℤ) = -(a / (d_a : ℤ)) * (h₁ : ℤ) := by ring
      rw [h1, h2]
    · refine Finset.sum_congr rfl fun h₁ _ => ?_
      have hcut_neg : smoothFreqCut J_H (-(h₁ : ℤ)) = smoothFreqCut J_H (h₁ : ℤ) := by
        unfold smoothFreqCut; simp only [Int.natAbs_neg]
      have h1 : ((-(h₁ : ℤ) : ℤ) : ℝ) = ((((-1 : ℤ) * (h₁ : ℤ) : ℤ) : ℝ)) := by push_cast; ring
      have h2 : -(a / (d_a : ℤ)) * -(h₁ : ℤ) = -(-1 : ℤ) * (a / (d_a : ℤ)) * (h₁ : ℤ) := by ring
      rw [hcut_neg, h1, h2]
  rw [hsplit_sign]
  refine Finset.sum_congr rfl fun s_h _ => ?_
  have hexp : ∀ h₁ : ℕ,
      (smoothFreqCut J_H (h₁ : ℤ) : ℂ) *
        𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
        invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ)) =
      ∑ j_B ∈ Finset.range (J_H + 1),
        (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
          invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ)) := fun h₁ => by
    unfold smoothFreqCut
    rw [Int.natAbs_natCast, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun h₁ _ => hexp h₁), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j_B hj_B => ?_
  have hj_le : j_B ≤ J_H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_B)
  have hsub : Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊ ⊆ Finset.Icc 1 H₁ := by
    intro h₁ hh₁
    have h1 := Finset.mem_Icc.mp hh₁
    have hfl : (⌊2 * (2 : ℝ) ^ j_B⌋₊ : ℕ) ≤ H₁ := by
      have hR : (⌊2 * (2 : ℝ) ^ j_B⌋₊ : ℝ) ≤ (H₁ : ℝ) := by
        refine (Nat.floor_le (by positivity)).trans ?_
        unfold H₁; push_cast
        calc 2 * (2 : ℝ) ^ j_B = (2 : ℝ) ^ (j_B + 1) := by rw [pow_succ']
          _ ≤ (2 : ℝ) ^ (J_H + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast hR
    exact Finset.mem_Icc.mpr ⟨h1.1, h1.2.trans hfl⟩
  symm
  refine Finset.sum_subset hsub fun h₁ hh₁ hnot => ?_
  have hgt : 2 < (h₁ : ℝ) / (2 : ℝ) ^ j_B := by
    have hlt_fl : ⌊2 * (2 : ℝ) ^ j_B⌋₊ < h₁ := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have := (Finset.mem_Icc.mp hh₁).1; omega
    have h2 : 2 * (2 : ℝ) ^ j_B < (h₁ : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlt_fl)
    exact (lt_div_iff₀ (by positivity)).mpr h2
  have h0 : dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) = 0 :=
    dyadicBump_eq_zero_of_not_mem fun hm => not_lt_of_ge hm.2 hgt
  rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]

set_option maxHeartbeats 2400000 in
/-- Master Stage-2A theorem: reduces `‖stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖` directly
to a sum over `(d_a, s_r, r_nat, g_k, g_u, g_kv, v_0, b_k, s_h, j_B)` of `√(E_sq ...)`. -/
theorem stage1S1OffSmoothRecip_le_of_squared_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q J_H W_pow : ℕ} {Q M U V : ℝ} {Ubox Vbox Kset : Finset ℕ}
        {α α_U α_V : ℕ → ℝ} {a : ℤ},
      let K : ℝ := U * V
      1 ≤ Q → 1 ≤ M → 1 ≤ U → 1 ≤ V → Q ≤ 2 * K → ⌊3 * Q⌋₊ ≤ R_Q →
      a ≠ 0 → 1 ≤ W_pow →
      (∀ u ∈ Ubox, Odd u ∧ U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U ∧ |α_U u| ≤ 1) →
      (∀ v ∈ Vbox, Odd v ∧ V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V ∧ powPart v ≤ W_pow ∧ |α_V v| ≤ 1) →
      (∀ k ∈ Kset, Odd k ∧ K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * K ∧ |α k| ≤ 1) →
      (∀ p ∈ Ubox ×ˢ Vbox, p.1 * p.2 ∈ Kset) →
      (∀ k ∈ Kset, α k = ∑ p ∈ Ubox ×ˢ Vbox, if p.1 * p.2 = k then α_U p.1 * α_V p.2 else 0) →
      ∀ (E_sq : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℕ → ℝ),
        (∀ d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B, 0 ≤ E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B) →
        (∀ d_a ∈ a.natAbs.divisors, ∀ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∀ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
          let r_eff := r_nat * d_a
          ∀ g_k ∈ r_nat.divisors, ∀ g_u ∈ g_k.divisors,
          let g_v := g_k / g_u
          let r' := r_eff / g_k
          ∀ g_kv ∈ Finset.Icc 1 (r_eff * W_pow),
          ∀ v_0 ∈ (Finset.range r_eff).filter (fun v_0 => v_0.Coprime r_eff),
          ∀ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ),
          ∀ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∀ j_B ∈ Finset.range (J_H + 1),
          let U_eff : ℝ := U / (g_u : ℝ)
          let K_j : ℝ := (K / (g_k : ℝ)) * (2 : ℝ) ^ b_k
          let B : ℝ := (2 : ℝ) ^ j_B
          let V₁set := stage2V1Set Vbox r_eff g_v g_kv v_0
          (Odd g_k ∧ Odd g_kv ∧ d_a.Coprime g_k ∧ d_a.Coprime g_kv ∧
            g_u ≤ ⌊2 * U⌋₊ ∧ g_v * g_kv ≤ ⌊2 * V⌋₊ ∧ g_k ≤ ⌊4 * K⌋₊ ∧ V₁set.Nonempty) →
          ∀ (ξ : ℝ) (c_V : ℕ → ℂ), (∀ v ∈ V₁set, ‖c_V v‖ ≤ 1) →
            stage2SquaredSum s_r r' g_k g_kv (a / (d_a : ℤ)) s_h B ξ U_eff K_j V₁set c_V ≤
              (1 + |ξ|) ^ 8 * E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B) →
        ‖stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ ≤
          C * (M / Q) * (1 + K / Q) ^ 2 *
            ∑ d_a ∈ a.natAbs.divisors,
            ∑ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
            ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
            ∑ g_k ∈ r_nat.divisors,
            ∑ g_u ∈ g_k.divisors,
            ∑ g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
            ∑ v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
            ∑ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ),
            ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
            ∑ j_B ∈ Finset.range (J_H + 1),
              Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) *
                Real.sqrt (E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B) := by
  obtain ⟨C_3d, hC3d, h3d⟩ := exists_stage2_3d_kernel_L1_bound
  refine ⟨4 * C_3d, by positivity, ?_⟩
  intro R_Q J_H W_pow Q M U V Ubox Vbox Kset α α_U α_V a K
    hQ1 hM1 hU1 hV1 hQK hRQ ha hWp hUbox hVbox hKset hUV_in hα_eq E_sq hE_nn hE_bd
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  have hUpos : 0 < U := by linarith
  have hVpos : 0 < V := by linarith
  have hKpos : 0 < K := mul_pos hUpos hVpos
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  -- Step 1: Expand `α k₁` via `(u, v) ∈ Ubox × Vbox`, `1_{q.Coprime |a|}` via Möbius, and `smoothFreqCut` via `(s_h, j_B, h₁)`.
  have hrew_da :
      stage1S1OffSmoothRecip R_Q J_H Q M Kset α a =
      ((M / Q : ℝ) : ℂ) * ∑ d_a ∈ a.natAbs.divisors, ((ArithmeticFunction.moebius d_a : ℤ) : ℂ) *
        ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
          ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => d_a ∣ q),
            (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
              ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                  (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
                      (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
                        invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
                else 0 := by
    have hsum_h := stage2A_sum_h_split J_H M a
    -- Expand `α k₁`, Möbius on `q.Coprime |a|`, and `hsum_h`.
    unfold stage1S1OffSmoothRecip
    have hq_mob : ∀ q ∈ Finset.Icc 1 R_Q,
        (if q.Coprime a.natAbs then (1 : ℂ) else 0) =
          ∑ d_a ∈ a.natAbs.divisors, if d_a ∣ q then ((ArithmeticFunction.moebius d_a : ℤ) : ℂ) else 0 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hmC : ((if q.Coprime a.natAbs then (1 : ℤ) else 0 : ℤ) : ℂ) =
          ((∑ d_a ∈ a.natAbs.divisors, if d_a ∣ q then ArithmeticFunction.moebius d_a else 0 : ℤ) : ℂ) := by
        exact_mod_cast sum_moebius_coprime_indicator hq1 ha_pos
      rw [show (if q.Coprime a.natAbs then (1 : ℂ) else 0) = ((if q.Coprime a.natAbs then (1 : ℤ) else 0 : ℤ) : ℂ) by
        split_ifs <;> simp, hmC, Int.cast_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    have hstep1 : ∀ q ∈ Finset.Icc 1 R_Q,
        (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
          if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
            (α k₁ : ℂ) * (α k₂ : ℂ) *
              ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
          else 0) =
        ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
          if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
            (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
              ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase (u * v) q (-a * h)
          else 0 := by
      intro q _
      let F : ℕ → ℂ := fun k₁ => ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
        if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
          (α k₂ : ℂ) * ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
            (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
        else 0
      calc (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) *
                ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                  (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
            else 0)
          = ∑ k₁ ∈ Kset, (α k₁ : ℂ) * F k₁ :=
            Finset.sum_congr rfl fun k₁ _ => by dsimp only [F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> ring
        _ = ∑ k₁ ∈ Kset, (∑ p ∈ Ubox ×ˢ Vbox, if p.1 * p.2 = k₁ then (α_U p.1 : ℂ) * (α_V p.2 : ℂ) else 0) * F k₁ := by
            refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
            rw [hα_eq k₁ hk₁]; push_cast
            congr 1; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
        _ = ∑ p ∈ Ubox ×ˢ Vbox, ∑ k₁ ∈ Kset, if p.1 * p.2 = k₁ then ((α_U p.1 : ℂ) * (α_V p.2 : ℂ)) * F k₁ else 0 := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k₁ _ => by split_ifs <;> ring
        _ = ∑ p ∈ Ubox ×ˢ Vbox, ((α_U p.1 : ℂ) * (α_V p.2 : ℂ)) * F (p.1 * p.2) :=
            Finset.sum_congr rfl fun p hp => by rw [Finset.sum_ite_eq, ite_eq_left (hUV_in p hp)]
        _ = _ := by
            rw [Finset.sum_product]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              dsimp only [F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> ring
    rw [Finset.sum_filter]
    let termQ (q : ℕ) : ℂ :=
      (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
        ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
          if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
            (α k₁ : ℂ) * (α k₂ : ℂ) *
              ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase k₁ q (-a * h)
          else 0
    have hrew1 :
        (M : ℂ) * ∑ q ∈ Finset.Icc 1 R_Q, (if q.Coprime a.natAbs then termQ q else 0) =
        ((M / Q : ℝ) : ℂ) * ∑ d_a ∈ a.natAbs.divisors, ((ArithmeticFunction.moebius d_a : ℤ) : ℂ) *
          ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => d_a ∣ q),
            (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
              ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                  (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                    ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                      (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
                        invPhase (u * v) (q / d_a) (-(a / (d_a : ℤ)) * h)
                else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hmid :
          (∑ q ∈ Finset.Icc 1 R_Q, (M : ℂ) * (if q.Coprime a.natAbs then termQ q else 0)) =
          ∑ q ∈ Finset.Icc 1 R_Q, ∑ d_a ∈ a.natAbs.divisors,
            if d_a ∣ q then
              ((M / Q : ℝ) : ℂ) * ((ArithmeticFunction.moebius d_a : ℤ) : ℂ) *
                (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
                  ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                    if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                      (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                        ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                          (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
                            invPhase (u * v) (q / d_a) (-(a / (d_a : ℤ)) * h)
                    else 0
            else 0 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hdiv : (M : ℂ) * (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) =
            ((M / Q : ℝ) : ℂ) * (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) := by
          exact_mod_cast (show M * (dispPhi ((q : ℝ) / Q) / (q : ℝ)) = (M / Q) * (dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) by
            field_simp [hQpos.ne'])
        have hsub_da : ∀ d_a ∈ a.natAbs.divisors, d_a ∣ q →
            (∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
              if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase (u * v) q (-a * h)
              else 0) =
            ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
              if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                  ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                    (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
                      invPhase (u * v) (q / d_a) (-(a / (d_a : ℤ)) * h)
              else 0 := fun d_a hd_a hdq =>
          Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun k₂ _ => by
            split_ifs with hcond
            · congr 1; refine Finset.sum_congr rfl fun h _ => ?_; congr 1
              have hu1 : 1 ≤ u := by exact_mod_cast (show (0 : ℝ) < (u : ℝ) by linarith [(hUbox u hu).2.1])
              have hv1 : 1 ≤ v := by exact_mod_cast (show (0 : ℝ) < (v : ℝ) by linarith [(hVbox v hv).2.1])
              have hdk : d_a.Coprime (u * v) := (Nat.Coprime.coprime_dvd_right hdq hcond.1).symm
              conv_lhs => rw [← Nat.mul_div_cancel' hdq]
              exact invPhase_mul_div_eq (Nat.mul_pos hu1 hv1) (Nat.pos_of_mem_divisors hd_a)
                (Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hd_a)) hdk
            · rfl
        have hLHS : (M : ℂ) * (if q.Coprime a.natAbs then termQ q else 0) =
            (if q.Coprime a.natAbs then (1 : ℂ) else 0) * (((M / Q : ℝ) : ℂ) *
              (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
                ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                  if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                    (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                      ∑ h ∈ (Finset.Icc (-(2 ^ (J_H + 1) : ℤ)) (2 ^ (J_H + 1) : ℤ)).filter (fun h => h ≠ 0),
                        (smoothFreqCut J_H h : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase (u * v) q (-a * h)
                  else 0) := by
          dsimp only [termQ]; rw [hstep1 q hq]; split_ifs
          · rw [one_mul, ← mul_assoc, hdiv]
          · simp
        rw [hLHS, hq_mob q hq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d_a hd_a => ?_
        split_ifs with hdq
        · rw [hsub_da d_a hd_a hdq]; ring
        · simp
      rw [hmid, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d_a _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [hrew1]; congr 1
    refine Finset.sum_congr rfl fun d_a _ => ?_; congr 1
    simp_rw [hsum_h]
    -- Pull `∑ s_h, ∑ j_B` out of `∑ q, ∑ u, ∑ v, ∑ k₂`.
    have hpull : ∀ (S_q : Finset ℕ),
        (∑ q ∈ S_q, (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
          ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
            if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
              (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
                    (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
                      invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
            else 0) =
        ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
          ∑ q ∈ S_q, (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
            ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
              if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
                    (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
                      invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
              else 0 := by
      intro S_q
      have h1 : ∀ (q : ℕ),
          (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
            ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
              (if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                  ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
                      (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
                        invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
              else 0) =
          ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
            (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
              ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                  (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
                      (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
                        invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
                else 0 := by
        intro q
        have hsj : ∀ (f : ℕ → ℕ → ℕ → ℤ → ℕ → ℂ),
            (∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
              ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1), f u v k₂ s_h j_B) =
            ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
              ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v), f u v k₂ s_h j_B := by
          intro f
          calc _ = ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v), ∑ j_B ∈ Finset.range (J_H + 1), f u v k₂ s_h j_B :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
            _ = ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
                ∑ j_B ∈ Finset.range (J_H + 1), ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v), f u v k₂ s_h j_B :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s_h _ => Finset.sum_comm
            _ = ∑ u ∈ Ubox, ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ v ∈ Vbox,
                ∑ j_B ∈ Finset.range (J_H + 1), ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v), f u v k₂ s_h j_B :=
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = ∑ u ∈ Ubox, ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
                ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v), f u v k₂ s_h j_B :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s_h _ => Finset.sum_comm
            _ = ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ u ∈ Ubox, ∑ j_B ∈ Finset.range (J_H + 1),
                ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v), f u v k₂ s_h j_B := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun s_h _ => Finset.sum_comm
        calc _ = ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
              ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
                if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                  (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
                    ((α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
                        (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
                          𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
                          invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ)))
                else 0 := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun k₂ _ => ?_
              split_ifs
              · simp_rw [Finset.mul_sum]
              · simp
          _ = ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ j_B ∈ Finset.range (J_H + 1),
              ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                  (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
                    ((α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j_B⌋₊,
                        (dyadicBump ((h₁ : ℝ) / (2 : ℝ) ^ j_B) : ℂ) *
                          𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
                          invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ)))
                else 0 := hsj _
          _ = _ := by
              refine Finset.sum_congr rfl fun s_h _ => Finset.sum_congr rfl fun j_B _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact hpull _
  -- Now bound each `(d_a, s_h, j_B)` term via exact bijection into `(s_r, r_nat, g_k, g_u, g_kv, v_0, b_k)` + `norm_stage2_slice_le`!
  rw [hrew_da, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hMpos.le hQpos.le)]
  have hrhs_da :
      4 * C_3d * (M / Q) * (1 + K / Q) ^ 2 *
        ∑ d_a ∈ a.natAbs.divisors,
        ∑ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
        ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
        ∑ g_k ∈ r_nat.divisors,
        ∑ g_u ∈ g_k.divisors,
        ∑ g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
        ∑ v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
        ∑ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ),
        ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
        ∑ j_B ∈ Finset.range (J_H + 1),
          Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) *
            Real.sqrt (E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B) =
      (M / Q) *
        ∑ d_a ∈ a.natAbs.divisors,
          ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∑ j_B ∈ Finset.range (J_H + 1),
          ∑ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
          ∑ g_k ∈ r_nat.divisors,
          ∑ g_u ∈ g_k.divisors,
          ∑ g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
          ∑ v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
          ∑ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ),
            4 * C_3d * (1 + K / Q) ^ 2 *
              Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) *
              Real.sqrt (E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B) := by
    have hswap1 : ∀ (d_a : ℕ) {ι : Type} (S : Finset ι)
        (F : ι → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ),
        (∑ i ∈ S,
          ∑ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
          ∑ g_k ∈ r_nat.divisors,
          ∑ g_u ∈ g_k.divisors,
          ∑ g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
          ∑ v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
          ∑ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ), F i s_r r_nat g_k g_u g_kv v_0 b_k) =
        ∑ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
        ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
        ∑ g_k ∈ r_nat.divisors,
        ∑ g_u ∈ g_k.divisors,
        ∑ g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
        ∑ v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
        ∑ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ),
        ∑ i ∈ S, F i s_r r_nat g_k g_u g_kv v_0 b_k := by
      intro d_a ι S F
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_nat _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g_k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g_u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g_kv _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v_0 _ => Finset.sum_comm
    have hpull_c : ∀ d_a : ℕ,
        (∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
         ∑ j_B ∈ Finset.range (J_H + 1),
         ∑ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
         ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
         ∑ g_k ∈ r_nat.divisors,
         ∑ g_u ∈ g_k.divisors,
         ∑ g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
         ∑ v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
         ∑ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ),
           4 * C_3d * (1 + K / Q) ^ 2 *
             Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) *
             Real.sqrt (E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B)) =
        (4 * C_3d * (1 + K / Q) ^ 2) *
          ∑ s_r ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∑ r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊,
          ∑ g_k ∈ r_nat.divisors,
          ∑ g_u ∈ g_k.divisors,
          ∑ g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow),
          ∑ v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a)),
          ∑ b_k ∈ ({(0 : ℕ), 1} : Finset ℕ),
          ∑ s_h ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ∑ j_B ∈ Finset.range (J_H + 1),
            Real.sqrt ((U / (g_u : ℝ)) * (K / (g_k : ℝ))) *
              Real.sqrt (E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B) := fun d_a => by
      simp_rw [hswap1 d_a (Finset.range (J_H + 1))]
      rw [hswap1 d_a ({(1 : ℤ), -1} : Finset ℤ)]
      simp only [Finset.mul_sum, mul_assoc]
    conv_rhs => rw [Finset.sum_congr rfl (fun d_a _ => hpull_c d_a), ← Finset.mul_sum]
    ring
  rw [hrhs_da]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d_a hd_a => ?_))
    (div_nonneg hMpos.le hQpos.le)
  have hd_pos : 1 ≤ d_a := Nat.pos_of_mem_divisors hd_a
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (norm_moebius_le_one d_a) (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s_h hs_h =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j_B hj_B => ?_))
  · -- Exact bijection for fixed `(d_a, s_h, j_B)` into the 7-tuple `(s_r, r_nat, g_k, g_u, g_kv, v_0, b_k)`.
      set B : ℝ := (2 : ℝ) ^ j_B
      have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
      have hsh_pm : s_h = 1 ∨ s_h = -1 := by simpa using hs_h
      let innerH (q u v : ℕ) : ℂ :=
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / (q : ℝ)) *
            invPhase (u * v) (q / d_a) (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
      -- Bijection between valid `(q, u, v, k₂)` (with `dispPhi (q / Q) ≠ 0`) and valid `((s_r, r_nat, g_k, g_u, g_kv, v_0, b_k), (u₁, k₂', v₁))`!
      let DomLHS := ((Finset.Icc 1 R_Q).filter (fun q => d_a ∣ q ∧ dispPhi ((q : ℝ) / Q) ≠ 0)) ×ˢ
        (Ubox ×ˢ (Vbox ×ˢ Kset))
      let GoodLHS := DomLHS.filter fun x : ℕ × ℕ × ℕ × ℕ =>
        let q := x.1; let u := x.2.1; let v := x.2.2.1; let k₂ := x.2.2.2
        k₂ ≠ u * v ∧ (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q)
      have hlhs_eq :
          (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => d_a ∣ q),
            (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
              ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                  (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) * innerH q u v
                else 0) =
          ∑ x ∈ GoodLHS,
            (((dispPhi ((x.1 : ℝ) / Q) / ((x.1 : ℝ) / Q)) : ℝ) : ℂ) *
              (α_U x.2.1 : ℂ) * (α_V x.2.2.1 : ℂ) * (α x.2.2.2 : ℂ) * innerH x.1 x.2.1 x.2.2.1 := by
        dsimp only [GoodLHS, DomLHS]
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        have hdrop : (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => d_a ∣ q),
            (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
              ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                  (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) * innerH q u v
                else 0) =
            ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => d_a ∣ q ∧ dispPhi ((q : ℝ) / Q) ≠ 0),
              (((dispPhi ((q : ℝ) / Q) / ((q : ℝ) / Q)) : ℝ) : ℂ) *
                ∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ u * v),
                  if (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) then
                    (α_U u : ℂ) * (α_V v : ℂ) * (α k₂ : ℂ) * innerH q u v
                  else 0 := by
          symm
          refine Finset.sum_subset (fun q hq => by
            have hf := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩) fun q hq hnot => ?_
          have h0 : dispPhi ((q : ℝ) / Q) = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2, hne⟩)
          rw [h0, zero_div, Complex.ofReal_zero, zero_mul]
        rw [hdrop]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => by
          by_cases hne : k₂ ≠ u * v <;> by_cases hc : (u * v).Coprime q ∧ ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) <;>
            simp [hne, hc, mul_assoc]
      -- Classify each `x = (q, u, v, k₂) ∈ GoodLHS` by its unique parameter tuple `key x`.
      let key (x : ℕ × ℕ × ℕ × ℕ) : ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
        let q := x.1; let u := x.2.1; let v := x.2.2.1; let k₂ := x.2.2.2
        let s_r : ℤ := if k₂ < u * v then 1 else -1
        let r_nat : ℕ := ((u * v : ℤ) - (k₂ : ℤ)).natAbs / q
        let r_eff := r_nat * d_a
        let g_k := (u * v).gcd k₂
        let g_u := g_k.gcd u
        let g_v := g_k / g_u
        let g_kv := rSmoothPart r_eff (v / g_v)
        let v₁ := (v / g_v) / g_kv
        let v_0 := v₁ % r_eff
        let b_k := if ((k₂ / g_k : ℕ) : ℝ) < 2 * (K / (g_k : ℝ)) then 0 else 1
        (s_r, r_nat, g_k, g_u, g_kv, v_0, b_k)
      -- Define the fiber-indexed sum via `Finset.sum_fiberwise_of_maps_to`!
      let ParamSpace : Finset (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
        ({(1 : ℤ), -1} : Finset ℤ).biUnion fun s_r =>
        (Finset.Icc 1 ⌊8 * K / Q⌋₊).biUnion fun r_nat =>
        r_nat.divisors.biUnion fun g_k =>
        g_k.divisors.biUnion fun g_u =>
        (Finset.Icc 1 (r_nat * d_a * W_pow)).biUnion fun g_kv =>
        ((Finset.range (r_nat * d_a)).filter (fun v_0 => v_0.Coprime (r_nat * d_a))).biUnion fun v_0 =>
        ({(0 : ℕ), 1} : Finset ℕ).image fun b_k => (s_r, r_nat, g_k, g_u, g_kv, v_0, b_k)
      have hmaps : ∀ x ∈ GoodLHS, key x ∈ ParamSpace := by
        intro x hx
        rcases x with ⟨q, u, v, k₂⟩
        have hf := Finset.mem_filter.mp hx
        have hq_m := Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1
        have hu_m := (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).1
        have hv_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).2).1
        have hk2_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).2).2
        have hne : k₂ ≠ u * v := hf.2.1
        have hcop_q : (u * v).Coprime q := hf.2.2.1
        have hcong : ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) := hf.2.2.2
        have hqI : (q : ℝ) ∈ Set.Icc (Q / 2) (5 * Q / 2) := by
          have h1 : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
            by_contra hnot; exact hq_m.2.2 (dispPhi_eq_zero_of_not_mem hnot)
          exact ⟨by have := (le_div_iff₀ hQpos).mp h1.1; linarith,
                 by have := (div_le_iff₀ hQpos).mp h1.2; linarith⟩
        have hq_pos : 1 ≤ q := (Finset.mem_Icc.mp hq_m.1).1
        have hu_p := hUbox u hu_m; have hv_p := hVbox v hv_m; have hk2_p := hKset k₂ hk2_m
        have hu1 : 1 ≤ u := by exact_mod_cast (show (0 : ℝ) < (u : ℝ) by linarith)
        have hv1 : 1 ≤ v := by exact_mod_cast (show (0 : ℝ) < (v : ℝ) by linarith)
        have hq_dvd_diff : q ∣ ((u * v : ℤ) - (k₂ : ℤ)).natAbs := by
          rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [← Nat.cast_mul]; exact sub_eq_zero.mpr hcong
        have hdiff_pos : 0 < ((u * v : ℤ) - (k₂ : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
        set r_nat := ((u * v : ℤ) - (k₂ : ℤ)).natAbs / q
        have hr_pos : 1 ≤ r_nat := Nat.div_pos (Nat.le_of_dvd hdiff_pos hq_dvd_diff) hq_pos
        have hr_le : r_nat ≤ ⌊8 * K / Q⌋₊ := by
          apply Nat.le_floor
          have hmul : (r_nat : ℝ) * (q : ℝ) = (((u * v : ℤ) - (k₂ : ℤ)).natAbs : ℝ) := by
            exact_mod_cast (mul_comm q r_nat ▸ Nat.mul_div_cancel' hq_dvd_diff)
          have habs_le : (((u * v : ℤ) - (k₂ : ℤ)).natAbs : ℝ) ≤ 4 * K := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul,
              Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
            have huv_le : (u : ℝ) * (v : ℝ) ≤ 4 * K := by
              unfold K; calc (u : ℝ) * (v : ℝ) ≤ (2 * U) * (2 * V) :=
                    mul_le_mul hu_p.2.2.1 hv_p.2.2.1 (by positivity) (by positivity)
                _ = 4 * (U * V) := by ring
            have huv_nn : 0 ≤ (u : ℝ) * (v : ℝ) := by positivity
            have hk2_nn : 0 ≤ (k₂ : ℝ) := Nat.cast_nonneg _
            exact abs_le.mpr ⟨by linarith [hk2_p.2.2.1], by linarith⟩
          have hqposR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
          calc (r_nat : ℝ) = (((u * v : ℤ) - (k₂ : ℤ)).natAbs : ℝ) / (q : ℝ) := (eq_div_iff hqposR.ne').mpr hmul
            _ ≤ (4 * K) / (Q / 2) := div_le_div₀ (by positivity) habs_le (by positivity) hqI.1
            _ = 8 * K / Q := by ring
        set g_k := (u * v).gcd k₂
        have hgk_dvd_r : g_k ∣ r_nat := by
          have hd1 : g_k ∣ ((u * v : ℤ) - (k₂ : ℤ)).natAbs := by
            rw [← Int.natCast_dvd]
            exact dvd_sub (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
              (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
          rw [← Nat.mul_div_cancel' hq_dvd_diff] at hd1
          have hgc_q : g_k.Coprime q := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hcop_q
          exact hgc_q.dvd_of_dvd_mul_left hd1
        set g_u := g_k.gcd u
        set g_v := g_k / g_u
        have hgv_dvd_v : g_v ∣ v := by
          have hgu_dvd : g_u ∣ g_k := Nat.gcd_dvd_left g_k u
          have hgk_pos : 0 < g_k := Nat.gcd_pos_of_pos_left k₂ (Nat.mul_pos hu1 hv1)
          have hgu_pos : 0 < g_u := Nat.gcd_pos_of_pos_left u hgk_pos
          have hcop_uv : g_v.Coprime (u / g_u) := Nat.coprime_div_gcd_div_gcd hgu_pos
          have hd : g_u * g_v ∣ (g_u * (u / g_u)) * v := by
            rw [Nat.mul_div_cancel' hgu_dvd, Nat.mul_div_cancel' (Nat.gcd_dvd_right g_k u)]
            exact Nat.gcd_dvd_left (u * v) k₂
          have hd' : g_v ∣ (u / g_u) * v := (Nat.mul_dvd_mul_iff_left hgu_pos).mp (by rwa [mul_assoc] at hd)
          exact hcop_uv.dvd_of_dvd_mul_left hd'
        have hv_div_pos : 1 ≤ v / g_v := Nat.div_pos (Nat.le_of_dvd hv1 hgv_dvd_v)
          (Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left k₂ (Nat.mul_pos hu1 hv1)) (Nat.gcd_dvd_left g_k u))
            (Nat.gcd_pos_of_pos_left u (Nat.gcd_pos_of_pos_left k₂ (Nat.mul_pos hu1 hv1))))
        set r_eff := r_nat * d_a
        have hreff_pos : 1 ≤ r_eff := Nat.mul_pos hr_pos hd_pos
        set g_kv := rSmoothPart r_eff (v / g_v)
        have hgkv_le : g_kv ≤ r_eff * W_pow := by
          have h1 := rSmoothPart_le_mul_powPart hreff_pos hv_div_pos
          have h2 : powPart (v / g_v) ≤ powPart v :=
            Nat.le_of_dvd (powPart_pos v) (powPart_dvd_of_dvd (by omega) (Nat.div_dvd_of_dvd hgv_dvd_v))
          exact h1.trans (Nat.mul_le_mul_left r_eff (h2.trans hv_p.2.2.2.1))
        set v₁ := (v / g_v) / g_kv
        have hv1_cop : v₁.Coprime r_eff := div_rSmoothPart_coprime hreff_pos hv_div_pos
        have hv0_cop : (v₁ % r_eff).Coprime r_eff := by
          unfold Nat.Coprime; rw [← Nat.gcd_rec r_eff v₁, Nat.gcd_comm]; exact hv1_cop
        dsimp only [ParamSpace, key]
        refine Finset.mem_biUnion.mpr ⟨if k₂ < u * v then (1 : ℤ) else -1, by split_ifs <;> simp, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨r_nat, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨g_k, Nat.mem_divisors.mpr ⟨hgk_dvd_r, by omega⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨g_u, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,
          (Nat.gcd_pos_of_pos_left k₂ (Nat.mul_pos hu1 hv1)).ne'⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨g_kv, Finset.mem_Icc.mpr ⟨rSmoothPart_pos _ _, hgkv_le⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨v₁ % r_eff,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt v₁ hreff_pos), hv0_cop⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨if ((k₂ / g_k : ℕ) : ℝ) < 2 * (K / (g_k : ℝ)) then 0 else 1,
          by split_ifs <;> simp, rfl⟩
      rw [hlhs_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine (norm_sum_le _ _).trans ?_
      -- Rewrite the outer `ParamSpace` sum into the nested 7-fold sum and bound EVERY fiber via `norm_stage2_slice_le`!
      have hfiber_bd : ∀ p ∈ ParamSpace,
          ‖∑ x ∈ GoodLHS.filter (fun x => key x = p),
            (((dispPhi ((x.1 : ℝ) / Q) / ((x.1 : ℝ) / Q)) : ℝ) : ℂ) *
              (α_U x.2.1 : ℂ) * (α_V x.2.2.1 : ℂ) * (α x.2.2.2 : ℂ) * innerH x.1 x.2.1 x.2.2.1‖ ≤
          4 * C_3d * (1 + K / Q) ^ 2 *
            Real.sqrt ((U / (p.2.2.2.1 : ℝ)) * (K / (p.2.2.1 : ℝ))) *
            Real.sqrt (E_sq d_a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 s_h j_B) := by
        intro p hp
        rcases p with ⟨s_r, r_nat, g_k, g_u, g_kv, v_0, b_k⟩
        by_cases hemp : (GoodLHS.filter (fun x => key x = (s_r, r_nat, g_k, g_u, g_kv, v_0, b_k))).Nonempty
        · -- Unpack membership in `ParamSpace` and witness `x₀` in the nonempty fiber!
          obtain ⟨x₀, hx₀⟩ := hemp
          have hx₀_g := (Finset.mem_filter.mp hx₀).1
          have hx₀_k := (Finset.mem_filter.mp hx₀).2
          -- Recover membership of every coordinate in its range from `ParamSpace`.
          have hp_unp : s_r ∈ ({(1 : ℤ), -1} : Finset ℤ) ∧
              r_nat ∈ Finset.Icc 1 ⌊8 * K / Q⌋₊ ∧
              g_k ∈ r_nat.divisors ∧
              g_u ∈ g_k.divisors ∧
              g_kv ∈ Finset.Icc 1 (r_nat * d_a * W_pow) ∧
              v_0 ∈ (Finset.range (r_nat * d_a)).filter (fun v => v.Coprime (r_nat * d_a)) ∧
              b_k ∈ ({(0 : ℕ), 1} : Finset ℕ) := by
            dsimp only [ParamSpace] at hp
            simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hp
            rcases hp with ⟨_, hs1, _, hs2, _, hs3, _, hs4, _, hs5, _, hs6, _, hs7, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
          rcases hp_unp with ⟨hsr_m, hrnat_m, hgk_m, hgu_m, hgkv_m, hv0_m, hbk_m⟩
          have hr_nat_pos : 1 ≤ r_nat := (Finset.mem_Icc.mp hrnat_m).1
          have hgk_dvd : g_k ∣ r_nat := Nat.dvd_of_mem_divisors hgk_m
          have hgk_pos : 1 ≤ g_k := Nat.pos_of_mem_divisors hgk_m
          have hgu_dvd : g_u ∣ g_k := Nat.dvd_of_mem_divisors hgu_m
          have hgu_pos : 1 ≤ g_u := Nat.pos_of_mem_divisors hgu_m
          have hgkv_pos : 1 ≤ g_kv := (Finset.mem_Icc.mp hgkv_m).1
          set r_eff := r_nat * d_a
          set g_v := g_k / g_u
          set r' := r_eff / g_k
          have hgv_pos : 1 ≤ g_v := Nat.div_pos (Nat.le_of_dvd hgk_pos hgu_dvd) hgu_pos
          have hgu_gv : g_u * g_v = g_k := Nat.mul_div_cancel' hgu_dvd
          have hgk_dvd_reff : g_k ∣ r_eff := dvd_mul_of_dvd_left hgk_dvd d_a
          have hr'_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hr_nat_pos hd_pos) hgk_dvd_reff) hgk_pos
          have hgk_r' : g_k * r' = r_eff := Nat.mul_div_cancel' hgk_dvd_reff
          -- Extract validity `(Odd g_k, Odd g_kv, d_a.Coprime g_k, d_a.Coprime g_kv, bounds, V₁set.Nonempty)` from `x₀`!
          have hvalid : Odd g_k ∧ Odd g_kv ∧ d_a.Coprime g_k ∧ d_a.Coprime g_kv ∧
              g_u ≤ ⌊2 * U⌋₊ ∧ g_v * g_kv ≤ ⌊2 * V⌋₊ ∧ g_k ≤ ⌊4 * K⌋₊ ∧
              (stage2V1Set Vbox r_eff g_v g_kv v_0).Nonempty := by
            rcases x₀ with ⟨q₀, u₀, v₀, k₂₀⟩
            have hf0 := Finset.mem_filter.mp hx₀_g
            have hq0_m := Finset.mem_filter.mp (Finset.mem_product.mp hf0.1).1
            have hu0_m := (Finset.mem_product.mp (Finset.mem_product.mp hf0.1).2).1
            have hv0_m' := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hf0.1).2).2).1
            have hk20_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hf0.1).2).2).2
            dsimp only [key] at hx₀_k
            have heq := Prod.mk.inj hx₀_k
            have heq2 := Prod.mk.inj heq.2
            have heq3 := Prod.mk.inj heq2.2
            have heq4 := Prod.mk.inj heq3.2
            have heq5 := Prod.mk.inj heq4.2
            have heq6 := Prod.mk.inj heq5.2
            have hgk_eq : (u₀ * v₀).gcd k₂₀ = g_k := heq3.1
            have hgu_eq : g_k.gcd u₀ = g_u := by rw [← hgk_eq]; exact heq4.1
            have hrnat_eq : ((u₀ * v₀ : ℤ) - (k₂₀ : ℤ)).natAbs / q₀ = r_nat := heq2.1
            have hgkv_eq : rSmoothPart r_eff (v₀ / g_v) = g_kv := by
              have h1 := heq5.1
              simpa only [hrnat_eq, hgk_eq, hgu_eq, r_eff, g_v] using h1
            have hv0_eq : ((v₀ / g_v) / g_kv) % r_eff = v_0 := by
              have h1 := heq6.1
              simpa only [hrnat_eq, hgk_eq, hgu_eq, hgkv_eq, r_eff, g_v] using h1
            have hu0_p := hUbox u₀ hu0_m; have hv0_p := hVbox v₀ hv0_m'; have hk20_p := hKset k₂₀ hk20_m
            have hgk_dvd_uv : g_k ∣ u₀ * v₀ := hgk_eq ▸ Nat.gcd_dvd_left _ _
            have hgk_dvd_k2 : g_k ∣ k₂₀ := hgk_eq ▸ Nat.gcd_dvd_right _ _
            have hgu_dvd_u : g_u ∣ u₀ := hgu_eq ▸ Nat.gcd_dvd_right _ _
            have hgv_dvd_v : g_v ∣ v₀ := by
              have hcop : g_v.Coprime (u₀ / g_u) := by
                have h1 : g_k.gcd u₀ = g_u := hgu_eq
                have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left u₀ (by omega : 0 < g_k))
                rwa [h1] at this
              have hd : g_u * g_v ∣ (g_u * (u₀ / g_u)) * v₀ := by
                rw [hgu_gv, Nat.mul_div_cancel' hgu_dvd_u]; exact hgk_dvd_uv
              exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hgu_pos).mp (by rwa [mul_assoc] at hd))
            have hodd_gk : Odd g_k := Odd.of_dvd_nat hk20_p.1 hgk_dvd_k2
            have hodd_vdiv : Odd (v₀ / g_v) := Odd.of_dvd_nat hv0_p.1 (Nat.div_dvd_of_dvd hgv_dvd_v)
            have hodd_gkv : Odd g_kv := hgkv_eq ▸ (odd_rSmoothPart_and_div hodd_vdiv).1
            have hda_cop_uv : d_a.Coprime (u₀ * v₀) := (Nat.Coprime.coprime_dvd_right hq0_m.2.1 hf0.2.2.1).symm
            have hda_cop_gk : d_a.Coprime g_k := Nat.Coprime.coprime_dvd_right hgk_dvd_uv hda_cop_uv
            have hgkv_dvd_v : g_v * g_kv ∣ v₀ := by
              have h1 : g_kv ∣ v₀ / g_v := hgkv_eq ▸ rSmoothPart_dvd _ _
              have h2 := Nat.mul_dvd_mul_left g_v h1
              rwa [Nat.mul_div_cancel' hgv_dvd_v] at h2
            have hda_cop_gkv : d_a.Coprime g_kv :=
              Nat.Coprime.coprime_dvd_right (dvd_trans (dvd_mul_left g_kv g_v) (dvd_trans hgkv_dvd_v (dvd_mul_left v₀ u₀))) hda_cop_uv
            have hgu_le : g_u ≤ ⌊2 * U⌋₊ := Nat.le_floor ((show (g_u : ℝ) ≤ (u₀ : ℝ) by
              exact_mod_cast Nat.le_of_dvd (by exact_mod_cast (show (0 : ℝ) < (u₀ : ℝ) by linarith)) hgu_dvd_u).trans hu0_p.2.2.1)
            have hgvkv_le : g_v * g_kv ≤ ⌊2 * V⌋₊ := Nat.le_floor ((show ((g_v * g_kv : ℕ) : ℝ) ≤ (v₀ : ℝ) by
              exact_mod_cast Nat.le_of_dvd (by exact_mod_cast (show (0 : ℝ) < (v₀ : ℝ) by linarith)) hgkv_dvd_v).trans hv0_p.2.2.1)
            have hgk_le : g_k ≤ ⌊4 * K⌋₊ := Nat.le_floor ((show (g_k : ℝ) ≤ (k₂₀ : ℝ) by
              exact_mod_cast Nat.le_of_dvd (by exact_mod_cast (show (0 : ℝ) < (k₂₀ : ℝ) by linarith)) hgk_dvd_k2).trans hk20_p.2.2.1)
            have hv1_in : (v₀ / g_v) / g_kv ∈ stage2V1Set Vbox r_eff g_v g_kv v_0 := by
              unfold stage2V1Set
              have hdiv_eq : (v₀ / g_v) / g_kv = v₀ / (g_v * g_kv) := Nat.div_div_eq_div_mul v₀ g_v g_kv
              have hmul_v : g_v * g_kv * ((v₀ / g_v) / g_kv) = v₀ := by rw [hdiv_eq, Nat.mul_div_cancel' hgkv_dvd_v]
              have hmul_kv : g_kv * ((v₀ / g_v) / g_kv) = v₀ / g_v :=
                Nat.mul_div_cancel' (hgkv_eq ▸ rSmoothPart_dvd _ _)
              have hvdiv_pos : 1 ≤ v₀ / g_v := Nat.div_pos (Nat.le_of_dvd (by exact_mod_cast (show (0 : ℝ) < (v₀ : ℝ) by linarith)) hgv_dvd_v) hgv_pos
              refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v₀, hv0_m', hdiv_eq.symm⟩,
                hmul_v.symm ▸ hv0_m', hmul_kv.symm ▸ hgkv_eq,
                hgkv_eq ▸ div_rSmoothPart_coprime (Nat.mul_pos hr_nat_pos hd_pos) hvdiv_pos, hv0_eq⟩
            exact ⟨hodd_gk, hodd_gkv, hda_cop_gk, hda_cop_gkv, hgu_le, hgvkv_le, hgk_le, ⟨_, hv1_in⟩⟩
          -- Define `U₁set`, `K₂set`, `V₁set` and identify the fiber sum with the exact slice sum of `norm_stage2_slice_le`!
          let U₁set := (Ubox.image (fun u => u / g_u)).filter fun u₁ =>
            g_u * u₁ ∈ Ubox ∧ u₁.Coprime g_v ∧ d_a.Coprime u₁
          let K₂set := ((Kset.image (fun k₂ => k₂ / g_k)).filter fun k₂' =>
            g_k * k₂' ∈ Kset ∧
            (if b_k = 0 then (k₂' : ℝ) < 2 * (K / (g_k : ℝ)) else 2 * (K / (g_k : ℝ)) ≤ (k₂' : ℝ)))
          let V₁set := stage2V1Set Vbox r_eff g_v g_kv v_0
          let γ : ℕ → ℕ → ℂ := fun u₁ k₂' =>
            if (u₁ * g_kv).Coprime k₂' then (α_U (g_u * u₁) : ℂ) * (α (g_k * k₂') : ℂ) else 0
          have hsr_pm : s_r = 1 ∨ s_r = -1 := by simpa using hsr_m
          have hbk_01 : b_k = 0 ∨ b_k = 1 := by simpa using hbk_m
          have hsr_sq : s_r * s_r = 1 := by rcases hsr_pm with rfl | rfl <;> norm_num
          have hfiber_eq :
              (∑ x ∈ GoodLHS.filter (fun x => key x = (s_r, r_nat, g_k, g_u, g_kv, v_0, b_k)),
                (((dispPhi ((x.1 : ℝ) / Q) / ((x.1 : ℝ) / Q)) : ℝ) : ℂ) *
                  (α_U x.2.1 : ℂ) * (α_V x.2.2.1 : ℂ) * (α x.2.2.2 : ℂ) * innerH x.1 x.2.1 x.2.2.1) =
              ∑ u₁ ∈ U₁set, ∑ k₂' ∈ K₂set,
                γ u₁ k₂' *
                ∑ v₁ ∈ V₁set,
                  if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
                    let q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
                    let w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
                    (((dispPhi w_q / w_q : ℝ) : ℂ)) * (α_V (g_v * g_kv * v₁) : ℂ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
                          𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) *
                          invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
                  else 0 := by
            let S_fib := GoodLHS.filter (fun x => key x = (s_r, r_nat, g_k, g_u, g_kv, v_0, b_k))
            let S_rhs := (U₁set ×ˢ (K₂set ×ˢ V₁set)).filter fun y =>
              let u₁ := y.1; let k₂' := y.2.1; let v₁ := y.2.2
              (u₁ * g_kv).Coprime k₂' ∧
              ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) ∧
              dispPhi (((d_a : ℝ) * ((s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ) : ℤ) : ℝ)) / Q) ≠ 0 ∧
              (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)).toNat.Coprime (g_k * u₁ * g_kv * v₁)
            have hrhs_eq_S :
                (∑ u₁ ∈ U₁set, ∑ k₂' ∈ K₂set,
                  γ u₁ k₂' *
                  ∑ v₁ ∈ V₁set,
                    if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
                      let q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
                      let w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
                      (((dispPhi w_q / w_q : ℝ) : ℂ)) * (α_V (g_v * g_kv * v₁) : ℂ) *
                        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                          (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
                            𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) *
                            invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
                    else 0) =
                ∑ y ∈ S_rhs,
                  let u₁ := y.1; let k₂' := y.2.1; let v₁ := y.2.2
                  let q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
                  let w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
                  (((dispPhi w_q / w_q : ℝ) : ℂ)) * (α_U (g_u * u₁) : ℂ) * (α_V (g_v * g_kv * v₁) : ℂ) *
                    (α (g_k * k₂') : ℂ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
                        𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) *
                        invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ)) := by
              have hprod :
                  (∑ u₁ ∈ U₁set, ∑ k₂' ∈ K₂set,
                    γ u₁ k₂' *
                    ∑ v₁ ∈ V₁set,
                      if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
                        let q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
                        let w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
                        (((dispPhi w_q / w_q : ℝ) : ℂ)) * (α_V (g_v * g_kv * v₁) : ℂ) *
                          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                            (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
                              𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) *
                              invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
                      else 0) =
                  ∑ y ∈ U₁set ×ˢ (K₂set ×ˢ V₁set),
                    let u₁ := y.1; let k₂' := y.2.1; let v₁ := y.2.2
                    γ u₁ k₂' *
                      if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
                        let q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
                        let w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
                        (((dispPhi w_q / w_q : ℝ) : ℂ)) * (α_V (g_v * g_kv * v₁) : ℂ) *
                          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                            (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
                              𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) *
                              invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))
                      else 0 := by
                rw [Finset.sum_product]
                refine Finset.sum_congr rfl fun u₁ _ => ?_
                rw [Finset.sum_product]
                refine Finset.sum_congr rfl fun k₂' _ => Finset.mul_sum _ _ _
              rw [hprod]
              symm
              refine (Finset.sum_congr rfl fun y hy => ?_).trans
                (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_)
              · have hf := (Finset.mem_filter.mp hy).2
                dsimp only [γ]; rw [ite_eq_left hf.1, ite_eq_left hf.2.1]; ring
              · rcases y with ⟨u₁, k₂', v₁⟩
                dsimp only
                by_cases hc1 : (u₁ * g_kv).Coprime k₂'
                · by_cases hc2 : (r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)
                  · set q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
                    set w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
                    by_cases hc3 : dispPhi w_q ≠ 0
                    · have hc4 : ¬ q_int.toNat.Coprime (g_k * u₁ * g_kv * v₁) := fun h =>
                        hnot (Finset.mem_filter.mpr ⟨hy, hc1, hc2, hc3, h⟩)
                      have hwI : w_q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
                        by_contra hn; exact hc3 (dispPhi_eq_zero_of_not_mem hn)
                      have hqposZ : 0 < q_int := by
                        have h1 : (1 / 2 : ℝ) * Q ≤ (d_a : ℝ) * (q_int : ℝ) := (le_div_iff₀ hQpos).mp hwI.1
                        have h2 : (0 : ℝ) < (q_int : ℝ) := by
                          have : (0 : ℝ) < (d_a : ℝ) := Nat.cast_pos.mpr hd_pos
                          nlinarith
                        exact_mod_cast h2
                      have hm_pos : 1 ≤ g_k * u₁ * g_kv * v₁ := by
                        have hu1_m := (Finset.mem_product.mp hy).1
                        have hv1_m := (Finset.mem_product.mp (Finset.mem_product.mp hy).2).2
                        have hu_p := hUbox _ (Finset.mem_filter.mp hu1_m).2.1
                        have hv_p := hVbox _ (Finset.mem_filter.mp hv1_m).2.1
                        have hu1_pos : 1 ≤ u₁ := by
                          by_contra h0; push Not at h0
                          have hu0 : u₁ = 0 := by omega
                          have := hu_p.2.1; rw [hu0, mul_zero] at this; push_cast at this; linarith
                        have hv1_pos : 1 ≤ v₁ := by
                          by_contra h0; push Not at h0
                          have hv0 : v₁ = 0 := by omega
                          have := hv_p.2.1; rw [hv0, mul_zero] at this; push_cast at this; linarith
                        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hgk_pos hu1_pos) hgkv_pos) hv1_pos
                      have hsum0 : (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                          (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
                            𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) *
                            invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * (a / (d_a : ℤ)) * (h₁ : ℤ))) = 0 :=
                        Finset.sum_eq_zero fun h₁ _ => by
                          have hq_nat : q_int = (q_int.toNat : ℤ) := (Int.toNat_of_nonneg hqposZ.le).symm
                          rw [hq_nat, invPhaseZ_natCast hm_pos]
                          unfold invPhase
                          rw [dite_eq_left (by omega : g_k * u₁ * g_kv * v₁ ≠ 0), dite_eq_right hc4, mul_zero]
                      rw [ite_eq_left hc2, hsum0]; ring
                    · push Not at hc3
                      rw [ite_eq_left hc2, hc3, zero_div, Complex.ofReal_zero]; ring
                  · rw [ite_eq_right hc2, mul_zero]
                · dsimp only [γ]; rw [ite_eq_right hc1, zero_mul]
            rw [hrhs_eq_S]
            let fwd : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x => (x.2.1 / g_u, x.2.2.2 / g_k, (x.2.2.1 / g_v) / g_kv)
            let bwd : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun y =>
              let q' := (s_r * (((y.1 * g_kv * y.2.2 : ℕ) : ℤ) - (y.2.1 : ℤ)) / (r' : ℤ)).toNat
              (d_a * q', g_u * y.1, g_v * g_kv * y.2.2, g_k * y.2.1)
            refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
            · -- `fwd` maps `S_fib` into `S_rhs`.
              intro x hx
              rcases x with ⟨q, u, v, k₂⟩
              have hxg := (Finset.mem_filter.mp hx).1
              have hxk := (Finset.mem_filter.mp hx).2
              have hf := Finset.mem_filter.mp hxg
              have hq_m := Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1
              have hu_m := (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).1
              have hv_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).2).1
              have hk2_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).2).2
              dsimp only [key] at hxk
              have he1 := Prod.mk.inj hxk; have he2 := Prod.mk.inj he1.2
              have he3 := Prod.mk.inj he2.2; have he4 := Prod.mk.inj he3.2
              have he5 := Prod.mk.inj he4.2; have he6 := Prod.mk.inj he5.2
              have hsr_eq : (if k₂ < u * v then (1 : ℤ) else -1) = s_r := he1.1
              have hrnat_eq : ((u * v : ℤ) - (k₂ : ℤ)).natAbs / q = r_nat := he2.1
              have hgk_eq : (u * v).gcd k₂ = g_k := he3.1
              have hgu_eq : g_k.gcd u = g_u := by rw [← hgk_eq]; exact he4.1
              have hgkv_eq : rSmoothPart r_eff (v / g_v) = g_kv := by
                simpa only [hrnat_eq, hgk_eq, hgu_eq, r_eff, g_v] using he5.1
              have hv0_eq : ((v / g_v) / g_kv) % r_eff = v_0 := by
                simpa only [hrnat_eq, hgk_eq, hgu_eq, hgkv_eq, r_eff, g_v] using he6.1
              have hbk_eq : (if ((k₂ / g_k : ℕ) : ℝ) < 2 * (K / (g_k : ℝ)) then (0 : ℕ) else 1) = b_k := by
                simpa only [hgk_eq] using he6.2
              have hu_p := hUbox u hu_m; have hv_p := hVbox v hv_m; have hk2_p := hKset k₂ hk2_m
              have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_m.1).1
              have hgk_dvd_uv : g_k ∣ u * v := hgk_eq ▸ Nat.gcd_dvd_left _ _
              have hgk_dvd_k2 : g_k ∣ k₂ := hgk_eq ▸ Nat.gcd_dvd_right _ _
              have hgu_dvd_u : g_u ∣ u := hgu_eq ▸ Nat.gcd_dvd_right _ _
              have hcop_gv_u1 : g_v.Coprime (u / g_u) := by
                have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left u (by omega : 0 < g_k))
                rwa [hgu_eq] at this
              have hgv_dvd_v : g_v ∣ v := by
                have hd : g_u * g_v ∣ (g_u * (u / g_u)) * v := by
                  rw [hgu_gv, Nat.mul_div_cancel' hgu_dvd_u]; exact hgk_dvd_uv
                exact hcop_gv_u1.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hgu_pos).mp (by rwa [mul_assoc] at hd))
              have hgkv_dvd_vdiv : g_kv ∣ v / g_v := hgkv_eq ▸ rSmoothPart_dvd _ _
              have hgkv_dvd_v : g_v * g_kv ∣ v := by
                have := Nat.mul_dvd_mul_left g_v hgkv_dvd_vdiv
                rwa [Nat.mul_div_cancel' hgv_dvd_v] at this
              have hu_eq : g_u * (u / g_u) = u := Nat.mul_div_cancel' hgu_dvd_u
              have hk2_eq : g_k * (k₂ / g_k) = k₂ := Nat.mul_div_cancel' hgk_dvd_k2
              have hv_eq : g_v * g_kv * ((v / g_v) / g_kv) = v := by
                rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hgkv_dvd_v]
              have hda_cop_uv : d_a.Coprime (u * v) := (Nat.Coprime.coprime_dvd_right hq_m.2.1 hf.2.2.1).symm
              have hda_cop_u1 : d_a.Coprime (u / g_u) :=
                Nat.Coprime.coprime_dvd_right (dvd_trans (Nat.div_dvd_of_dvd hgu_dvd_u) (dvd_mul_right u v)) hda_cop_uv
              have hu1_in : u / g_u ∈ U₁set := Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨u, hu_m, rfl⟩, hu_eq.symm ▸ hu_m, hcop_gv_u1.symm, hda_cop_u1⟩
              have hk2'_in : k₂ / g_k ∈ K₂set := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k₂, hk2_m, rfl⟩, hk2_eq.symm ▸ hk2_m, ?_⟩
                by_cases hlt : ((k₂ / g_k : ℕ) : ℝ) < 2 * (K / (g_k : ℝ))
                · have hb0 : b_k = 0 := by rw [← hbk_eq, ite_eq_left hlt]
                  rw [ite_eq_left hb0]; exact hlt
                · have hb1 : b_k = 1 := by rw [← hbk_eq, ite_eq_right hlt]
                  rw [ite_eq_right (by omega)]; exact le_of_not_gt hlt
              have hv1_in : (v / g_v) / g_kv ∈ V₁set := by
                unfold V₁set stage2V1Set
                have hvdiv_pos : 1 ≤ v / g_v := Nat.div_pos (Nat.le_of_dvd
                  (by exact_mod_cast (show (0 : ℝ) < (v : ℝ) by linarith [hv_p.2.1])) hgv_dvd_v) hgv_pos
                refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hv_m, (Nat.div_div_eq_div_mul v g_v g_kv).symm⟩,
                  hv_eq.symm ▸ hv_m, (Nat.mul_div_cancel' hgkv_dvd_vdiv).symm ▸ hgkv_eq,
                  hgkv_eq ▸ div_rSmoothPart_coprime (Nat.mul_pos hr_nat_pos hd_pos) hvdiv_pos, hv0_eq⟩
              have huv_eq : g_k * ((u / g_u) * g_kv * ((v / g_v) / g_kv)) = u * v := by
                calc g_k * ((u / g_u) * g_kv * ((v / g_v) / g_kv))
                    = (g_u * (u / g_u)) * (g_v * g_kv * ((v / g_v) / g_kv)) := by rw [← hgu_gv]; ring
                  _ = u * v := by rw [hu_eq, hv_eq]
              have hcop_all : ((u / g_u) * g_kv * ((v / g_v) / g_kv)).Coprime (k₂ / g_k) := by
                have hgcd : g_k * ((u / g_u) * g_kv * ((v / g_v) / g_kv)).gcd (k₂ / g_k) = g_k * 1 := by
                  rw [← Nat.gcd_mul_left, huv_eq, hk2_eq, hgk_eq, mul_one]
                exact Nat.eq_of_mul_eq_mul_left hgk_pos hgcd
              have hcop_ug : ((u / g_u) * g_kv).Coprime (k₂ / g_k) := (Nat.coprime_mul_iff_left.mp hcop_all).1
              have hq_dvd_diff : q ∣ ((u * v : ℤ) - (k₂ : ℤ)).natAbs := by
                rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast; rw [← Nat.cast_mul]; exact sub_eq_zero.mpr hf.2.2.2
              have hdiff_eq : ((u * v : ℤ) - (k₂ : ℤ)) = s_r * (r_nat : ℤ) * (q : ℤ) := by
                have huvZ : ((u * v : ℕ) : ℤ) = (u : ℤ) * (v : ℤ) := Nat.cast_mul u v
                have habs_eq : (((u * v : ℤ) - (k₂ : ℤ)).natAbs : ℤ) = (r_nat : ℤ) * (q : ℤ) := by
                  exact_mod_cast (show ((u * v : ℤ) - (k₂ : ℤ)).natAbs = r_nat * q by
                    rw [← hrnat_eq, mul_comm _ q, Nat.mul_div_cancel' hq_dvd_diff])
                by_cases hlt : k₂ < u * v
                · have hs1 : s_r = 1 := by rw [← hsr_eq, ite_eq_left hlt]
                  rw [hs1, one_mul, ← habs_eq, ← huvZ, Int.natAbs_of_nonneg (by omega)]
                · have hsm1 : s_r = -1 := by rw [← hsr_eq, ite_eq_right hlt]
                  have hne_uv : k₂ ≠ u * v := hf.2.1
                  have hgt : u * v < k₂ := by omega
                  rw [hsm1, ← huvZ]; rw [← huvZ] at habs_eq
                  have hneg : ((u * v : ℕ) : ℤ) - (k₂ : ℤ) = -((((u * v : ℕ) : ℤ) - (k₂ : ℤ)).natAbs : ℤ) := by omega
                  rw [hneg, habs_eq]; ring
              have hq'_eq : q = d_a * (q / d_a) := (Nat.mul_div_cancel' hq_m.2.1).symm
              have hdiff_div : (((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ) =
                  s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ) := by
                apply Int.eq_of_mul_eq_mul_left (show (g_k : ℤ) ≠ 0 by omega)
                have hL : (g_k : ℤ) * ((((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ)) =
                    (u * v : ℤ) - (k₂ : ℤ) := by
                  have h1 : (g_k : ℤ) * (((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) = (u * v : ℤ) := by
                    exact_mod_cast huv_eq
                  have h2 : (g_k : ℤ) * ((k₂ / g_k : ℕ) : ℤ) = (k₂ : ℤ) := by exact_mod_cast hk2_eq
                  linear_combination h1 - h2
                have hR : (g_k : ℤ) * (s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ)) = s_r * (r_nat : ℤ) * (q : ℤ) := by
                  have hgr : (g_k : ℤ) * (r' : ℤ) = (r_nat : ℤ) * (d_a : ℤ) := by exact_mod_cast hgk_r'
                  have hqd : (d_a : ℤ) * ((q / d_a : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hq'_eq.symm
                  calc (g_k : ℤ) * (s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ))
                      = s_r * ((g_k : ℤ) * (r' : ℤ)) * ((q / d_a : ℕ) : ℤ) := by ring
                    _ = s_r * ((r_nat : ℤ) * (d_a : ℤ)) * ((q / d_a : ℕ) : ℤ) := by rw [hgr]
                    _ = s_r * (r_nat : ℤ) * ((d_a : ℤ) * ((q / d_a : ℕ) : ℤ)) := by ring
                    _ = s_r * (r_nat : ℤ) * (q : ℤ) := by rw [hqd]
                rw [hL, hR, hdiff_eq]
              have hdvd_r' : (r' : ℤ) ∣ (((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ) :=
                ⟨s_r * ((q / d_a : ℕ) : ℤ), by linarith [hdiff_div]⟩
              have hqint_val : s_r * ((((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ)) / (r' : ℤ) =
                  ((q / d_a : ℕ) : ℤ) := by
                rw [hdiff_div, show s_r * (s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ)) = (r' : ℤ) * ((q / d_a : ℕ) : ℤ) by
                  linear_combination (r' : ℤ) * ((q / d_a : ℕ) : ℤ) * hsr_sq]
                exact Int.mul_ediv_cancel_left _ (by omega)
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1_in, Finset.mem_product.mpr ⟨hk2'_in, hv1_in⟩⟩,
                hcop_ug, hdvd_r', ?_, ?_⟩
              · dsimp only [fwd]
                rw [hqint_val, Int.cast_natCast]
                have hdq : (d_a : ℝ) * ((q / d_a : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hq'_eq.symm
                rw [hdq]; exact hq_m.2.2
              · dsimp only [fwd]
                rw [hqint_val, Int.toNat_natCast, show g_k * (u / g_u) * g_kv * ((v / g_v) / g_kv) = u * v by
                  calc _ = g_k * ((u / g_u) * g_kv * ((v / g_v) / g_kv)) := by ring
                    _ = u * v := huv_eq]
                exact (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hq_m.2.1) hf.2.2.1).symm
            · -- `bwd` maps `S_rhs` into `S_fib`.
              intro y hy
              rcases y with ⟨u₁, k₂', v₁⟩
              have hyf := Finset.mem_filter.mp hy
              have hu1_m := Finset.mem_filter.mp (Finset.mem_product.mp hyf.1).1
              have hk2'_m := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hyf.1).2).1
              have hv1_m := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hyf.1).2).2
              set q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
              have hwI : ((d_a : ℝ) * (q_int : ℝ)) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
                by_contra hn; exact hyf.2.2.2.1 (dispPhi_eq_zero_of_not_mem hn)
              have hqposZ : 0 < q_int := by
                have h1 : (1 / 2 : ℝ) * Q ≤ (d_a : ℝ) * (q_int : ℝ) := (le_div_iff₀ hQpos).mp hwI.1
                have h2 : (0 : ℝ) < (q_int : ℝ) := by
                  have : (0 : ℝ) < (d_a : ℝ) := Nat.cast_pos.mpr hd_pos
                  nlinarith
                exact_mod_cast h2
              set q' := q_int.toNat
              have hq'_cast : (q' : ℤ) = q_int := Int.toNat_of_nonneg hqposZ.le
              have hq'_pos : 1 ≤ q' := by omega
              set q := d_a * q'
              set u := g_u * u₁
              set v := g_v * g_kv * v₁
              set k₂ := g_k * k₂'
              have hq_in_Icc : q ∈ Finset.Icc 1 R_Q := by
                have hqR : (q : ℝ) = (d_a : ℝ) * (q_int : ℝ) := by
                  unfold q; push_cast; rw [show (q' : ℝ) = (q_int : ℝ) by exact_mod_cast hq'_cast]
                have hq_le : (q : ℝ) ≤ 3 * Q := by
                  have := (div_le_iff₀ hQpos).mp hwI.2; linarith
                exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hq'_pos, (Nat.le_floor hq_le).trans hRQ⟩
              have hq_disp : dispPhi ((q : ℝ) / Q) ≠ 0 := by
                have hqR : (q : ℝ) = (d_a : ℝ) * (q_int : ℝ) := by
                  unfold q; push_cast; rw [show (q' : ℝ) = (q_int : ℝ) by exact_mod_cast hq'_cast]
                rw [hqR]; exact hyf.2.2.2.1
              have huv_eq : u * v = g_k * u₁ * g_kv * v₁ := by
                unfold u v; rw [← hgu_gv]; ring
              have hdiff_int : ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ) = s_r * (r' : ℤ) * (q' : ℤ) := by
                have h1 : (r' : ℤ) * q_int = s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) :=
                  Int.mul_ediv_cancel' (dvd_mul_of_dvd_right hyf.2.2.1 s_r)
                rw [hq'_cast]
                calc ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)
                    = s_r * (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ))) := by
                      linear_combination -(((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) * hsr_sq
                  _ = s_r * ((r' : ℤ) * q_int) := by rw [← h1]
                  _ = s_r * (r' : ℤ) * q_int := by ring
              have hdiff_uv : (u * v : ℤ) - (k₂ : ℤ) = s_r * (r_nat : ℤ) * (q : ℤ) := by
                have hgr : (g_k : ℤ) * (r' : ℤ) = (r_nat : ℤ) * (d_a : ℤ) := by exact_mod_cast hgk_r'
                calc (u * v : ℤ) - (k₂ : ℤ)
                    = (g_k : ℤ) * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) := by
                      rw [← Nat.cast_mul, huv_eq]; unfold k₂; push_cast; ring
                  _ = (g_k : ℤ) * (s_r * (r' : ℤ) * (q' : ℤ)) := by rw [hdiff_int]
                  _ = s_r * ((g_k : ℤ) * (r' : ℤ)) * (q' : ℤ) := by ring
                  _ = s_r * ((r_nat : ℤ) * (d_a : ℤ)) * (q' : ℤ) := by rw [hgr]
                  _ = s_r * (r_nat : ℤ) * (q : ℤ) := by unfold q; push_cast; ring
              have hne : k₂ ≠ u * v := by
                intro heq
                have huvZ : ((u * v : ℕ) : ℤ) = (u : ℤ) * (v : ℤ) := Nat.cast_mul u v
                have h0 : s_r * (r_nat : ℤ) * (q : ℤ) = 0 := by rw [← hdiff_uv, ← huvZ, heq, sub_self]
                have hsr_ne : s_r ≠ 0 := by rcases hsr_pm with rfl | rfl <;> omega
                have hq_pos : 1 ≤ q := Nat.mul_pos hd_pos hq'_pos
                rcases mul_eq_zero.mp h0 with h1 | h2
                · rcases mul_eq_zero.mp h1 with h3 | h4
                  · exact hsr_ne h3
                  · omega
                · omega
              have hda_cop_uv : d_a.Coprime (u * v) := by
                rw [huv_eq]
                have hda_v1 : d_a.Coprime v₁ := (Nat.Coprime.coprime_dvd_right (dvd_mul_left d_a r_nat) hv1_m.2.2.2.1).symm
                exact ((hvalid.2.2.1.mul_right hu1_m.2.2.2).mul_right hvalid.2.2.2.1).mul_right hda_v1
              have hcop_uv_q : (u * v).Coprime q := by
                unfold q; rw [Nat.coprime_mul_iff_right]
                exact ⟨hda_cop_uv.symm, huv_eq ▸ hyf.2.2.2.2.symm⟩
              have hcong : ((u * v : ℕ) : ZMod q) = (k₂ : ZMod q) := by
                rw [← sub_eq_zero, ← Int.cast_natCast (u * v), ← Int.cast_natCast k₂, ← Int.cast_sub,
                  ZMod.intCast_zmod_eq_zero_iff_dvd]
                exact ⟨s_r * (r_nat : ℤ), by rw [Nat.cast_mul, hdiff_uv]; ring⟩
              have hgood : (q, u, v, k₂) ∈ GoodLHS :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq_in_Icc, dvd_mul_right d_a q', hq_disp⟩,
                  Finset.mem_product.mpr ⟨hu1_m.2.1, Finset.mem_product.mpr ⟨hv1_m.2.1, hk2'_m.2.1⟩⟩⟩,
                  hne, hcop_uv_q, hcong⟩
              -- Verify `v₁.Coprime k₂'` so `(u * v).gcd k₂ = g_k`!
              have hv1_cop_k2' : v₁.Coprime k₂' := by
                refine Nat.coprime_of_dvd fun p hp hpdv hpdk => ?_
                have hp_diff : (p : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ) :=
                  dvd_sub (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpdv _))
                    (Int.natCast_dvd_natCast.mpr hpdk)
                rw [hdiff_int] at hp_diff
                have hp_rq : p ∣ r' * q' := by
                  have h1 : (p : ℤ) ∣ (r' * q' : ℕ) := by
                    have hmul := dvd_mul_of_dvd_right hp_diff s_r
                    have hrew : s_r * (s_r * (r' : ℤ) * (q' : ℤ)) = ((r' * q' : ℕ) : ℤ) := by
                      push_cast; linear_combination (r' : ℤ) * (q' : ℤ) * hsr_sq
                    rwa [hrew] at hmul
                  exact Int.natCast_dvd_natCast.mp h1
                rcases hp.dvd_mul.mp hp_rq with hpr' | hpq'
                · have hpr_eff : p ∣ r_eff := dvd_trans hpr' (hgk_r' ▸ dvd_mul_left r' g_k)
                  exact hp.not_dvd_one (hv1_m.2.2.2.1 ▸ Nat.dvd_gcd hpdv hpr_eff)
                · have hpu : p ∣ g_k * u₁ * g_kv * v₁ := dvd_mul_of_dvd_right hpdv _
                  exact hp.not_dvd_one (hyf.2.2.2.2 ▸ Nat.dvd_gcd hpq' hpu)
              have hgcd_uv_k2 : (u * v).gcd k₂ = g_k := by
                rw [huv_eq, show g_k * u₁ * g_kv * v₁ = g_k * (u₁ * g_kv * v₁) by ring]
                unfold k₂
                rw [Nat.gcd_mul_left, (hyf.2.1.mul_left hv1_cop_k2').gcd_eq_one, mul_one]
              have hgcd_gk_u : g_k.gcd u = g_u := by
                unfold u; conv_lhs => rw [← hgu_gv]
                rw [Nat.gcd_mul_left, hu1_m.2.2.1.symm.gcd_eq_one, mul_one]
              have hsr_back : (if k₂ < u * v then (1 : ℤ) else -1) = s_r := by
                have hq_pos : 1 ≤ q := Nat.mul_pos hd_pos hq'_pos
                have huvZ : ((u * v : ℕ) : ℤ) = (u : ℤ) * (v : ℤ) := Nat.cast_mul u v
                have hduv : ((u * v : ℕ) : ℤ) - (k₂ : ℤ) = s_r * (r_nat : ℤ) * (q : ℤ) := by rw [huvZ]; exact hdiff_uv
                rcases hsr_pm with rfl | rfl
                · rw [ite_eq_left (by nlinarith : k₂ < u * v)]
                · rw [ite_eq_right (by nlinarith : ¬ k₂ < u * v)]
              have hrnat_back : ((u * v : ℤ) - (k₂ : ℤ)).natAbs / q = r_nat := by
                have hq_pos : 1 ≤ q := Nat.mul_pos hd_pos hq'_pos
                have habs : ((u * v : ℤ) - (k₂ : ℤ)).natAbs = r_nat * q := by
                  rw [hdiff_uv, Int.natAbs_mul, Int.natAbs_mul,
                    show s_r.natAbs = 1 by rcases hsr_pm with rfl | rfl <;> rfl,
                    one_mul, Int.natAbs_natCast, Int.natAbs_natCast]
                rw [habs, Nat.mul_div_cancel _ hq_pos]
              have hv_div : v / g_v = g_kv * v₁ := by
                unfold v; rw [mul_assoc, Nat.mul_div_cancel_left _ hgv_pos]
              have hv_div2 : (v / g_v) / g_kv = v₁ := by
                rw [hv_div, Nat.mul_div_cancel_left _ hgkv_pos]
              have hk2_div : k₂ / g_k = k₂' := Nat.mul_div_cancel_left _ hgk_pos
              have hbk_back : (if ((k₂ / g_k : ℕ) : ℝ) < 2 * (K / (g_k : ℝ)) then (0 : ℕ) else 1) = b_k := by
                rw [hk2_div]
                rcases hbk_01 with rfl | rfl
                · have hlt := hk2'_m.2.2; rw [ite_eq_left rfl] at hlt; rw [ite_eq_left hlt]
                · have hge := hk2'_m.2.2; rw [ite_eq_right (by decide)] at hge; rw [ite_eq_right (not_lt_of_ge hge)]
              refine Finset.mem_filter.mpr ⟨hgood, ?_⟩
              dsimp only [bwd, key]
              have hkey_eq :
                  ((if k₂ < u * v then (1 : ℤ) else -1),
                   ((u * v : ℤ) - (k₂ : ℤ)).natAbs / q,
                   (u * v).gcd k₂,
                   ((u * v).gcd k₂).gcd u,
                   rSmoothPart ((((u * v : ℤ) - (k₂ : ℤ)).natAbs / q) * d_a) (v / (((u * v).gcd k₂) / (((u * v).gcd k₂).gcd u))),
                   ((v / (((u * v).gcd k₂) / (((u * v).gcd k₂).gcd u))) /
                     rSmoothPart ((((u * v : ℤ) - (k₂ : ℤ)).natAbs / q) * d_a) (v / (((u * v).gcd k₂) / (((u * v).gcd k₂).gcd u)))) %
                     ((((u * v : ℤ) - (k₂ : ℤ)).natAbs / q) * d_a),
                   if ((k₂ / ((u * v).gcd k₂) : ℕ) : ℝ) < 2 * (K / (((u * v).gcd k₂ : ℕ) : ℝ)) then 0 else 1) =
                  (s_r, r_nat, g_k, g_u, g_kv, v_0, b_k) := by
                have hgv_def : g_k / g_u = g_v := rfl
                have hreff_def : r_nat * d_a = r_eff := rfl
                rw [hsr_back, hrnat_back, hgcd_uv_k2, hgcd_gk_u, hgv_def, hreff_def,
                  hv_div, hv1_m.2.2.1, Nat.mul_div_cancel_left _ hgkv_pos, hv1_m.2.2.2.2, hbk_back]
              exact hkey_eq
            · -- `bwd (fwd x) = x` on `S_fib`.
              intro x hx
              rcases x with ⟨q, u, v, k₂⟩
              have hxg := (Finset.mem_filter.mp hx).1
              have hxk := (Finset.mem_filter.mp hx).2
              have hf := Finset.mem_filter.mp hxg
              have hq_m := Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1
              dsimp only [key] at hxk
              have he1 := Prod.mk.inj hxk; have he2 := Prod.mk.inj he1.2
              have he3 := Prod.mk.inj he2.2; have he4 := Prod.mk.inj he3.2
              have he5 := Prod.mk.inj he4.2
              have hsr_eq : (if k₂ < u * v then (1 : ℤ) else -1) = s_r := he1.1
              have hrnat_eq : ((u * v : ℤ) - (k₂ : ℤ)).natAbs / q = r_nat := he2.1
              have hgk_eq : (u * v).gcd k₂ = g_k := he3.1
              have hgu_eq : g_k.gcd u = g_u := by rw [← hgk_eq]; exact he4.1
              have hgkv_eq : rSmoothPart r_eff (v / g_v) = g_kv := by
                simpa only [hrnat_eq, hgk_eq, hgu_eq, r_eff, g_v] using he5.1
              have hgk_dvd_uv : g_k ∣ u * v := hgk_eq ▸ Nat.gcd_dvd_left _ _
              have hgk_dvd_k2 : g_k ∣ k₂ := hgk_eq ▸ Nat.gcd_dvd_right _ _
              have hgu_dvd_u : g_u ∣ u := hgu_eq ▸ Nat.gcd_dvd_right _ _
              have hcop_gv_u1 : g_v.Coprime (u / g_u) := by
                have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left u (by omega : 0 < g_k))
                rwa [hgu_eq] at this
              have hgv_dvd_v : g_v ∣ v := by
                have hd : g_u * g_v ∣ (g_u * (u / g_u)) * v := by
                  rw [hgu_gv, Nat.mul_div_cancel' hgu_dvd_u]; exact hgk_dvd_uv
                exact hcop_gv_u1.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hgu_pos).mp (by rwa [mul_assoc] at hd))
              have hgkv_dvd_vdiv : g_kv ∣ v / g_v := hgkv_eq ▸ rSmoothPart_dvd _ _
              have hgkv_dvd_v : g_v * g_kv ∣ v := by
                have := Nat.mul_dvd_mul_left g_v hgkv_dvd_vdiv
                rwa [Nat.mul_div_cancel' hgv_dvd_v] at this
              have hu_eq : g_u * (u / g_u) = u := Nat.mul_div_cancel' hgu_dvd_u
              have hk2_eq : g_k * (k₂ / g_k) = k₂ := Nat.mul_div_cancel' hgk_dvd_k2
              have hv_eq : g_v * g_kv * ((v / g_v) / g_kv) = v := by
                rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hgkv_dvd_v]
              have huv_eq : g_k * ((u / g_u) * g_kv * ((v / g_v) / g_kv)) = u * v := by
                calc _ = (g_u * (u / g_u)) * (g_v * g_kv * ((v / g_v) / g_kv)) := by rw [← hgu_gv]; ring
                  _ = u * v := by rw [hu_eq, hv_eq]
              have hq_dvd_diff : q ∣ ((u * v : ℤ) - (k₂ : ℤ)).natAbs := by
                rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast; rw [← Nat.cast_mul]; exact sub_eq_zero.mpr hf.2.2.2
              have hdiff_eq : ((u * v : ℤ) - (k₂ : ℤ)) = s_r * (r_nat : ℤ) * (q : ℤ) := by
                have huvZ : ((u * v : ℕ) : ℤ) = (u : ℤ) * (v : ℤ) := Nat.cast_mul u v
                have habs_eq : (((u * v : ℤ) - (k₂ : ℤ)).natAbs : ℤ) = (r_nat : ℤ) * (q : ℤ) := by
                  exact_mod_cast (show ((u * v : ℤ) - (k₂ : ℤ)).natAbs = r_nat * q by
                    rw [← hrnat_eq, mul_comm _ q, Nat.mul_div_cancel' hq_dvd_diff])
                by_cases hlt : k₂ < u * v
                · have hs1 : s_r = 1 := by rw [← hsr_eq, ite_eq_left hlt]
                  rw [hs1, one_mul, ← habs_eq, ← huvZ, Int.natAbs_of_nonneg (by omega)]
                · have hsm1 : s_r = -1 := by rw [← hsr_eq, ite_eq_right hlt]
                  have hne_uv : k₂ ≠ u * v := hf.2.1
                  have hgt : u * v < k₂ := by omega
                  rw [hsm1, ← huvZ]; rw [← huvZ] at habs_eq
                  have hneg : ((u * v : ℕ) : ℤ) - (k₂ : ℤ) = -((((u * v : ℕ) : ℤ) - (k₂ : ℤ)).natAbs : ℤ) := by omega
                  rw [hneg, habs_eq]; ring
              have hq'_eq : q = d_a * (q / d_a) := (Nat.mul_div_cancel' hq_m.2.1).symm
              have hdiff_div : (((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ) =
                  s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ) := by
                apply Int.eq_of_mul_eq_mul_left (show (g_k : ℤ) ≠ 0 by omega)
                have hL : (g_k : ℤ) * ((((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ)) =
                    (u * v : ℤ) - (k₂ : ℤ) := by
                  have h1 : (g_k : ℤ) * (((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) = (u * v : ℤ) := by
                    exact_mod_cast huv_eq
                  have h2 : (g_k : ℤ) * ((k₂ / g_k : ℕ) : ℤ) = (k₂ : ℤ) := by exact_mod_cast hk2_eq
                  linear_combination h1 - h2
                have hR : (g_k : ℤ) * (s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ)) = s_r * (r_nat : ℤ) * (q : ℤ) := by
                  have hgr : (g_k : ℤ) * (r' : ℤ) = (r_nat : ℤ) * (d_a : ℤ) := by exact_mod_cast hgk_r'
                  have hqd : (d_a : ℤ) * ((q / d_a : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hq'_eq.symm
                  calc _ = s_r * ((g_k : ℤ) * (r' : ℤ)) * ((q / d_a : ℕ) : ℤ) := by ring
                    _ = s_r * ((r_nat : ℤ) * (d_a : ℤ)) * ((q / d_a : ℕ) : ℤ) := by rw [hgr]
                    _ = s_r * (r_nat : ℤ) * ((d_a : ℤ) * ((q / d_a : ℕ) : ℤ)) := by ring
                    _ = _ := by rw [hqd]
                rw [hL, hR, hdiff_eq]
              have hqint_val : s_r * ((((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ)) / (r' : ℤ) =
                  ((q / d_a : ℕ) : ℤ) := by
                rw [hdiff_div, show s_r * (s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ)) = (r' : ℤ) * ((q / d_a : ℕ) : ℤ) by
                  linear_combination (r' : ℤ) * ((q / d_a : ℕ) : ℤ) * hsr_sq]
                exact Int.mul_ediv_cancel_left _ (by omega)
              dsimp only [bwd, fwd]
              rw [hqint_val, Int.toNat_natCast, ← hq'_eq, hu_eq, hv_eq, hk2_eq]
            · -- `fwd (bwd y) = y` on `S_rhs`.
              intro y _
              rcases y with ⟨u₁, k₂', v₁⟩
              dsimp only [fwd, bwd]
              rw [Nat.mul_div_cancel_left _ hgu_pos, Nat.mul_div_cancel_left _ hgk_pos,
                mul_assoc g_v g_kv v₁, Nat.mul_div_cancel_left _ hgv_pos, Nat.mul_div_cancel_left _ hgkv_pos]
            · -- Summand equality for `x ∈ S_fib`!
              intro x hx
              rcases x with ⟨q, u, v, k₂⟩
              have hxg := (Finset.mem_filter.mp hx).1
              have hxk := (Finset.mem_filter.mp hx).2
              have hf := Finset.mem_filter.mp hxg
              have hq_m := Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1
              have hu_m := (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).1
              have hv_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).2).1
              dsimp only [key] at hxk
              have he1 := Prod.mk.inj hxk; have he2 := Prod.mk.inj he1.2
              have he3 := Prod.mk.inj he2.2; have he4 := Prod.mk.inj he3.2
              have he5 := Prod.mk.inj he4.2
              have hsr_eq : (if k₂ < u * v then (1 : ℤ) else -1) = s_r := he1.1
              have hrnat_eq : ((u * v : ℤ) - (k₂ : ℤ)).natAbs / q = r_nat := he2.1
              have hgk_eq : (u * v).gcd k₂ = g_k := he3.1
              have hgu_eq : g_k.gcd u = g_u := by rw [← hgk_eq]; exact he4.1
              have hgkv_eq : rSmoothPart r_eff (v / g_v) = g_kv := by
                simpa only [hrnat_eq, hgk_eq, hgu_eq, r_eff, g_v] using he5.1
              have hgk_dvd_uv : g_k ∣ u * v := hgk_eq ▸ Nat.gcd_dvd_left _ _
              have hgk_dvd_k2 : g_k ∣ k₂ := hgk_eq ▸ Nat.gcd_dvd_right _ _
              have hgu_dvd_u : g_u ∣ u := hgu_eq ▸ Nat.gcd_dvd_right _ _
              have hcop_gv_u1 : g_v.Coprime (u / g_u) := by
                have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left u (by omega : 0 < g_k))
                rwa [hgu_eq] at this
              have hgv_dvd_v : g_v ∣ v := by
                have hd : g_u * g_v ∣ (g_u * (u / g_u)) * v := by
                  rw [hgu_gv, Nat.mul_div_cancel' hgu_dvd_u]; exact hgk_dvd_uv
                exact hcop_gv_u1.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hgu_pos).mp (by rwa [mul_assoc] at hd))
              have hgkv_dvd_vdiv : g_kv ∣ v / g_v := hgkv_eq ▸ rSmoothPart_dvd _ _
              have hgkv_dvd_v : g_v * g_kv ∣ v := by
                have := Nat.mul_dvd_mul_left g_v hgkv_dvd_vdiv
                rwa [Nat.mul_div_cancel' hgv_dvd_v] at this
              have hu_eq : g_u * (u / g_u) = u := Nat.mul_div_cancel' hgu_dvd_u
              have hk2_eq : g_k * (k₂ / g_k) = k₂ := Nat.mul_div_cancel' hgk_dvd_k2
              have hv_eq : g_v * g_kv * ((v / g_v) / g_kv) = v := by
                rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hgkv_dvd_v]
              have huv_eq : g_k * (u / g_u) * g_kv * ((v / g_v) / g_kv) = u * v := by
                calc _ = (g_u * (u / g_u)) * (g_v * g_kv * ((v / g_v) / g_kv)) := by rw [← hgu_gv]; ring
                  _ = u * v := by rw [hu_eq, hv_eq]
              have hq_dvd_diff : q ∣ ((u * v : ℤ) - (k₂ : ℤ)).natAbs := by
                rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast; rw [← Nat.cast_mul]; exact sub_eq_zero.mpr hf.2.2.2
              have hdiff_eq : ((u * v : ℤ) - (k₂ : ℤ)) = s_r * (r_nat : ℤ) * (q : ℤ) := by
                have huvZ : ((u * v : ℕ) : ℤ) = (u : ℤ) * (v : ℤ) := Nat.cast_mul u v
                have habs_eq : (((u * v : ℤ) - (k₂ : ℤ)).natAbs : ℤ) = (r_nat : ℤ) * (q : ℤ) := by
                  exact_mod_cast (show ((u * v : ℤ) - (k₂ : ℤ)).natAbs = r_nat * q by
                    rw [← hrnat_eq, mul_comm _ q, Nat.mul_div_cancel' hq_dvd_diff])
                by_cases hlt : k₂ < u * v
                · have hs1 : s_r = 1 := by rw [← hsr_eq, ite_eq_left hlt]
                  rw [hs1, one_mul, ← habs_eq, ← huvZ, Int.natAbs_of_nonneg (by omega)]
                · have hsm1 : s_r = -1 := by rw [← hsr_eq, ite_eq_right hlt]
                  have hne_uv : k₂ ≠ u * v := hf.2.1
                  have hgt : u * v < k₂ := by omega
                  rw [hsm1, ← huvZ]; rw [← huvZ] at habs_eq
                  have hneg : ((u * v : ℕ) : ℤ) - (k₂ : ℤ) = -((((u * v : ℕ) : ℤ) - (k₂ : ℤ)).natAbs : ℤ) := by omega
                  rw [hneg, habs_eq]; ring
              have hq'_eq : q = d_a * (q / d_a) := (Nat.mul_div_cancel' hq_m.2.1).symm
              have hdiff_div : (((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ) =
                  s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ) := by
                apply Int.eq_of_mul_eq_mul_left (show (g_k : ℤ) ≠ 0 by omega)
                have hL : (g_k : ℤ) * ((((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ)) =
                    (u * v : ℤ) - (k₂ : ℤ) := by
                  have h1 : (g_k : ℤ) * (((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) = (u * v : ℤ) := by
                    exact_mod_cast (show g_k * ((u / g_u) * g_kv * ((v / g_v) / g_kv)) = u * v by linarith [huv_eq])
                  have h2 : (g_k : ℤ) * ((k₂ / g_k : ℕ) : ℤ) = (k₂ : ℤ) := by exact_mod_cast hk2_eq
                  linear_combination h1 - h2
                have hR : (g_k : ℤ) * (s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ)) = s_r * (r_nat : ℤ) * (q : ℤ) := by
                  have hgr : (g_k : ℤ) * (r' : ℤ) = (r_nat : ℤ) * (d_a : ℤ) := by exact_mod_cast hgk_r'
                  have hqd : (d_a : ℤ) * ((q / d_a : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hq'_eq.symm
                  calc _ = s_r * ((g_k : ℤ) * (r' : ℤ)) * ((q / d_a : ℕ) : ℤ) := by ring
                    _ = s_r * ((r_nat : ℤ) * (d_a : ℤ)) * ((q / d_a : ℕ) : ℤ) := by rw [hgr]
                    _ = s_r * (r_nat : ℤ) * ((d_a : ℤ) * ((q / d_a : ℕ) : ℤ)) := by ring
                    _ = _ := by rw [hqd]
                rw [hL, hR, hdiff_eq]
              have hqint_val : s_r * ((((u / g_u) * g_kv * ((v / g_v) / g_kv) : ℕ) : ℤ) - ((k₂ / g_k : ℕ) : ℤ)) / (r' : ℤ) =
                  ((q / d_a : ℕ) : ℤ) := by
                rw [hdiff_div, show s_r * (s_r * (r' : ℤ) * ((q / d_a : ℕ) : ℤ)) = (r' : ℤ) * ((q / d_a : ℕ) : ℤ) by
                  linear_combination (r' : ℤ) * ((q / d_a : ℕ) : ℤ) * hsr_sq]
                exact Int.mul_ediv_cancel_left _ (by omega)
              have hdqR : (d_a : ℝ) * (((q / d_a : ℕ) : ℤ) : ℝ) = (q : ℝ) := by
                push_cast; exact_mod_cast hq'_eq.symm
              have huv_pos : 1 ≤ u * v := by
                have hu1 : 1 ≤ u := by exact_mod_cast (show (0 : ℝ) < (u : ℝ) by linarith [(hUbox u hu_m).2.1])
                have hv1 : 1 ≤ v := by exact_mod_cast (show (0 : ℝ) < (v : ℝ) by linarith [(hVbox v hv_m).2.1])
                exact Nat.mul_pos hu1 hv1
              dsimp only [fwd, innerH]
              rw [hqint_val, hdqR, hu_eq, hv_eq, hk2_eq, huv_eq]
              congr 1
              refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [invPhaseZ_natCast huv_pos]
          rw [hfiber_eq]
          -- Apply `norm_stage2_slice_le`!
          have hU1_p : ∀ u₁ ∈ U₁set, U / (g_u : ℝ) ≤ (u₁ : ℝ) ∧ (u₁ : ℝ) ≤ 2 * (U / (g_u : ℝ)) := fun u₁ hu₁ => by
            have hu_p := hUbox _ (Finset.mem_filter.mp hu₁).2.1
            have hguR : (0 : ℝ) < (g_u : ℝ) := Nat.cast_pos.mpr hgu_pos
            exact ⟨(div_le_iff₀ hguR).mpr (by have := hu_p.2.1; push_cast at this; linarith),
              by rw [mul_div_assoc', le_div_iff₀ hguR]; have := hu_p.2.2.1; push_cast at this; linarith⟩
          have hK2_p : ∀ k₂' ∈ K₂set, (U * V / (g_k : ℝ)) * (2 : ℝ) ^ b_k ≤ (k₂' : ℝ) ∧
              (k₂' : ℝ) ≤ 2 * ((U * V / (g_k : ℝ)) * (2 : ℝ) ^ b_k) := fun k₂' hk₂' => by
            have hf := Finset.mem_filter.mp hk₂'
            have hk_p := hKset _ hf.2.1
            have hgkR : (0 : ℝ) < (g_k : ℝ) := Nat.cast_pos.mpr hgk_pos
            have h1 : K / (g_k : ℝ) ≤ (k₂' : ℝ) :=
              (div_le_iff₀ hgkR).mpr (by have := hk_p.2.1; push_cast at this; linarith)
            have h2 : (k₂' : ℝ) ≤ 4 * (K / (g_k : ℝ)) := by
              have := hk_p.2.2.1; push_cast at this
              have hle : (k₂' : ℝ) * (g_k : ℝ) ≤ 4 * K := by linarith
              calc (k₂' : ℝ) ≤ (4 * K) / (g_k : ℝ) := (le_div_iff₀ hgkR).mpr hle
                _ = 4 * (K / (g_k : ℝ)) := by ring
            have hcond := hf.2.2
            rcases hbk_01 with rfl | rfl
            · rw [ite_eq_left rfl] at hcond
              simp only [pow_zero, mul_one]; exact ⟨h1, hcond.le⟩
            · rw [ite_eq_right (by decide)] at hcond
              simp only [pow_one]
              exact ⟨by linarith, by linarith⟩
          have hγ_bd : ∀ u₁ ∈ U₁set, ∀ k₂' ∈ K₂set, ‖γ u₁ k₂'‖ ≤ 1 := fun u₁ hu₁ k₂' hk₂' => by
            dsimp only [γ]
            split_ifs
            · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
              have h1 := (hUbox _ (Finset.mem_filter.mp hu₁).2.1).2.2.2
              have h2 := (hKset _ (Finset.mem_filter.mp hk₂').2.1).2.2.2
              exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            · rw [norm_zero]; exact zero_le_one
          have hV1_p : ∀ v₁ ∈ V₁set, V / (((g_k / g_u) * g_kv : ℕ) : ℝ) ≤ (v₁ : ℝ) ∧
              (v₁ : ℝ) ≤ 2 * (V / (((g_k / g_u) * g_kv : ℕ) : ℝ)) ∧
              |α_V ((g_k / g_u) * g_kv * v₁)| ≤ 1 := fun v₁ hv₁ => by
            have hp := stage2V1Set_props hgv_pos hgkv_pos hVpos
              (fun v hv => ⟨(hVbox v hv).1, (hVbox v hv).2.1, (hVbox v hv).2.2.1⟩) v₁ hv₁
            exact ⟨hp.2.2.2.1, hp.2.2.2.2, (hVbox _ (Finset.mem_filter.mp hv₁).2.1).2.2.2.2⟩
          have hsq := hE_bd d_a hd_a s_r hsr_m r_nat hrnat_m g_k hgk_m g_u hgu_m g_kv hgkv_m
            v_0 hv0_m b_k hbk_m s_h hs_h j_B hj_B hvalid
          exact norm_stage2_slice_le hd_pos hr_nat_pos hgk_pos hgk_dvd hgu_pos hgu_dvd hgkv_pos
            hsr_pm hsh_pm hQ1 hMpos hUpos hVpos hB1 hC3d (hE_nn _ _ _ _ _ _ _ _ _ _) h3d
            hbk_01 hU1_p hK2_p hγ_bd hV1_p hsq
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, norm_zero]
          have : 0 ≤ E_sq d_a s_r r_nat g_k g_u g_kv v_0 b_k s_h j_B := hE_nn _ _ _ _ _ _ _ _ _ _
          positivity
      -- Sum `hfiber_bd` over `p ∈ ParamSpace` and unwind `ParamSpace` into the 7 nested sums.
      have hbiU : ∀ {ι β : Type} [DecidableEq β] (s : Finset ι) (t : ι → Finset β) (f : β → ℝ),
          (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
        intro ι β _ s t f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
          have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
          linarith
      let G : ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun p =>
        4 * C_3d * (1 + K / Q) ^ 2 *
          Real.sqrt ((U / (p.2.2.2.1 : ℝ)) * (K / (p.2.2.1 : ℝ))) *
          Real.sqrt (E_sq d_a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 s_h j_B)
      have hG_nn : ∀ p, 0 ≤ G p := fun p => by
        dsimp only [G]
        have : 0 ≤ E_sq d_a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 s_h j_B :=
          hE_nn _ _ _ _ _ _ _ _ _ _
        positivity
      refine (Finset.sum_le_sum hfiber_bd).trans ?_
      change ∑ p ∈ ParamSpace, G p ≤ _
      dsimp only [ParamSpace]
      refine (hbiU _ _ G hG_nn).trans (Finset.sum_le_sum fun s_r _ =>
        (hbiU _ _ G hG_nn).trans (Finset.sum_le_sum fun r_nat _ =>
          (hbiU _ _ G hG_nn).trans (Finset.sum_le_sum fun g_k _ =>
            (hbiU _ _ G hG_nn).trans (Finset.sum_le_sum fun g_u _ =>
              (hbiU _ _ G hG_nn).trans (Finset.sum_le_sum fun g_kv _ =>
                (hbiU _ _ G hG_nn).trans (Finset.sum_le_sum fun v_0 _ => ?_))))))
      rw [Finset.sum_image (fun b1 _ b2 _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
        (Prod.mk.inj (Prod.mk.inj h).2).2).2).2).2).2)]

end MaynardPascadi.Part2DispStage2A
end
