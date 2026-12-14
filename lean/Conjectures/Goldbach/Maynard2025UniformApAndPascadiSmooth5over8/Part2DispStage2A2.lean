import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2A1

/-!
`Part2DispStage2A2`: Single-slice 3D Mellin–Fourier separation + Stage-2 Cauchy–Schwarz
(`norm_stage2_slice_le`).
-/

noncomputable section

namespace MaynardPascadi.Part2DispStage2A

open Finset Filter MeasureTheory Set
open scoped BigOperators FourierTransform SchwartzMap Real Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2Stage2Smooth

private theorem integrable_finsetSum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x : ℝ => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrew : (fun x : ℝ => ∑ i ∈ Finset.cons a s ha, f i x) = fun x : ℝ => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_cons ha
    rw [hrew]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

set_option maxHeartbeats 600000 in
/-- Core Stage-2A single-slice separation + Cauchy–Schwarz lemma:
bounds the norm of a single separated slice sum by `4 * C_3d * (1 + K / Q)^2 * √(U_eff * (K / g_k)) * √E_sq`. -/
theorem norm_stage2_slice_le
    {d_a r_nat g_k g_u g_kv : ℕ} {s_r s_h a' : ℤ}
    {Q M U V B C_3d E_sq : ℝ} {U₁set K₂set V₁set : Finset ℕ}
    {γ : ℕ → ℕ → ℂ} {α_V : ℕ → ℝ}
    (hd_pos : 1 ≤ d_a) (hr_nat : 1 ≤ r_nat) (hgk_pos : 1 ≤ g_k) (hgk_dvd : g_k ∣ r_nat)
    (hgu_pos : 1 ≤ g_u) (hgu_dvd : g_u ∣ g_k) (hgkv_pos : 1 ≤ g_kv)
    (hsr : s_r = 1 ∨ s_r = -1) (_hsh : s_h = 1 ∨ s_h = -1)
    (hQ : 1 ≤ Q) (hM : 0 < M) (hU : 0 < U) (hV : 0 < V) (hB : 1 ≤ B) (hC3d : 0 < C_3d) (_hEnn : 0 ≤ E_sq)
    (h3d : ∀ y₀ Λ : ℝ,
      Integrable (fun ξ : ℝ => (1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
        ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
          ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) ∧
      (∀ ξ : ℝ, Integrable (fun t : ℝ => ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
        ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖)) ∧
      (∀ t : ℝ, Integrable (fun η : ℝ => ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖)) ∧
      (∫ ξ : ℝ, (1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
        ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
          ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) ≤ C_3d * (1 + |Λ|) ^ 2)
    {b_k : ℕ} (hbk : b_k = 0 ∨ b_k = 1)
    (hU₁ : ∀ u₁ ∈ U₁set, U / (g_u : ℝ) ≤ (u₁ : ℝ) ∧ (u₁ : ℝ) ≤ 2 * (U / (g_u : ℝ)))
    (hK₂ : ∀ k₂' ∈ K₂set, (U * V / (g_k : ℝ)) * (2 : ℝ) ^ b_k ≤ (k₂' : ℝ) ∧
        (k₂' : ℝ) ≤ 2 * ((U * V / (g_k : ℝ)) * (2 : ℝ) ^ b_k))
    (hγ : ∀ u₁ ∈ U₁set, ∀ k₂' ∈ K₂set, ‖γ u₁ k₂'‖ ≤ 1)
    (hV₁ : ∀ v₁ ∈ V₁set, V / (((g_k / g_u) * g_kv : ℕ) : ℝ) ≤ (v₁ : ℝ) ∧
        (v₁ : ℝ) ≤ 2 * (V / (((g_k / g_u) * g_kv : ℕ) : ℝ)) ∧ |α_V ((g_k / g_u) * g_kv * v₁)| ≤ 1)
    (hsq_bd : ∀ (ξ : ℝ) (c_V : ℕ → ℂ), (∀ v ∈ V₁set, ‖c_V v‖ ≤ 1) →
      stage2SquaredSum s_r ((r_nat * d_a) / g_k) g_k g_kv a' s_h B ξ
        (U / (g_u : ℝ)) ((U * V / (g_k : ℝ)) * (2 : ℝ) ^ b_k) V₁set c_V ≤ (1 + |ξ|) ^ 8 * E_sq) :
    let r' := (r_nat * d_a) / g_k
    let g_v := g_k / g_u
    ‖∑ u₁ ∈ U₁set, ∑ k₂' ∈ K₂set,
        γ u₁ k₂' *
        ∑ v₁ ∈ V₁set,
          if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
            let q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
            let w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
            (((dispPhi w_q / w_q : ℝ) : ℂ)) * (α_V (g_v * g_kv * v₁) : ℂ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) *
                  invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * a' * (h₁ : ℤ))
          else 0‖ ≤
      4 * C_3d * (1 + U * V / Q) ^ 2 *
        Real.sqrt ((U / (g_u : ℝ)) * (U * V / (g_k : ℝ))) * Real.sqrt E_sq := by
  intro r' g_v
  have hQpos : 0 < Q := by linarith
  have hBpos : 0 < B := by linarith
  have hgv_pos : 1 ≤ g_v := Nat.div_pos (Nat.le_of_dvd hgk_pos hgu_dvd) hgu_pos
  have hgu_gv : g_u * g_v = g_k := Nat.mul_div_cancel' hgu_dvd
  have hgk_dvd_reff : g_k ∣ r_nat * d_a := dvd_mul_of_dvd_left hgk_dvd d_a
  have hr'_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hr_nat hd_pos) hgk_dvd_reff) hgk_pos
  have hgk_r' : g_k * r' = r_nat * d_a := Nat.mul_div_cancel' hgk_dvd_reff
  set U_eff : ℝ := U / (g_u : ℝ)
  set V_eff : ℝ := V / ((g_v * g_kv : ℕ) : ℝ)
  set K_eff : ℝ := U * V / (g_k : ℝ)
  set K_j : ℝ := K_eff * (2 : ℝ) ^ b_k
  have hUeff_pos : 0 < U_eff := div_pos hU (Nat.cast_pos.mpr hgu_pos)
  have hVeff_pos : 0 < V_eff := div_pos hV (Nat.cast_pos.mpr (Nat.mul_pos hgv_pos hgkv_pos))
  have hKeff_pos : 0 < K_eff := div_pos (mul_pos hU hV) (Nat.cast_pos.mpr hgk_pos)
  have hKj_pos : 0 < K_j := mul_pos hKeff_pos (by positivity)
  set y₀ : ℝ := 4 * (s_h : ℝ) * B * M / Q
  set Λ : ℝ := (s_r : ℝ) * (U * V) / ((r_nat : ℝ) * Q)
  have hΛ_le : |Λ| ≤ U * V / Q := by
    unfold Λ
    have hsr1 : |(s_r : ℝ)| = 1 := by rcases hsr with rfl | rfl <;> norm_num
    rw [abs_div, abs_mul, hsr1, one_mul, abs_of_pos (mul_pos hU hV),
      abs_of_pos (mul_pos (Nat.cast_pos.mpr hr_nat) hQpos)]
    exact div_le_div_of_nonneg_left (mul_pos hU hV).le hQpos
      (le_mul_of_one_le_left hQpos.le (by exact_mod_cast hr_nat))
  -- Exact algebraic identity: `d_a * (U_eff * g_kv * V_eff) / (r' * Q) = U * V / (r_nat * Q)`.
  have hΛ_id : (s_r : ℝ) * (d_a : ℝ) * (U_eff * (g_kv : ℝ) * V_eff) / ((r' : ℝ) * Q) = Λ := by
    have hgu_gvR : (g_u : ℝ) * (g_v : ℝ) = (g_k : ℝ) := by exact_mod_cast hgu_gv
    have hgk_r'R : (g_k : ℝ) * (r' : ℝ) = (r_nat : ℝ) * (d_a : ℝ) := by exact_mod_cast hgk_r'
    have hdne : (d_a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrne : (r_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgkne : (g_k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgune : (g_u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgvne : (g_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgkvne : (g_kv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr'ne : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold U_eff V_eff Λ
    push_cast
    field_simp [hdne, hrne, hgkne, hgune, hgvne, hgkvne, hr'ne, hQpos.ne']
    linear_combination -(s_r : ℝ) * hgk_r'R - (s_r : ℝ) * (r' : ℝ) * hgu_gvR
  -- Pointwise 3D integral identity for EVERY `(u₁, k₂', v₁, h₁)` in the box!
  let F_inner (ξ t η : ℝ) : ℂ :=
    ∑ u₁ ∈ U₁set, ∑ k₂' ∈ K₂set,
      (γ u₁ k₂' *
        crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
        crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff))) *
      ∑ v₁ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
          ((α_V (g_v * g_kv * v₁) : ℂ) * crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff))) *
            stage2WeightB B ξ (h₁ : ℝ) *
            invPhaseZ (g_k * u₁ * g_kv * v₁)
              (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
              (-s_h * a' * (h₁ : ℤ))
        else 0
  -- Bound `‖F_inner ξ t η‖` uniformly by `4 * (1 + |ξ|)^4 * √(U_eff * K_eff) * √E_sq`!
  have hF_bd : ∀ ξ t η : ℝ,
      ‖F_inner ξ t η‖ ≤ 4 * (1 + |ξ|) ^ 4 * Real.sqrt (U_eff * K_eff) * Real.sqrt E_sq := by
    intro ξ t η
    -- Apply Cauchy–Schwarz over `P = U₁set ×ˢ K₂set`.
    let c_V : ℕ → ℂ := fun v₁ => (α_V (g_v * g_kv * v₁) : ℂ) * crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff))
    have hcV : ∀ v₁ ∈ V₁set, ‖c_V v₁‖ ≤ 1 := fun v₁ hv₁ => by
      dsimp only [c_V]; rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (hV₁ v₁ hv₁).2.2
    let innerS (u₁ k₂' : ℕ) : ℂ :=
      ∑ v₁ ∈ V₁set, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
          c_V v₁ * stage2WeightB B ξ (h₁ : ℝ) *
            invPhaseZ (g_k * u₁ * g_kv * v₁)
              (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
              (-s_h * a' * (h₁ : ℤ))
        else 0
    have hnorm_le : ‖F_inner ξ t η‖ ≤ ∑ p ∈ U₁set ×ˢ K₂set, (1 : ℝ) * ‖innerS p.1 p.2‖ := by
      dsimp only [F_inner]
      rw [← Finset.sum_product']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      have hp1 := (Finset.mem_product.mp hp).1
      have hp2 := (Finset.mem_product.mp hp).2
      rw [norm_mul, norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm,
        mul_one, mul_one, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hγ p.1 hp1 p.2 hp2)
    have hcs : (∑ p ∈ U₁set ×ˢ K₂set, (1 : ℝ) * ‖innerS p.1 p.2‖) ≤
        Real.sqrt (∑ _p ∈ U₁set ×ˢ K₂set, (1 : ℝ) ^ 2) *
        Real.sqrt (∑ p ∈ U₁set ×ˢ K₂set, ‖innerS p.1 p.2‖ ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (U₁set ×ˢ K₂set) (fun _ => (1 : ℝ)) (fun p => ‖innerS p.1 p.2‖)
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hsq
    have hUsub : U₁set ⊆ Finset.Icc 1 ⌊3 * U_eff⌋₊ := fun u₁ hu₁ => by
      have h := hU₁ u₁ hu₁
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (u₁ : ℝ) by linarith),
        Nat.le_floor (by linarith)⟩
    have hKsub : K₂set ⊆ Finset.Icc 1 ⌊3 * K_j⌋₊ := fun k₂' hk₂' => by
      have h := hK₂ k₂' hk₂'
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (k₂' : ℝ) by linarith),
        Nat.le_floor (by linarith)⟩
    have hcard_le : (∑ _p ∈ U₁set ×ˢ K₂set, (1 : ℝ) ^ 2) ≤ 16 * (U_eff * K_eff) := by
      rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, Finset.card_product, Nat.cast_mul]
      have hU_c : (U₁set.card : ℝ) ≤ 2 * U_eff := by
        have hs : U₁set ⊆ Finset.Icc 1 ⌊2 * U_eff⌋₊ := fun u₁ hu₁ =>
          Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (u₁ : ℝ) by linarith [(hU₁ u₁ hu₁).1]),
            Nat.le_floor (hU₁ u₁ hu₁).2⟩
        calc (U₁set.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * U_eff⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
          _ = (⌊2 * U_eff⌋₊ : ℝ) := by simp
          _ ≤ 2 * U_eff := Nat.floor_le (by positivity)
      have hK_c : (K₂set.card : ℝ) ≤ 4 * K_eff := by
        have h2bk : (2 : ℝ) ^ b_k ≤ 2 := by rcases hbk with rfl | rfl <;> norm_num
        have hs : K₂set ⊆ Finset.Icc 1 ⌊4 * K_eff⌋₊ := fun k₂' hk₂' =>
          Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (k₂' : ℝ) by linarith [(hK₂ k₂' hk₂').1]),
            Nat.le_floor ((hK₂ k₂' hk₂').2.trans (by
              have : 2 * (K_eff * (2 : ℝ) ^ b_k) ≤ 2 * (K_eff * 2) := by gcongr
              linarith))⟩
        calc (K₂set.card : ℝ) ≤ ((Finset.Icc 1 ⌊4 * K_eff⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
          _ = (⌊4 * K_eff⌋₊ : ℝ) := by simp
          _ ≤ 4 * K_eff := Nat.floor_le (by positivity)
      calc (U₁set.card : ℝ) * (K₂set.card : ℝ) ≤ (2 * U_eff) * (4 * K_eff) :=
            mul_le_mul hU_c hK_c (Nat.cast_nonneg _) (by positivity)
        _ = 8 * (U_eff * K_eff) := by ring
        _ ≤ 16 * (U_eff * K_eff) := by linarith [mul_pos hUeff_pos hKeff_pos]
    have hsq_le : (∑ p ∈ U₁set ×ˢ K₂set, ‖innerS p.1 p.2‖ ^ 2) ≤
        stage2SquaredSum s_r r' g_k g_kv a' s_h B ξ U_eff K_j V₁set c_V := by
      rw [Finset.sum_product]
      unfold stage2SquaredSum
      refine (Finset.sum_le_sum fun u₁ hu₁ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ =>
          mul_nonneg (dispPhi_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)))
      have huI : (u₁ : ℝ) / U_eff ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨(one_le_div hUeff_pos).mpr (hU₁ u₁ hu₁).1, (div_le_iff₀ hUeff_pos).mpr (by linarith [(hU₁ u₁ hu₁).2])⟩
      rw [dispPhi_eq_one huI, one_mul]
      refine (Finset.sum_le_sum fun k₂' hk₂' => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun _ _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))
      have hkI : (k₂' : ℝ) / K_j ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨(one_le_div hKj_pos).mpr (hK₂ k₂' hk₂').1, (div_le_iff₀ hKj_pos).mpr (by linarith [(hK₂ k₂' hk₂').2])⟩
      rw [dispPhi_eq_one hkI, one_mul]
    have hsq_final : (∑ p ∈ U₁set ×ˢ K₂set, ‖innerS p.1 p.2‖ ^ 2) ≤ (1 + |ξ|) ^ 8 * E_sq :=
      hsq_le.trans (hsq_bd ξ c_V hcV)
    refine hnorm_le.trans (hcs.trans ?_)
    have hsqrt1 : Real.sqrt (∑ _p ∈ U₁set ×ˢ K₂set, (1 : ℝ) ^ 2) ≤ 4 * Real.sqrt (U_eff * K_eff) := by
      calc _ ≤ Real.sqrt (16 * (U_eff * K_eff)) := Real.sqrt_le_sqrt hcard_le
        _ = Real.sqrt 16 * Real.sqrt (U_eff * K_eff) := Real.sqrt_mul (by norm_num) _
        _ = 4 * Real.sqrt (U_eff * K_eff) := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2 : Real.sqrt (∑ p ∈ U₁set ×ˢ K₂set, ‖innerS p.1 p.2‖ ^ 2) ≤ (1 + |ξ|) ^ 4 * Real.sqrt E_sq := by
      calc _ ≤ Real.sqrt ((1 + |ξ|) ^ 8 * E_sq) := Real.sqrt_le_sqrt hsq_final
        _ = Real.sqrt (((1 + |ξ|) ^ 4) ^ 2) * Real.sqrt E_sq := by
            rw [Real.sqrt_mul (by positivity), show (1 + |ξ|) ^ 8 = ((1 + |ξ|) ^ 4) ^ 2 by ring]
        _ = (1 + |ξ|) ^ 4 * Real.sqrt E_sq := by rw [Real.sqrt_sq (by positivity)]
    calc Real.sqrt (∑ _p ∈ U₁set ×ˢ K₂set, (1 : ℝ) ^ 2) * Real.sqrt (∑ p ∈ U₁set ×ˢ K₂set, ‖innerS p.1 p.2‖ ^ 2)
        ≤ (4 * Real.sqrt (U_eff * K_eff)) * ((1 + |ξ|) ^ 4 * Real.sqrt E_sq) :=
          mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (1 + |ξ|) ^ 4 * Real.sqrt (U_eff * K_eff) * Real.sqrt E_sq := by ring
  -- Express the LHS sum as the exact 3D Bochner integral of `K₁ * K₂ * K₃ * F_inner`!
  obtain ⟨hint_ξ, hint_t, hint_η, h3d_bd⟩ := h3d y₀ Λ
  have hterm_eq : ∀ u₁ ∈ U₁set, ∀ k₂' ∈ K₂set, ∀ v₁ ∈ V₁set,
      ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) →
      let q_int : ℤ := s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ)
      let w_q : ℝ := ((d_a : ℝ) * (q_int : ℝ)) / Q
      (((dispPhi w_q / w_q : ℝ) : ℂ)) * (dyadicBump ((h₁ : ℝ) / B) : ℂ) *
        𝓕 (dispPhiS : ℝ → ℂ) (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) =
      ∫ ξ : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
        (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
            (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
             crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
             crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
             stage2WeightB B ξ (h₁ : ℝ)))) := by
    intro u₁ hu₁ k₂' hk₂' v₁ hv₁ h₁ hh₁ hdvd q_int w_q
    have hq_eq_R : w_q =
        (s_r : ℝ) * (d_a : ℝ) * ((u₁ : ℝ) * (g_kv : ℝ) * (v₁ : ℝ)) / ((r' : ℝ) * Q) -
        (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q) := by
      have hdvd_sr : (r' : ℤ) ∣ s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) := dvd_mul_of_dvd_right hdvd s_r
      have hqZ : (r' : ℤ) * q_int = s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) :=
        Int.mul_ediv_cancel' hdvd_sr
      have hqR : (r' : ℝ) * (q_int : ℝ) = (s_r : ℝ) * ((u₁ : ℝ) * (g_kv : ℝ) * (v₁ : ℝ) - (k₂' : ℝ)) := by
        exact_mod_cast hqZ
      unfold w_q
      have hr'ne : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hr'ne, hQpos.ne']
      linear_combination hqR
    have huv_mem : ((u₁ : ℝ) / U_eff) * ((v₁ : ℝ) / V_eff) ∈ Set.Icc (1 : ℝ) 128 := by
      have huI : 1 ≤ (u₁ : ℝ) / U_eff ∧ (u₁ : ℝ) / U_eff ≤ 2 :=
        ⟨(one_le_div hUeff_pos).mpr (hU₁ u₁ hu₁).1, (div_le_iff₀ hUeff_pos).mpr (by linarith [(hU₁ u₁ hu₁).2])⟩
      have hvI : 1 ≤ (v₁ : ℝ) / V_eff ∧ (v₁ : ℝ) / V_eff ≤ 2 :=
        ⟨(one_le_div hVeff_pos).mpr (hV₁ v₁ hv₁).1, (div_le_iff₀ hVeff_pos).mpr (by linarith [(hV₁ v₁ hv₁).2.1])⟩
      exact ⟨one_le_mul_of_one_le_of_one_le huI.1 hvI.1,
        (mul_le_mul huI.2 hvI.2 (by positivity) (by norm_num)).trans (by norm_num)⟩
    have hstep_η : ∀ ξ t : ℝ,
        (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
          (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
           crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
           crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
           stage2WeightB B ξ (h₁ : ℝ))) =
        crossCuspExp (t * w_q) * stage2WeightB B ξ (h₁ : ℝ) := fun ξ t => by
      have hlog_uv : Real.log (((u₁ : ℝ) / U_eff) * ((v₁ : ℝ) / V_eff)) =
          Real.log ((u₁ : ℝ) / U_eff) + Real.log ((v₁ : ℝ) / V_eff) :=
        Real.log_mul (div_pos (by linarith [(hU₁ u₁ hu₁).1]) hUeff_pos).ne'
          (div_pos (by linarith [(hV₁ v₁ hv₁).1]) hVeff_pos).ne'
      have hfactor_η : ∀ η : ℝ,
          𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
            (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
             crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
             crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
             stage2WeightB B ξ (h₁ : ℝ)) =
          (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
            stage2WeightB B ξ (h₁ : ℝ)) *
          (𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
            crossCuspExp (η * Real.log (((u₁ : ℝ) / U_eff) * ((v₁ : ℝ) / V_eff)))) := fun η => by
        rw [hlog_uv, mul_add, crossCuspExp_add_eq]; ring
      simp_rw [hfactor_η]
      rw [integral_const_mul, ← mellinSepExpS_eq_fourier_inv (t * Λ) huv_mem]
      rw [mul_right_comm, ← crossCuspExp_add_eq]
      congr 2
      have harg : (t * Λ) * (((u₁ : ℝ) / U_eff) * ((v₁ : ℝ) / V_eff)) =
          t * ((s_r : ℝ) * (d_a : ℝ) * ((u₁ : ℝ) * (g_kv : ℝ) * (v₁ : ℝ)) / ((r' : ℝ) * Q)) := by
        rw [← hΛ_id]
        field_simp [hUeff_pos.ne', hVeff_pos.ne', (show (r' : ℝ) ≠ 0 by exact Nat.cast_ne_zero.mpr (by omega)), hQpos.ne']
      rw [harg, hq_eq_R]; ring
    simp_rw [hstep_η]
    have hstep_t : ∀ ξ : ℝ,
        (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t * (crossCuspExp (t * w_q) * stage2WeightB B ξ (h₁ : ℝ))) =
        fourierSepQS ξ w_q * stage2WeightB B ξ (h₁ : ℝ) := fun ξ => by
      have hrew : ∀ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t * (crossCuspExp (t * w_q) * stage2WeightB B ξ (h₁ : ℝ)) =
          (𝓕 (fourierSepQS ξ : ℝ → ℂ) t * crossCuspExp (t * w_q)) * stage2WeightB B ξ (h₁ : ℝ) := fun _ => by ring
      simp_rw [hrew]
      rw [integral_mul_const, ← fourier_inv_schwartz (fourierSepQS ξ) w_q]
    simp_rw [hstep_t]
    by_cases hwI : w_q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · by_cases hhI : (h₁ : ℝ) / B ∈ Set.Icc (1 / 2 : ℝ) 2
      · have hh1_pos : (0 : ℝ) < (h₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh₁).1
        have hr_hq_mem : (2 * B / (h₁ : ℝ)) * (2 * w_q) ∈ Set.Icc (1 : ℝ) 128 := by
          have ha1 : 1 ≤ 2 * B / (h₁ : ℝ) := (one_le_div hh1_pos).mpr ((div_le_iff₀ hBpos).mp hhI.2)
          have ha2 : 2 * B / (h₁ : ℝ) ≤ 4 := (div_le_iff₀ hh1_pos).mpr (by
            have := (le_div_iff₀ hBpos).mp hhI.1; linarith)
          have hb1 : 1 ≤ 2 * w_q := by linarith [hwI.1]
          have hb2 : 2 * w_q ≤ 5 := by linarith [hwI.2]
          exact ⟨one_le_mul_of_one_le_of_one_le ha1 hb1,
            (mul_le_mul ha2 hb2 (by positivity) (by norm_num)).trans (by norm_num)⟩
        have hstep_ξ : ∀ ξ : ℝ,
            𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ * (fourierSepQS ξ w_q * stage2WeightB B ξ (h₁ : ℝ)) =
            (((dispPhi w_q / w_q : ℝ) : ℂ) * (dyadicBump ((h₁ : ℝ) / B) : ℂ)) *
              (𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log ((2 * B / (h₁ : ℝ)) * (2 * w_q)))) := fun ξ => by
          rw [fourierSepQS_apply, uSafe_eq_of_ge hwI.1, stage2WeightB_eq_of_pos hBpos ξ hh1_pos]
          have hlog_eq : Real.log ((2 * B / (h₁ : ℝ)) * (2 * w_q)) =
              Real.log (2 * w_q) - Real.log ((h₁ : ℝ) / (2 * B)) := by
            rw [Real.log_mul (by positivity) (by linarith [hwI.1]),
              show 2 * B / (h₁ : ℝ) = ((h₁ : ℝ) / (2 * B))⁻¹ by field_simp [hh1_pos.ne', hBpos.ne'],
              Real.log_inv]; ring
          rw [hlog_eq, mul_sub, sub_eq_add_neg, crossCuspExp_add_eq]
          have hneg : -(ξ * Real.log ((h₁ : ℝ) / (2 * B))) = -ξ * Real.log ((h₁ : ℝ) / (2 * B)) := by ring
          rw [hneg]; ring
        simp_rw [hstep_ξ]
        rw [integral_const_mul, ← mellinSepS128_eq_fourier_inv y₀ hr_hq_mem]
        have harg_y : y₀ / ((2 * B / (h₁ : ℝ)) * (2 * w_q)) =
            (((s_h * (h₁ : ℤ) : ℤ) : ℝ) * M / ((d_a : ℝ) * (q_int : ℝ))) := by
          unfold y₀ w_q
          have hdq_ne : (d_a : ℝ) * (q_int : ℝ) ≠ 0 := by
            have : (1 / 2 : ℝ) * Q ≤ (d_a : ℝ) * (q_int : ℝ) := (le_div_iff₀ hQpos).mp hwI.1
            linarith
          push_cast
          field_simp [hQpos.ne', hh1_pos.ne', hBpos.ne', hdq_ne]
          ring
        rw [harg_y]
      · have h0 : dyadicBump ((h₁ : ℝ) / B) = 0 := dyadicBump_eq_zero_of_not_mem hhI
        have h0' : ∀ ξ : ℝ, stage2WeightB B ξ (h₁ : ℝ) = 0 := fun ξ => by
          rw [stage2WeightB, stage2WeightUnit_eq_zero_of_not_mem ξ hhI]
        simp [h0, h0']
    · have h0 : dispPhi w_q = 0 := dispPhi_eq_zero_of_not_mem hwI
      have h0' : ∀ ξ : ℝ, fourierSepQS ξ w_q = 0 := fun ξ => fourierSepQS_eq_zero_of_not_mem ξ hwI
      simp [h0, h0']
  -- Atomic decomposition of `F_inner` and integrability at every level `(η, t, ξ)`.
  have hcont_m1 : Continuous (fun ξ : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ) := by
    have h : (fun ξ : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ) = ⇑(𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)) := by
      funext ξ; exact (congrFun (SchwartzMap.fourier_coe (mellinSepS128 y₀)) ξ).symm
    rw [h]; exact (𝓕 (mellinSepS128 y₀) : 𝓢(ℝ, ℂ)).continuous
  have hcont_m2 : ∀ ξ : ℝ, Continuous (fun t : ℝ => 𝓕 (fourierSepQS ξ : ℝ → ℂ) t) := fun ξ => by
    have h : (fun t : ℝ => 𝓕 (fourierSepQS ξ : ℝ → ℂ) t) = ⇑(𝓕 (fourierSepQS ξ) : 𝓢(ℝ, ℂ)) := by
      funext t; exact (congrFun (SchwartzMap.fourier_coe (fourierSepQS ξ)) t).symm
    rw [h]; exact (𝓕 (fourierSepQS ξ) : 𝓢(ℝ, ℂ)).continuous
  have hcont_m3 : ∀ t : ℝ, Continuous (fun η : ℝ => 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η) := fun t => by
    have h : (fun η : ℝ => 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η) = ⇑(𝓕 (mellinSepExpS (t * Λ)) : 𝓢(ℝ, ℂ)) := by
      funext η; exact (congrFun (SchwartzMap.fourier_coe (mellinSepExpS (t * Λ))) η).symm
    rw [h]; exact (𝓕 (mellinSepExpS (t * Λ)) : 𝓢(ℝ, ℂ)).continuous
  let T4 := U₁set ×ˢ (K₂set ×ˢ (V₁set ×ˢ Finset.Icc 1 ⌊2 * B⌋₊))
  let coeff4 (x : ℕ × ℕ × ℕ × ℕ) : ℂ :=
    let u₁ := x.1; let k₂' := x.2.1; let v₁ := x.2.2.1; let h₁ := x.2.2.2
    if ((r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) then
      γ u₁ k₂' * (α_V (g_v * g_kv * v₁) : ℂ) *
        invPhaseZ (g_k * u₁ * g_kv * v₁)
          (s_r * (((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)) / (r' : ℤ))
          (-s_h * a' * (h₁ : ℤ))
    else 0
  let atom4 (x : ℕ × ℕ × ℕ × ℕ) (ξ t η : ℝ) : ℂ :=
    let u₁ := x.1; let k₂' := x.2.1; let v₁ := x.2.2.1; let h₁ := x.2.2.2
    coeff4 x *
      (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
       crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
       crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
       stage2WeightB B ξ (h₁ : ℝ))
  have hF_eq : ∀ ξ t η : ℝ, F_inner ξ t η = ∑ x ∈ T4, atom4 x ξ t η := fun ξ t η => by
    dsimp only [T4, F_inner]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k₂' _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    dsimp only [atom4, coeff4]
    split_ifs <;> ring
  have hatom_norm : ∀ x ∈ T4, ∀ ξ t η : ℝ, ‖atom4 x ξ t η‖ ≤ 1 := by
    intro x hx ξ t η
    have hu₁ := (Finset.mem_product.mp hx).1
    have hk₂' := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).1
    have hv₁ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2).1
    dsimp only [atom4, coeff4]
    split_ifs
    · have hW1 : ‖stage2WeightB B ξ (x.2.2.2 : ℝ)‖ ≤ 1 := by
        unfold stage2WeightB stage2WeightUnit
        rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_dyadicBump_le_one _
      simp only [norm_mul, crossCuspExp_norm, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h12 := hγ x.1 hu₁ x.2.1 hk₂'
      have h3 := (hV₁ x.2.2.1 hv₁).2.2
      have h4 := invPhaseZ_norm_le_one (g_k * x.1 * g_kv * x.2.2.1)
        (s_r * (((x.1 * g_kv * x.2.2.1 : ℕ) : ℤ) - (x.2.1 : ℤ)) / (r' : ℤ)) (-s_h * a' * (x.2.2.2 : ℤ))
      have p2 : ‖γ x.1 x.2.1‖ * |α_V (g_v * g_kv * x.2.2.1)| ≤ 1 :=
        (mul_le_mul h12 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have p3 : ‖γ x.1 x.2.1‖ * |α_V (g_v * g_kv * x.2.2.1)| * ‖invPhaseZ _ _ _‖ ≤ 1 :=
        (mul_le_mul p2 h4 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul p3 hW1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [zero_mul, norm_zero]; exact zero_le_one
  have hatom_int_η : ∀ x ∈ T4, ∀ ξ t : ℝ,
      Integrable (fun η : ℝ => 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) := fun x hx ξ t => by
    have hc : Continuous (fun η : ℝ => 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) := by
      refine (hcont_m3 t).mul ?_
      dsimp only [atom4]; unfold crossCuspExp
      exact continuous_const.mul ((((continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))).mul
        continuous_const))
    exact (hint_η t).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun η => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hatom_norm x hx ξ t η))
  have hatom_int_t : ∀ x ∈ T4, ∀ ξ : ℝ,
      Integrable (fun t : ℝ => 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
        ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) := fun x hx ξ => by
    have hc_t : Continuous (fun t : ℝ => 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
        ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) := by
      have hEq_t : (fun t : ℝ => ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) =
          fun t : ℝ => coeff4 x *
            crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (x.2.1 : ℝ) / ((r' : ℝ) * Q))) *
            stage2WeightB B ξ (x.2.2.2 : ℝ) *
            mellinSepExpS (t * Λ) (Real.log ((x.1 : ℝ) / U_eff) + Real.log ((x.2.2.1 : ℝ) / V_eff)) := by
        funext t
        have hrew : ∀ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η =
            (coeff4 x * crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (x.2.1 : ℝ) / ((r' : ℝ) * Q))) *
              stage2WeightB B ξ (x.2.2.2 : ℝ)) *
            (𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
              crossCuspExp (η * (Real.log ((x.1 : ℝ) / U_eff) + Real.log ((x.2.2.1 : ℝ) / V_eff)))) := fun η => by
          dsimp only [atom4]; rw [mul_add, crossCuspExp_add_eq]; ring
        simp_rw [hrew]
        rw [integral_const_mul, ← fourier_inv_schwartz (mellinSepExpS (t * Λ))]
      refine (hcont_m2 ξ).mul (hEq_t ▸ ?_)
      unfold mellinSepExpS crossCuspExp
      dsimp only [HasCompactSupport.toSchwartzMap]
      exact (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop))))).mul continuous_const).mul
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by fun_prop))))))
    refine (hint_t ξ).mono' hc_t.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η‖
        ≤ ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ :=
          integral_mono (hatom_int_η x hx ξ t).norm (hint_η t) fun η => by
            rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hatom_norm x hx ξ t η)
  have hatom_int_ξ : ∀ x ∈ T4,
      Integrable (fun ξ : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
        ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) := fun x hx => by
    have hc_ξ : Continuous (fun ξ : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
        ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) := by
      have hu₁ := (Finset.mem_product.mp hx).1
      have hv₁ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2).1
      set w_x : ℝ :=
        Λ * (((x.1 : ℝ) / U_eff) * ((x.2.2.1 : ℝ) / V_eff)) -
          (s_r : ℝ) * (d_a : ℝ) * (x.2.1 : ℝ) / ((r' : ℝ) * Q)
      have huv_mem : ((x.1 : ℝ) / U_eff) * ((x.2.2.1 : ℝ) / V_eff) ∈ Set.Icc (1 : ℝ) 128 := by
        have huI : 1 ≤ (x.1 : ℝ) / U_eff ∧ (x.1 : ℝ) / U_eff ≤ 2 :=
          ⟨(one_le_div hUeff_pos).mpr (hU₁ x.1 hu₁).1, (div_le_iff₀ hUeff_pos).mpr (by linarith [(hU₁ x.1 hu₁).2])⟩
        have hvI : 1 ≤ (x.2.2.1 : ℝ) / V_eff ∧ (x.2.2.1 : ℝ) / V_eff ≤ 2 :=
          ⟨(one_le_div hVeff_pos).mpr (hV₁ x.2.2.1 hv₁).1, (div_le_iff₀ hVeff_pos).mpr (by linarith [(hV₁ x.2.2.1 hv₁).2.1])⟩
        exact ⟨one_le_mul_of_one_le_of_one_le huI.1 hvI.1,
          (mul_le_mul huI.2 hvI.2 (by positivity) (by norm_num)).trans (by norm_num)⟩
      have hEq_ξ : (fun ξ : ℝ => ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) =
          fun ξ : ℝ => coeff4 x * fourierSepQS ξ w_x * stage2WeightB B ξ (x.2.2.2 : ℝ) := by
        funext ξ
        have h1 : ∀ t : ℝ, (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) =
            coeff4 x * crossCuspExp (t * w_x) * stage2WeightB B ξ (x.2.2.2 : ℝ) := fun t => by
          have hlog_uv : Real.log (((x.1 : ℝ) / U_eff) * ((x.2.2.1 : ℝ) / V_eff)) =
              Real.log ((x.1 : ℝ) / U_eff) + Real.log ((x.2.2.1 : ℝ) / V_eff) :=
            Real.log_mul (div_pos (by linarith [(hU₁ x.1 hu₁).1]) hUeff_pos).ne'
              (div_pos (by linarith [(hV₁ x.2.2.1 hv₁).1]) hVeff_pos).ne'
          have hrew : ∀ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η =
              (coeff4 x * crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (x.2.1 : ℝ) / ((r' : ℝ) * Q))) *
                stage2WeightB B ξ (x.2.2.2 : ℝ)) *
              (𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
                crossCuspExp (η * Real.log (((x.1 : ℝ) / U_eff) * ((x.2.2.1 : ℝ) / V_eff)))) := fun η => by
            dsimp only [atom4]; rw [hlog_uv, mul_add, crossCuspExp_add_eq]; ring
          simp_rw [hrew]
          rw [integral_const_mul, ← mellinSepExpS_eq_fourier_inv (t * Λ) huv_mem]
          have hph : crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (x.2.1 : ℝ) / ((r' : ℝ) * Q))) *
              crossCuspExp ((t * Λ) * (((x.1 : ℝ) / U_eff) * ((x.2.2.1 : ℝ) / V_eff))) =
              crossCuspExp (t * w_x) := by
            rw [← crossCuspExp_add_eq]; congr 1; unfold w_x; ring
          linear_combination (coeff4 x * stage2WeightB B ξ (x.2.2.2 : ℝ)) * hph
        simp_rw [h1]
        have hrew2 : ∀ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            (coeff4 x * crossCuspExp (t * w_x) * stage2WeightB B ξ (x.2.2.2 : ℝ)) =
            (coeff4 x * stage2WeightB B ξ (x.2.2.2 : ℝ)) *
            (𝓕 (fourierSepQS ξ : ℝ → ℂ) t * crossCuspExp (t * w_x)) := fun _ => by ring
        simp_rw [hrew2]
        rw [integral_const_mul, ← fourier_inv_schwartz (fourierSepQS ξ) w_x]; ring
      refine hcont_m1.mul (hEq_ξ ▸ ?_)
      have hcf : Continuous (fun ξ : ℝ => fourierSepQS ξ w_x) := by
        unfold fourierSepQS crossCuspExp
        dsimp only [HasCompactSupport.toSchwartzMap]
        exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by fun_prop))))
      have hcw : Continuous (fun ξ : ℝ => stage2WeightB B ξ (x.2.2.2 : ℝ)) := by
        unfold stage2WeightB stage2WeightUnit crossCuspExp
        exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by fun_prop))))
      exact (continuous_const.mul hcf).mul hcw
    refine hint_ξ.mono' hc_ξ.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    have hge1 : (1 : ℝ) ≤ (1 + |ξ|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg ξ])
    calc ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ * ‖∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η‖
        ≤ 1 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
            ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc _ ≤ ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
                    ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η‖ :=
                  norm_integral_le_integral_norm _
            _ ≤ ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ :=
                  integral_mono (hatom_int_t x hx ξ).norm (hint_t ξ) fun t => by
                    rw [norm_mul]
                    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                    calc _ ≤ ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η‖ :=
                            norm_integral_le_integral_norm _
                      _ ≤ ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ :=
                            integral_mono (hatom_int_η x hx ξ t).norm (hint_η t) fun η => by
                              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hatom_norm x hx ξ t η)
      _ ≤ (1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
            ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hge1 (norm_nonneg _))
            (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
  -- Assemble the finite sum = 3D Bochner integral of `K₁ * K₂ * K₃ * F_inner` and take norms!
  have hsum_eq_int :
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
                  invPhaseZ (g_k * u₁ * g_kv * v₁) q_int (-s_h * a' * (h₁ : ℤ))
          else 0) =
      ∫ ξ : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
        (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η)) := by
    have hrhs_swap :
        (∫ ξ : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
          (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η))) =
        ∑ x ∈ T4, ∫ ξ : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
          (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η)) := by
      simp_rw [hF_eq, Finset.mul_sum]
      have h1 : ∀ ξ t : ℝ,
          (∫ η : ℝ, ∑ x ∈ T4, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) =
          ∑ x ∈ T4, ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η := fun ξ t =>
        MeasureTheory.integral_finsetSum T4 fun x hx => hatom_int_η x hx ξ t
      simp_rw [h1, Finset.mul_sum]
      have h2 : ∀ ξ : ℝ,
          (∫ t : ℝ, ∑ x ∈ T4, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) =
          ∑ x ∈ T4, ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η := fun ξ =>
        MeasureTheory.integral_finsetSum T4 fun x hx => hatom_int_t x hx ξ
      simp_rw [h2, Finset.mul_sum]
      exact MeasureTheory.integral_finsetSum T4 fun x hx => hatom_int_ξ x hx
    rw [hrhs_swap]
    dsimp only [T4]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k₂' hk₂' => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
    by_cases hdvd : (r' : ℤ) ∣ ((u₁ * g_kv * v₁ : ℕ) : ℤ) - (k₂' : ℤ)
    · rw [ite_eq_left hdvd, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
      have ht := hterm_eq u₁ hu₁ k₂' hk₂' v₁ hv₁ h₁ hh₁ hdvd
      dsimp only at ht
      have hpull :
          (∫ ξ : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
            (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
              (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 (u₁, k₂', v₁, h₁) ξ t η))) =
          coeff4 (u₁, k₂', v₁, h₁) *
          (∫ ξ : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
            (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
              (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
                (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
                 crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
                 crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
                 stage2WeightB B ξ (h₁ : ℝ))))) := by
        dsimp only [atom4]
        have hstep1 : ∀ ξ t : ℝ,
            (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
              (coeff4 (u₁, k₂', v₁, h₁) *
                (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
                 crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
                 crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
                 stage2WeightB B ξ (h₁ : ℝ)))) =
            coeff4 (u₁, k₂', v₁, h₁) *
              ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
                (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
                 crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
                 crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
                 stage2WeightB B ξ (h₁ : ℝ)) := fun ξ t => by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)
        simp_rw [hstep1]
        have hstep2 : ∀ ξ : ℝ,
            (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t * (coeff4 (u₁, k₂', v₁, h₁) *
              ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
                (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
                 crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
                 crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
                 stage2WeightB B ξ (h₁ : ℝ)))) =
            coeff4 (u₁, k₂', v₁, h₁) *
              ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
                ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η *
                  (crossCuspExp (-(t * (s_r : ℝ) * (d_a : ℝ) * (k₂' : ℝ) / ((r' : ℝ) * Q))) *
                   crossCuspExp (η * Real.log ((u₁ : ℝ) / U_eff)) *
                   crossCuspExp (η * Real.log ((v₁ : ℝ) / V_eff)) *
                   stage2WeightB B ξ (h₁ : ℝ)) := fun ξ => by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
        simp_rw [hstep2]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
      rw [hpull, ← ht]
      dsimp only [coeff4]; rw [ite_eq_left hdvd]; ring
    · rw [ite_eq_right hdvd, mul_zero]
      symm
      refine Finset.sum_eq_zero fun h₁ _ => ?_
      have h0 : coeff4 (u₁, k₂', v₁, h₁) = 0 := by dsimp only [coeff4]; exact ite_eq_right hdvd
      simp [atom4, h0]
  -- Finally bound `‖∫ ξ, K₁ * ∫ t, K₂ * ∫ η, K₃ * F_inner‖` using `hF_bd` and `h3d_bd`!
  rw [hsum_eq_int]
  set M_sq : ℝ := 4 * Real.sqrt (U_eff * K_eff) * Real.sqrt E_sq
  have hMsq_nn : 0 ≤ M_sq := by unfold M_sq; positivity
  have hbd_ξ : ∀ ξ : ℝ,
      ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
        (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η))‖ ≤
      M_sq * ((1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
        ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) := by
    intro ξ
    rw [norm_mul]
    have hpow48 : (1 + |ξ|) ^ 4 ≤ (1 + |ξ|) ^ 8 :=
      pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) (by decide)
    have hinner_t : ∀ t : ℝ,
        ‖∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η‖ ≤
        (M_sq * (1 + |ξ|) ^ 4) * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ := fun t => by
      have hint_F : Integrable (fun η : ℝ => 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η) := by
        have hrew : (fun η : ℝ => 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η) =
            fun η : ℝ => ∑ x ∈ T4, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η := by
          funext η; rw [hF_eq, Finset.mul_sum]
        rw [hrew]; exact integrable_finsetSum_real T4 (fun x η => 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η)
          fun x hx => hatom_int_η x hx ξ t
      calc ‖∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η‖
          ≤ ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ η : ℝ, (M_sq * (1 + |ξ|) ^ 4) * ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ :=
            integral_mono hint_F.norm ((hint_η t).const_mul _) fun η => by
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_left ((hF_bd ξ t η).trans_eq (by unfold M_sq; ring)) (norm_nonneg _)).trans_eq (mul_comm _ _)
        _ = (M_sq * (1 + |ξ|) ^ 4) * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ := integral_const_mul _ _
    have houter_t :
        ‖∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η)‖ ≤
        (M_sq * (1 + |ξ|) ^ 4) * ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
          ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ := by
      have hint_Ft : Integrable (fun t : ℝ => 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η) := by
        have hrew : (fun t : ℝ => 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η) =
            fun t : ℝ => ∑ x ∈ T4, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
              ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η := by
          funext t
          simp_rw [hF_eq, Finset.mul_sum]
          rw [MeasureTheory.integral_finsetSum T4 fun x hx => hatom_int_η x hx ξ t, Finset.mul_sum]
        rw [hrew]; exact integrable_finsetSum_real T4 (fun x t => 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) fun x hx => hatom_int_t x hx ξ
      calc ‖∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
              (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η)‖
          ≤ ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
              (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (M_sq * (1 + |ξ|) ^ 4) * (‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
              ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) :=
            integral_mono hint_Ft.norm ((hint_t ξ).const_mul _) fun t => by
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_left (hinner_t t) (norm_nonneg _)).trans_eq (by ring)
        _ = (M_sq * (1 + |ξ|) ^ 4) * ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
              ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ := integral_const_mul _ _
    calc ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
            ‖∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
              (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η)‖
        ≤ ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
            ((M_sq * (1 + |ξ|) ^ 4) * ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
              ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) :=
          mul_le_mul_of_nonneg_left houter_t (norm_nonneg _)
      _ ≤ M_sq * ((1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
            ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) := by
          have hnn : 0 ≤ M_sq * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
              ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ :=
            mul_nonneg (mul_nonneg hMsq_nn (norm_nonneg _))
              (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
          calc _ = (1 + |ξ|) ^ 4 * (M_sq * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
                    ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) := by ring
            _ ≤ (1 + |ξ|) ^ 8 * (M_sq * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
                    ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) :=
                  mul_le_mul_of_nonneg_right hpow48 hnn
            _ = _ := by ring
  have hint_top : Integrable (fun ξ : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
      ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
        ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η) := by
    have hrew : (fun ξ : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
        ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
          ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η) =
        fun ξ : ℝ => ∑ x ∈ T4, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
          ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η := by
      funext ξ
      simp_rw [hF_eq, Finset.mul_sum]
      have h1 : ∀ t : ℝ,
          (∫ η : ℝ, ∑ x ∈ T4, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) =
          ∑ x ∈ T4, ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η := fun t =>
        MeasureTheory.integral_finsetSum T4 fun x hx => hatom_int_η x hx ξ t
      simp_rw [h1, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum T4 fun x hx => hatom_int_t x hx ξ, Finset.mul_sum]
    rw [hrew]; exact integrable_finsetSum_real T4 (fun x ξ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
      ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
        ∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * atom4 x ξ t η) fun x hx => hatom_int_ξ x hx
  calc ‖∫ ξ : ℝ, 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
          (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η))‖
      ≤ ∫ ξ : ℝ, ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ *
          (∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t *
            (∫ η : ℝ, 𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η * F_inner ξ t η))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, M_sq * ((1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
          ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) :=
        integral_mono hint_top.norm (hint_ξ.const_mul M_sq) hbd_ξ
    _ = M_sq * ∫ ξ : ℝ, (1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
          ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖ :=
        integral_const_mul _ _
    _ ≤ M_sq * (C_3d * (1 + |Λ|) ^ 2) := mul_le_mul_of_nonneg_left h3d_bd hMsq_nn
    _ ≤ M_sq * (C_3d * (1 + U * V / Q) ^ 2) := by
        have h1 : (1 + |Λ|) ^ 2 ≤ (1 + U * V / Q) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [hΛ_le]) 2
        gcongr
    _ = 4 * C_3d * (1 + U * V / Q) ^ 2 * Real.sqrt (U_eff * K_eff) * Real.sqrt E_sq := by
        unfold M_sq; ring

end MaynardPascadi.Part2DispStage2A
end
