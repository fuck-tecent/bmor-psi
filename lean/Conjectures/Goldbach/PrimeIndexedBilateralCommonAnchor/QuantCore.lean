import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.QuantCases
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionReduce

/-!
# One-step reduction with variable correlation and dimension

Adapted from MrtTt2018.OneStepReductionCore in the Goldbach-Proofs community library.
We use the endpoint of the progression as the common roughness scale
and take a free upper bound L for its logarithm. In particular no loss
from replacing the roughness parameter is needed.
-/

namespace BilateralAnchor
open MrtTt2018
open scoped BigOperators
open Finset Real

noncomputable section


private lemma pow_eq_of_nat_eq (x : ℝ) {a b : ℕ} (h : a = b) : x ^ a = x ^ b := by
  subst h; rfl

private lemma pow_tower_B {C₀ L : ℝ} (d : ℕ) :
    let L1000 := ((L ^ 10) ^ 10) ^ 10
    let B₀ := C₀ * L1000 ^ 2
    ((((B₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) =
      ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) * L ^ (1600000 * pipeExpC d) := by
  intro L1000 B₀
  have h1 : L1000 ^ 2 = L ^ (2000 : ℕ) := by
    calc (((L ^ 10) ^ 10) ^ 10) ^ 2 = L ^ (10 * 10 * 10 * 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]
      _ = L ^ (2000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have h2 : ((B₀ ^ 4) ^ 10) ^ 20 = (((C₀ ^ 4) ^ 10) ^ 20) * L ^ (1600000 : ℕ) := by
    calc (((C₀ * L1000 ^ 2) ^ 4) ^ 10) ^ 20
        = (((C₀ ^ 4) ^ 10) ^ 20) * (((L ^ (2000 : ℕ)) ^ 4) ^ 10) ^ 20 := by
          rw [h1, mul_pow, mul_pow, mul_pow]
      _ = (((C₀ ^ 4) ^ 10) ^ 20) * L ^ (2000 * 4 * 10 * 20) := by
          rw [← pow_mul L 2000 4, ← pow_mul L (2000 * 4) 10, ← pow_mul L (2000 * 4 * 10) 20]
      _ = (((C₀ ^ 4) ^ 10) ^ 20) * L ^ (1600000 : ℕ) :=
          congrArg ((((C₀ ^ 4) ^ 10) ^ 20) * ·) (pow_eq_of_nat_eq L (by decide))
  rw [h2, mul_pow, ← pow_mul L 1600000 (pipeExpC d)]

private lemma pow_tower_Bohr {C₀ L : ℝ} (d : ℕ) :
    let L1000 := ((L ^ 10) ^ 10) ^ 10
    let B := ((C₀ * L1000 ^ 2) ^ 4) ^ 10
    (2 * B) ^ (d + 1) = (2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) * L ^ (80000 * (d + 1)) := by
  intro L1000 B
  have h1 : L1000 ^ 2 = L ^ (2000 : ℕ) := by
    calc (((L ^ 10) ^ 10) ^ 10) ^ 2 = L ^ (10 * 10 * 10 * 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]
      _ = L ^ (2000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have h2 : 2 * B = (2 * ((C₀ ^ 4) ^ 10)) * L ^ (80000 : ℕ) := by
    calc 2 * ((C₀ * L1000 ^ 2) ^ 4) ^ 10
        = (2 * ((C₀ ^ 4) ^ 10)) * ((L ^ (2000 : ℕ)) ^ 4) ^ 10 := by
          rw [h1, mul_pow, mul_pow, mul_assoc]
      _ = (2 * ((C₀ ^ 4) ^ 10)) * L ^ (2000 * 4 * 10) := by
          rw [← pow_mul L 2000 4, ← pow_mul L (2000 * 4) 10]
      _ = (2 * ((C₀ ^ 4) ^ 10)) * L ^ (80000 : ℕ) :=
          congrArg ((2 * ((C₀ ^ 4) ^ 10)) * ·) (pow_eq_of_nat_eq L (by decide))
  rw [h2, mul_pow, ← pow_mul L 80000 (d + 1)]


set_option maxHeartbeats 1100000 in
theorem quantitative_reduction
    {w M d X₀ H P b : ℕ} [NeZero P] {c_e C_e ρ_min κ_min ε L : ℝ}
    (hw : 2 ≤ w) (hM : 5 ≤ M) (hc_e : 0 < c_e) (hC_e : 0 < C_e)
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min) (hκ_min1 : κ_min ≤ 1) (hε : 0 < ε)
    (hX₀ : 4 ≤ X₀)
    (hPNT : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / (4 * Real.log ((2 * X : ℕ) : ℝ)) ≤
      (((Ioc X (2 * X)).filter Nat.Prime).card : ℝ))
    (hH16 : 16 ≤ H) (hPp : P.Prime) (hP_lo : M * H < P) (hP_hi : P ≤ 2 * M * H)
    (hb : b < MrtTt2018.primorial w) (hbcop : Nat.Coprime b (MrtTt2018.primorial w))
    (hScale : scaleReady (MrtTt2018.primorial w) M X₀ H d c_e C_e ρ_min κ_min ε L)
    (hlog : 1 ≤ Real.log ((MrtTt2018.primorial w * H + b : ℕ) : ℝ) ∧
      Real.log ((MrtTt2018.primorial w * H + b : ℕ) : ℝ) ≤ L)
    (hlogP : Real.log ((4 * P : ℕ) : ℝ) ≤ 2 * L)
    (hSieve : (sieveD (MrtTt2018.primorial w * H + b) : ℝ) ≤ Real.sqrt (H : ℝ))
    (hwQ : w ≤ roughQ (MrtTt2018.primorial w * H + b))
    (hExpAll : ∀ N : ℕ, 16 ≤ N → ∀ α : ℝ,
      ‖((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n - lambdaQ (roughQ N) n : ℝ) : ℂ) * eR (α * (n : ℝ))‖ ≤
          C_e * Real.exp (-c_e * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)))
    (hGap : let W := MrtTt2018.primorial w
            let N := W * H + b
            let Q := roughQ N
            let S := (Ioc w Q).filter Nat.Prime
            let k := brunK Q (sieveD N)
            (H : ℝ)⁻¹ * ∑ n ∈ Icc 1 H,
              (sieveTypeI S (brunWtUpper S k) (W * n + b) -
               sieveTypeI S (brunWtLower S k) (W * n + b)) ≤ ε / (16 * (W : ℝ)))
    (S : Finset (ZMod P)) (ρ ρ_c κ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hSd : S.card ≤ d) (hρ_lo : ρ_min ≤ ρ) (hρ_hi : ρ ≤ 1 / 50)
    (hρc_lo : ρ_min ≤ ρ_c) (hκ_lo : κ_min ≤ κ) (hκ_hi : κ ≤ 1)
    (hρ_supp : ρ_c * (1 + κ) ≤ 2 * ρ) (hφ : IsLocQuad S ρ φ) :
    ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
      ((ArithmeticFunction.vonMangoldt (MrtTt2018.primorial w * h + b) -
        lambdaQ (roughQ (MrtTt2018.primorial w * H + b)) (MrtTt2018.primorial w * h + b) : ℝ) : ℂ) *
      (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤ ε := by
  classical
  obtain ⟨_, _, _, _, hFL⟩ := lambdaQW_fl_approx
  obtain ⟨W, hW_def⟩ : ∃ x : ℕ, x = MrtTt2018.primorial w := ⟨MrtTt2018.primorial w, rfl⟩
  have hW_prim : MrtTt2018.primorial w = W := hW_def.symm
  have hWpos : 1 ≤ W := by rw [hW_def]; exact primorial_pos w
  have hW2 : 2 ≤ W := by
    rw [hW_def]
    exact Nat.le_of_dvd (primorial_pos w)
      (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hw⟩, Nat.prime_two⟩))
  have hWposR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
  obtain ⟨M₀, hM₀_def⟩ : ∃ x : ℝ, x = (3 / κ_min) ^ d := ⟨_, rfl⟩
  have hM₀_ge1 : 1 ≤ M₀ := by rw [hM₀_def]; exact one_le_pow₀ ((one_le_div hκ_min).mpr (by linarith only [hκ_min1]))
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀_ge1]
  obtain ⟨ε_tgt, hεt_def⟩ : ∃ x : ℝ, x = 3 * ε := ⟨_, rfl⟩
  have hε_tgt : 0 < ε_tgt := by rw [hεt_def]; positivity
  obtain ⟨c_II, hcII_def⟩ : ∃ x : ℝ, x = min (ε / (32 * (W : ℝ) * Real.exp 8)) (ε / (32 * 512)) := ⟨_, rfl⟩
  have hcII_pos : 0 < c_II := by rw [hcII_def]; exact lt_min (by positivity) (by positivity)
  have hcII_le1 : c_II ≤ ε / (32 * (W : ℝ) * Real.exp 8) := by rw [hcII_def]; exact min_le_left _ _
  have hcII_le2 : c_II ≤ ε / (32 * 512) := by rw [hcII_def]; exact min_le_right _ _
  obtain ⟨c_δ, hcδ_def⟩ : ∃ x : ℝ, x = min 1 (c_II / (144 * (W : ℝ))) := ⟨_, rfl⟩
  have hcδ_pos : 0 < c_δ := by rw [hcδ_def]; exact lt_min zero_lt_one (by positivity)
  have hcδ_le1 : c_δ ≤ 1 := by rw [hcδ_def]; exact min_le_left _ _
  have hcδ_le2 : c_δ ≤ c_II / (144 * (W : ℝ)) := by rw [hcδ_def]; exact min_le_right _ _
  obtain ⟨c_δmin, hcδmin_def⟩ : ∃ x : ℝ, x = (c_δ / 8) ^ 16 / (729 * (8 * M₀) ^ 16 * 64) := ⟨_, rfl⟩
  have hcδmin_pos : 0 < c_δmin := by rw [hcδmin_def]; positivity
  obtain ⟨C_Mb, hCMb_def⟩ : ∃ x : ℝ, x = max (2 : ℝ) (X₀ : ℝ) * (256 * (10000000000000000 : ℝ) / (c_δmin ^ 12 * c_δ)) := ⟨_, rfl⟩
  have hCMb_pos : 0 < C_Mb := by rw [hCMb_def]; positivity
  obtain ⟨C₀, hC₀_def⟩ : ∃ x : ℝ, x =
      max (max (max (10000000000 : ℝ) ρ_min⁻¹) (max (((d + 1 : ℕ) : ℝ) * latConst (d + 1)) M₀))
        (max (max ((3 + 8 * Real.exp 8) / ε_tgt) (max c_δmin⁻¹ c_δ⁻¹))
          (max (max (max 1 (576 * (M : ℝ) * (W : ℝ) / c_II)) ((16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * 16))
            (max (50000 * max M₀ (M : ℝ) / c_II) ((4 : ℝ) ^ (d + 1))))) := ⟨_, rfl⟩
  have hC₀10 : (10000000000 : ℝ) ≤ C₀ := by
    rw [hC₀_def]; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC₀pos : 0 < C₀ := by linarith only [hC₀10]
  have hC₀1 : 1 ≤ C₀ := by linarith only [hC₀10]
  obtain ⟨C_p1, hCp1_def⟩ : ∃ x : ℝ, x =
      ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) * max (2 * (W : ℝ) * C_e) (Real.log (W : ℝ) + 8 * Real.exp 8 + 1) := ⟨_, rfl⟩
  let K_p1 : ℕ := 1600000 * pipeExpC d + 3
  obtain ⟨C_p2, hCp2_def⟩ : ∃ x : ℝ, x =
      8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) := ⟨_, rfl⟩
  let K_p2 : ℕ := 80000 * (d + 1)
  obtain ⟨C_tail, hCtail_def⟩ : ∃ x : ℝ, x = max (128 * (W : ℝ) * Real.exp 8 / ε + 1) (64 / ε + 1) := ⟨_, rfl⟩
  have hCtail_pos : 0 < C_tail := by
    rw [hCtail_def]; exact lt_of_lt_of_le (by positivity : 0 < 64 / ε + 1) (le_max_right _ _)
  obtain ⟨L_min, hLmin_def⟩ : ∃ x : ℝ, x =
      max (max 16 (Real.log ((2 * W : ℕ) : ℝ) + Real.log ((8 * M : ℕ) : ℝ) + 2))
        (max (max (8 * (W : ℝ) * C_Mb + 16 * (W : ℝ) + 1) (1 + Real.sqrt (300000 * (W : ℝ) / ε)))
          (max (128 * (W : ℝ) ^ 2 * 36 / c_II + 1) 1)) := ⟨_, rfl⟩

  rw [hW_prim] at hb hbcop hScale hlog hSieve hwQ hGap ⊢
  have hsc :
      L_min ≤ L ∧ 16 / ε_tgt ≤ Real.sqrt (H : ℝ) ∧
      (C_p1 * L ^ K_p1 * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) ≤ min (ε_tgt / 16) 1 ∧
        C_p1 * L ^ K_p1 ≤ Real.sqrt (H : ℝ)) ∧
      C_p2 * L ^ K_p2 ≤ Real.sqrt (H : ℝ) ∧ C_tail * L ^ 6006 ≤ Real.sqrt (H : ℝ) := by
    rw [hLmin_def, hCtail_def, hCp1_def, hCp2_def, hCMb_def, hC₀_def,
      hcδmin_def, hcδ_def, hcII_def, hεt_def, hM₀_def]
    exact hScale
  obtain ⟨hL_ge, hsq_ge, hHe1_p, hHe2_p, hHtl_p⟩ := hsc
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPp.pos
  have hρ : 0 < ρ := lt_of_lt_of_le hρ_min hρ_lo
  have hρc : 0 < ρ_c := lt_of_lt_of_le hρ_min hρc_lo
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ_min hκ_lo
  have hb1 : 1 ≤ b := by
    by_contra h0; have hb0 : b = 0 := by omega
    rw [hb0, Nat.coprime_zero_left] at hbcop; omega
  have hL16 : (16 : ℝ) ≤ L := by
    rw [hLmin_def] at hL_ge; exact (le_max_left _ _).trans ((le_max_left _ _).trans hL_ge)
  have hLpos : 0 < L := by linarith only [hL16]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL16]
  obtain ⟨N, hN_def⟩ : ∃ x : ℕ, x = W * H + b := ⟨_, rfl⟩
  have hN16 : 16 ≤ N := by rw [hN_def]; exact hH16.trans ((Nat.le_mul_of_pos_left H hWpos).trans (Nat.le_add_right _ _))

  rw [← hN_def] at hlog hwQ hSieve ⊢
  obtain ⟨hlogN_ge, hlogNL⟩ := hlog
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * L := by linarith only [hlogNL, hLpos]
  have hlog4P_le : Real.log ((4 * P : ℕ) : ℝ) ≤ 2 * L := hlogP
  have hlogP_le : Real.log (P : ℝ) ≤ 2 * L :=
    (Real.log_le_log hPpos (by exact_mod_cast (by omega : P ≤ 4 * P))).trans hlog4P_le
  -- Cutoff `ψ` and target function `f₂`
  let ψ : ZMod P → ℂ := fun x => (bohrCutoff S ρ_c κ (x - t) : ℂ)
  have hψ_b : ∀ z, ‖ψ z‖ ≤ 1 := fun z => by
    dsimp [ψ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bohrCutoff_nonneg S ρ_c κ _)]
    exact bohrCutoff_le_one S (mul_pos hρc hκ0).le _
  have hψ_supp : ∀ z, z - t ∉ BohrSet S (2 * ρ) → ψ z = 0 := fun z hz => by
    dsimp [ψ]; rw [bohrCutoff_eq_zero_of_not_mem S fun h => hz (bohrSet_mono S hρ_supp h), Complex.ofReal_zero]
  have hψ_L1 : fourierL1 P ψ ≤ M₀ := by
    have h1 : ψ = fun x => (bohrCutoff S ρ_c κ (-t + 1 * x) : ℂ) := by ext x; dsimp [ψ]; congr 2; ring
    rw [h1, hM₀_def]
    refine (fourierL1_comp_affine_le P (fun x => (bohrCutoff S ρ_c κ x : ℂ)) (-t) 1).trans ?_
    refine (fourierL1_bohrCutoff_le S hρc hκ0 hκ_hi).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hκ_min hκ_lo) _).trans
      (pow_le_pow_right₀ ((one_le_div hκ_min).mpr (by linarith only [hκ_min1])) hSd)
  have hF_ap_le1 : ∀ n, ‖F_ap W b H P ψ φ t n‖ ≤ 1 := fun n => by
    unfold F_ap; split_ifs
    · rw [norm_mul, norm_eR, mul_one]; exact hψ_b _
    · simp
  let f₂ : ℕ → ℝ := fun h => ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ N) (W * h + b)
  obtain ⟨L₁, hL₁_def⟩ : ∃ x : ℝ, x = (2 + 8 * Real.exp 8) * L ^ 3 + 1 := ⟨_, rfl⟩
  have hL₁_ge1 : 1 ≤ L₁ := by rw [hL₁_def]; linarith only [show 0 ≤ (2 + 8 * Real.exp 8) * L ^ 3 by positivity]
  have hf₂_L1 : (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |f₂ h| ≤ L₁ := by
    have hpt : ∀ h ∈ Icc 1 H, |f₂ h| ≤ L₁ := fun h hh => by
      have hhI := mem_Icc.mp hh
      have h1 : |ArithmeticFunction.vonMangoldt (W * h + b)| ≤ 2 * L := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by exact_mod_cast (Nat.add_pos_right (W * h) hb1 : 0 < W * h + b))
            (by exact_mod_cast (by rw [hN_def]; exact Nat.add_le_add_right (Nat.mul_le_mul_left W hhI.2) b : W * h + b ≤ N))).trans hlogN_le)
      have h2 : |lambdaQ (roughQ N) (W * h + b)| ≤ 8 * Real.exp 8 * L ^ 3 := by
        rw [abs_of_nonneg (lambdaQ_nonneg _ _)]
        calc lambdaQ (roughQ N) (W * h + b) ≤ Real.exp 8 * (Real.log (N : ℝ)) ^ 3 := lambdaQ_roughQ_le_exp8_log3 hN16 _
          _ ≤ Real.exp 8 * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlogN_ge, hLpos]) hlogN_le 3) (Real.exp_pos 8).le
          _ = 8 * Real.exp 8 * L ^ 3 := by ring
      have hL_L3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
      calc |f₂ h| ≤ |ArithmeticFunction.vonMangoldt (W * h + b)| + |lambdaQ (roughQ N) (W * h + b)| := abs_sub _ _
        _ ≤ 2 * L + 8 * Real.exp 8 * L ^ 3 := by linarith only [h1, h2]
        _ ≤ L₁ := by rw [hL₁_def, add_mul]; linarith only [hL_L3]
    calc _ ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Icc 1 H, L₁ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = L₁ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hHpos.ne', one_mul]
  obtain ⟨E_exp, hEexp_def⟩ : ∃ x : ℝ, x =
      2 * (W : ℝ) * C_e * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) +
        (Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) / (H : ℝ) := ⟨_, rfl⟩
  have hE_nn : 0 ≤ E_exp := by
    rw [hEexp_def]
    have : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hWpos)
    have : 0 ≤ Real.log (N : ℝ) := by linarith only [hlogN_ge, hLpos]
    positivity
  have hExp_f₂ : ∀ α : ℝ, ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * eR (α * (h : ℝ))‖ ≤ E_exp := by
    rw [hEexp_def]
    have hExp := linear_exp_sum_on_ap hw hH16 (by rwa [hW_prim]) (by rwa [hW_prim]) hc_e hC_e
      fun α => hExpAll (MrtTt2018.primorial w * H + b) (by rwa [hW_prim, ← hN_def]) α
    intro α; simpa only [hW_prim, ← hN_def] using hExp α
  -- Opaque scale tower `L1000, B₀, B₁, B`
  obtain ⟨L1000, hL1000_def⟩ : ∃ x : ℝ, x = ((L ^ 10) ^ 10) ^ 10 := ⟨_, rfl⟩
  have hL1000_ge1 : 1 ≤ L1000 := by rw [hL1000_def]; exact one_le_pow₀ (one_le_pow₀ (one_le_pow₀ hL1))
  have hL_pow_le : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b := fun hab => pow_le_pow_right₀ hL1 hab
  have hL1000_eq : L1000 = L ^ (1000 : ℕ) := by
    rw [hL1000_def]
    calc ((L ^ 10) ^ 10) ^ 10 = L ^ (10 * 10 * 10) := by rw [← pow_mul, ← pow_mul]
      _ = L ^ (1000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have hL1000_sq : L1000 ^ 2 = L ^ (2000 : ℕ) := by
    calc L1000 ^ 2 = (L ^ (1000 : ℕ)) ^ 2 := by rw [hL1000_eq]
      _ = L ^ (1000 * 2) := by rw [← pow_mul L 1000 2]
      _ = L ^ (2000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have hL1000_cu : L1000 ^ 3 = L ^ (3000 : ℕ) := by
    calc L1000 ^ 3 = (L ^ (1000 : ℕ)) ^ 3 := by rw [hL1000_eq]
      _ = L ^ (1000 * 3) := by rw [← pow_mul L 1000 3]
      _ = L ^ (3000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  obtain ⟨B₀, hB₀_def⟩ : ∃ x : ℝ, x = C₀ * L1000 ^ 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁_def⟩ : ∃ x : ℝ, x = B₀ ^ 4 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = B₁ ^ 10 := ⟨_, rfl⟩
  have hB₀10 : (10000000000 : ℝ) ≤ B₀ := by
    rw [hB₀_def]; exact hC₀10.trans (le_mul_of_one_le_right hC₀pos.le (one_le_pow₀ hL1000_ge1))
  have hB₀1 : (1 : ℝ) ≤ B₀ := by linarith only [hB₀10]
  have hB₁10 : (10000000000 : ℝ) ≤ B₁ := by
    rw [hB₁_def]; exact hB₀10.trans (le_self_pow₀ hB₀1 (by norm_num))
  have hB₁1 : (1 : ℝ) ≤ B₁ := by linarith only [hB₁10]
  have hB₁_le_B : B₁ ≤ B := by rw [hB_def]; exact le_self_pow₀ hB₁1 (by norm_num)
  have hB_pos : 0 < B := by linarith only [hB₁10, hB₁_le_B]
  have hB₀_le_B₁ : B₀ ≤ B₁ := by rw [hB₁_def]; exact le_self_pow₀ hB₀1 (by norm_num)
  have hB₀_le_B : B₀ ≤ B := hB₀_le_B₁.trans hB₁_le_B
  have hB₂B : (B₀ ^ 10) ^ 4 ≤ B := by
    rw [hB_def, hB₁_def, ← pow_mul B₀ 10 4, ← pow_mul B₀ 4 10]
  have hC₀_le_B₀ : C₀ ≤ B₀ := by rw [hB₀_def]; exact le_mul_of_one_le_right hC₀pos.le (one_le_pow₀ hL1000_ge1)
  have hB_pow_C : (B ^ 20) ^ pipeExpC d = ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) * L ^ (1600000 * pipeExpC d) := by
    rw [hB_def, hB₁_def, hB₀_def, hL1000_def]; exact pow_tower_B d
  have h2B_pow : (2 * B) ^ (d + 1) = (2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) * L ^ (80000 * (d + 1)) := by
    rw [hB_def, hB₁_def, hB₀_def, hL1000_def]; exact pow_tower_Bohr d
  have hB_ρ0 : B₀⁻¹ ≤ ρ := by
    have hc : ρ_min⁻¹ ≤ C₀ := by rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h1 : ρ_min⁻¹ ≤ B₀ := hc.trans hC₀_le_B₀
    have h2 : B₀⁻¹ ≤ ρ_min := by have := inv_anti₀ (by positivity : 0 < ρ_min⁻¹) h1; rwa [inv_inv] at this
    exact h2.trans hρ_lo
  have hB_ρ : B⁻¹ ≤ ρ := (inv_anti₀ (by linarith only [hB₀10]) hB₀_le_B).trans hB_ρ0
  have hB₁_ρ : B₁⁻¹ ≤ ρ := (inv_anti₀ (by linarith only [hB₀10]) hB₀_le_B₁).trans hB_ρ0
  have hB_dCL : ((d + 1 : ℕ) : ℝ) * latConst (d + 1) ≤ B := by
    have hc : ((d + 1 : ℕ) : ℝ) * latConst (d + 1) ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (hc.trans hC₀_le_B₀).trans hB₀_le_B
  have hB_κ : (3 / κ) ^ S.card ≤ B := by
    have h1 : (3 / κ) ^ S.card ≤ M₀ := by
      rw [hM₀_def]
      exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hκ_min hκ_lo) _).trans
        (pow_le_pow_right₀ ((one_le_div hκ_min).mpr (by linarith only [hκ_min1])) hSd)
    have hc : M₀ ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact h1.trans ((hc.trans hC₀_le_B₀).trans hB₀_le_B)
  have hB_L1 : L₁ / ε_tgt ≤ B := by
    have h1 : (3 + 8 * Real.exp 8) / ε_tgt ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hL3 : L ^ 3 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
    have h1L3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
    have h2 : L₁ / ε_tgt ≤ ((3 + 8 * Real.exp 8) / ε_tgt) * L ^ 3 := by
      rw [hL₁_def, ← mul_div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith only [h1L3]) hε_tgt.le
    have h3 : ((3 + 8 * Real.exp 8) / ε_tgt) * L ^ 3 ≤ B₀ := by
      rw [hB₀_def]; exact mul_le_mul h1 hL3 (by positivity) hC₀pos.le
    exact (h2.trans h3).trans hB₀_le_B
  have hB_P : (B ^ 20) ^ pipeExpC d < (P : ℝ) := by
    have hC1_ge1 : (1 : ℝ) ≤ max (2 * (W : ℝ) * C_e) (Real.log (W : ℝ) + 8 * Real.exp 8 + 1) :=
      le_trans (by linarith only [Real.log_nonneg (by exact_mod_cast hWpos : (1 : ℝ) ≤ (W : ℝ)), Real.exp_pos 8]) (le_max_right _ _)
    have hle : (B ^ 20) ^ pipeExpC d ≤ C_p1 * L ^ K_p1 := by
      rw [hB_pow_C, hCp1_def]
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) hC1_ge1) (hL_pow_le (by omega)) (by positivity) (by positivity)
    have hsq : Real.sqrt (H : ℝ) < (P : ℝ) := by
      have h1 : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hHpos, show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)])
        rwa [Real.sqrt_sq hHpos.le] at this
      have h2 : (H : ℝ) < (P : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega : 0 < M)) hP_lo)
      linarith only [h1, h2]
    exact lt_of_le_of_lt (hle.trans hHe1_p.2) hsq
  have hB_exp : (B ^ 20) ^ pipeExpC d * E_exp ≤ ε_tgt / 8 := by
    have hB20_nn : 0 ≤ (B ^ 20) ^ pipeExpC d := by positivity
    have ht1 : (B ^ 20) ^ pipeExpC d * (2 * (W : ℝ) * C_e * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))) ≤ ε_tgt / 16 := by
      have hle : (B ^ 20) ^ pipeExpC d * (2 * (W : ℝ) * C_e) ≤ C_p1 * L ^ K_p1 := by
        rw [hB_pow_C, hCp1_def, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
          (hL_pow_le (by omega)) (by positivity) (by positivity)
      calc _ = ((B ^ 20) ^ pipeExpC d * (2 * (W : ℝ) * C_e)) * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) := by ring
        _ ≤ (C_p1 * L ^ K_p1) * Real.exp (-c_e * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ ≤ ε_tgt / 16 := hHe1_p.1.trans (min_le_left _ _)
    have ht2 : (B ^ 20) ^ pipeExpC d * ((Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) / (H : ℝ)) ≤ ε_tgt / 16 := by
      have hnum : Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (W : ℝ) + 8 * Real.exp 8 + 1) * L ^ 3 := by
        have hWnn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hWpos)
        have h1 : Real.log (W : ℝ) ≤ Real.log (W : ℝ) * L ^ 3 := le_mul_of_one_le_right hWnn (one_le_pow₀ hL1)
        have h2 : (Real.log (N : ℝ)) ^ 3 ≤ 8 * L ^ 3 :=
          (pow_le_pow_left₀ (by linarith only [hlogN_ge, hLpos]) hlogN_le 3).trans_eq (by ring)
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 8).le
        have h4 : (0 : ℝ) ≤ L ^ 3 := by positivity
        linarith only [h1, h3, h4]
      have hprod : (B ^ 20) ^ pipeExpC d * (Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) ≤ Real.sqrt (H : ℝ) := by
        calc _ ≤ (B ^ 20) ^ pipeExpC d * ((Real.log (W : ℝ) + 8 * Real.exp 8 + 1) * L ^ 3) :=
              mul_le_mul_of_nonneg_left hnum hB20_nn
          _ ≤ C_p1 * L ^ K_p1 := by
              rw [hB_pow_C, hCp1_def]
              have hrearr :
                  (((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d * L ^ (1600000 * pipeExpC d) *
                    ((Real.log (W : ℝ) + 8 * Real.exp 8 + 1) * L ^ 3) =
                  ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d * (Real.log (W : ℝ) + 8 * Real.exp 8 + 1)) * L ^ K_p1 := by
                rw [mul_mul_mul_comm, ← pow_add L (1600000 * pipeExpC d) 3]
              rw [hrearr]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
          _ ≤ Real.sqrt (H : ℝ) := hHe1_p.2
      have hsq_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
      calc (B ^ 20) ^ pipeExpC d * ((Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) / (H : ℝ))
          = ((B ^ 20) ^ pipeExpC d * (Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3)) / (H : ℝ) := by ring
        _ ≤ Real.sqrt (H : ℝ) / (H : ℝ) := div_le_div_of_nonneg_right hprod hHpos.le
        _ = 1 / Real.sqrt (H : ℝ) := by
            have h2 := Real.mul_self_sqrt hHpos.le; field_simp [hHpos.ne', hsq_pos.ne']; linarith only [h2]
        _ ≤ 1 / (16 / ε_tgt) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_ge
        _ = ε_tgt / 16 := by field_simp [hε_tgt.ne']
    rw [hEexp_def, mul_add]; linarith only [ht1, ht2]
  have hBohr_big : 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * Real.sqrt (H : ℝ) ≤ (1 / (2 * B)) ^ (d + 1) * (P : ℝ) := by
    have h1 : 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * B) ^ (d + 1) ≤ Real.sqrt (H : ℝ) := by
      rw [h2B_pow]
      have heq : 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * ((2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) * L ^ (80000 * (d + 1))) =
          C_p2 * L ^ K_p2 := by rw [hCp2_def, ← mul_assoc]
      rw [heq]; exact hHe2_p
    have hHP : (H : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega : 0 < M)) hP_lo))
    have hsq_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have h2B_pos : 0 < (2 * B) ^ (d + 1) := pow_pos (mul_pos two_pos hB_pos) _
    rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ h2B_pos]
    calc 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * Real.sqrt (H : ℝ) * (2 * B) ^ (d + 1)
        = (8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * B) ^ (d + 1)) * Real.sqrt (H : ℝ) := by ring
      _ ≤ Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := mul_le_mul_of_nonneg_right h1 hsq_pos.le
      _ = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      _ ≤ (P : ℝ) := hHP
  -- Cutoff `D_cut = ⌊L1000^3⌋₊`
  obtain ⟨D_cut, hDcut_def⟩ : ∃ x : ℕ, x = ⌊L1000 ^ 3⌋₊ := ⟨_, rfl⟩
  have hDcut_le : (D_cut : ℝ) ≤ L1000 ^ 3 := by rw [hDcut_def]; exact Nat.floor_le (by positivity)
  have hDcut_ge : L1000 ^ 3 / 2 ≤ (D_cut : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L1000 ^ 3)
    rw [← hDcut_def] at hlt
    have h2 : (2 : ℝ) ≤ L1000 ^ 3 := by
      have : (2 : ℝ) ≤ L := by linarith only [hL16]
      rw [hL1000_cu]; exact this.trans (le_self_pow₀ hL1 (by norm_num))
    linarith only [hlt, h2]
  have hDcut_8W : 8 * W ≤ D_cut := by
    have h1 : 16 * (W : ℝ) ≤ L := by
      rw [hLmin_def] at hL_ge
      have hWC : 0 ≤ 8 * (W : ℝ) * C_Mb := by positivity
      exact (le_trans (by linarith only [hWC] : 16 * (W : ℝ) ≤ 8 * (W : ℝ) * C_Mb + 16 * (W : ℝ) + 1)
        ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL_ge))))
    have h2 : L ≤ L1000 ^ 3 := by rw [hL1000_cu]; exact le_self_pow₀ hL1 (by norm_num)
    exact_mod_cast (by push_cast; linarith only [h1, h2, hDcut_ge] : ((8 * W : ℕ) : ℝ) ≤ (D_cut : ℝ))
  have hDcut_1 : 1 ≤ D_cut := by omega
  have hL6000 : L1000 ^ 3 * L1000 ^ 3 = L ^ (6000 : ℕ) := by
    calc L1000 ^ 3 * L1000 ^ 3 = L ^ (3000 : ℕ) * L ^ (3000 : ℕ) := by rw [hL1000_cu]
      _ = L ^ (3000 + 3000) := by rw [← pow_add L 3000 3000]
      _ = L ^ (6000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have hDcut2_H : D_cut * D_cut ≤ H := by
    have h1 : (D_cut : ℝ) * (D_cut : ℝ) ≤ (H : ℝ) := by
      have hsq : L1000 ^ 3 * L1000 ^ 3 ≤ L ^ (6006 : ℕ) := by rw [hL6000]; exact hL_pow_le (by decide)
      have hC1 : (1 : ℝ) ≤ C_tail := by
        rw [hCtail_def]; exact le_trans (by linarith only [show 0 ≤ 64 / ε by positivity]) (le_max_right _ _)
      have h3 : (D_cut : ℝ) * (D_cut : ℝ) ≤ Real.sqrt (H : ℝ) :=
        (mul_le_mul hDcut_le hDcut_le (Nat.cast_nonneg _) (by positivity)).trans
          (hsq.trans ((le_mul_of_one_le_left (by positivity) hC1).trans hHtl_p))
      have h4 : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hHpos, show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)])
        rwa [Real.sqrt_sq hHpos.le] at this
      exact h3.trans h4
    exact_mod_cast h1
  -- Unified Type II trigger
  have hTypeII_run : ∀ {j₁ j₂ ℓ₁ ℓ₂ : ℕ}, j₁ ≤ j₂ → ℓ₁ ≤ ℓ₂ → j₂ ≤ Nat.log 2 N → ℓ₂ ≤ Nat.log 2 N →
      D_cut / 2 ≤ 2 ^ j₁ → D_cut / 2 ≤ 2 ^ ℓ₁ →
      ∀ (α_j β_ℓ : ℕ → ℕ → ℂ),
      (∀ j ∈ Icc j₁ j₂, ∀ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ‖α_j j u‖ ≤ 1) →
      (∀ ℓ ∈ Icc ℓ₁ ℓ₂, ∀ v ∈ Icc (2 ^ ℓ) (2 * 2 ^ ℓ), ‖β_ℓ ℓ v‖ ≤ 1) →
      (c_II / L ^ 9) * (H : ℝ) ≤ ∑ j ∈ Icc j₁ j₂, ∑ ℓ ∈ Icc ℓ₁ ℓ₂,
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖ →
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
        ε_tgt / 4 := by
    intro j₁ j₂ ℓ₁ ℓ₂ hj₁₂ hℓ₁₂ hj₂ hℓ₂ hj₁ hℓ₁ α_j β_ℓ hα hβ hsum_II
    obtain ⟨η_II, hη_def⟩ : ∃ x : ℝ, x = c_II / L ^ 9 := ⟨_, rfl⟩
    have hηII_pos : 0 < η_II := by rw [hη_def]; positivity
    rw [← hη_def] at hsum_II
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge, hLpos]
    have hlogN2 : (Real.log (N : ℝ)) ^ 2 ≤ 4 * L ^ 2 :=
      (pow_le_pow_left₀ hlogN_pos.le hlogN_le 2).trans_eq (by ring)
    have hδ_lb : c_δ / L ^ 11 ≤ min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
      refine le_min ((div_le_self hcδ_pos.le (one_le_pow₀ hL1)).trans hcδ_le1) ?_
      calc c_δ / L ^ 11 ≤ (c_II / (144 * (W : ℝ))) / L ^ 11 := div_le_div_of_nonneg_right hcδ_le2 (by positivity)
        _ = (c_II / L ^ 9) / (36 * (W : ℝ) * (4 * L ^ 2)) := by field_simp [hWposR.ne', hLpos.ne']; ring
        _ ≤ η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
            rw [← hη_def]
            exact div_le_div_of_nonneg_left hηII_pos.le (by positivity) (by nlinarith only [hlogN2, hWposR])
    obtain ⟨p176, hp176⟩ : ∃ x : ℝ, x = L ^ (176 : ℕ) := ⟨_, rfl⟩
    obtain ⟨p194, hp194⟩ : ∃ x : ℝ, x = L ^ (194 : ℕ) := ⟨_, rfl⟩
    have hp176_pos : 0 < p176 := by rw [hp176]; positivity
    have hp194_pos : 0 < p194 := by rw [hp194]; positivity
    have h11_16 : (L ^ 11) ^ 16 = p176 := by rw [hp176, ← pow_mul L 11 16]
    have h176_18 : p176 * L ^ 18 = p194 := by rw [hp176, hp194, ← pow_add L 176 18]
    have hδmin_lb : c_δmin / p194 ≤
        (min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
          (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2) := by
      have hnum : (c_δ / 8) ^ 16 / p176 ≤ (min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 := by
        have h := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hδ_lb (by norm_num : (0 : ℝ) ≤ 8)) 16
        refine (le_of_eq ?_).trans h
        rw [div_div, div_pow, div_pow, mul_pow, h11_16]; ring
      have hden : 729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2 ≤
          (729 * (8 * M₀) ^ 16 * 64) * L ^ 18 := by
        have hM1 : M₀ * (4 * Real.log (P : ℝ)) ≤ (8 * M₀) * L := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogP_le (by norm_num : (0 : ℝ) ≤ 4)) hM₀_pos.le
          linarith only [this, show M₀ * (4 * (2 * L)) = (8 * M₀) * L by ring]
        have h4P : 4 * Real.log ((4 * P : ℕ) : ℝ) ≤ 8 * L := by linarith only [hlog4P_le]
        have h16 : (M₀ * (4 * Real.log (P : ℝ))) ^ 16 ≤ (8 * M₀) ^ 16 * L ^ 16 :=
          (pow_le_pow_left₀ (by positivity) hM1 16).trans_eq (mul_pow _ _ _)
        have h2 : (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2 ≤ 64 * L ^ 2 :=
          (pow_le_pow_left₀ (by positivity) h4P 2).trans_eq (by ring)
        calc _ ≤ 729 * ((8 * M₀) ^ 16 * L ^ 16) * (64 * L ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h16 (by norm_num)) h2 (by positivity) (by positivity)
          _ = (729 * (8 * M₀) ^ 16 * 64) * (L ^ 16 * L ^ 2) := by ring
          _ = (729 * (8 * M₀) ^ 16 * 64) * L ^ 18 := by rw [← pow_add]
      have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hPp.one_lt)
      have hlog4P_pos : 0 < Real.log ((4 * P : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by have := hPp.two_le; omega : 1 < 4 * P))
      calc c_δmin / p194 = ((c_δ / 8) ^ 16 / p176) / ((729 * (8 * M₀) ^ 16 * 64) * L ^ 18) := by
            rw [hcδmin_def, ← h176_18]; field_simp [hp176_pos.ne', hLpos.ne', hM₀_pos.ne']
        _ ≤ _ := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hbd_cut : 128 * (W : ℝ) ^ 2 * (9 * (Real.log (N : ℝ)) ^ 2) / η_II ≤ (D_cut : ℝ) := by
      have h1 : 128 * (W : ℝ) ^ 2 * 36 / c_II ≤ L := by
        rw [hLmin_def] at hL_ge
        exact le_trans (by linarith only [] : 128 * (W : ℝ) ^ 2 * 36 / c_II ≤ 128 * (W : ℝ) ^ 2 * 36 / c_II + 1)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)))
      have h2 : L ^ 12 ≤ L1000 ^ 3 / 2 := by
        have hL2 : 2 * L ^ 12 ≤ L ^ 13 := by
          rw [pow_succ' L 12]; exact mul_le_mul_of_nonneg_right (by linarith only [hL16]) (by positivity)
        have hL3 : L ^ 13 ≤ L1000 ^ 3 := by rw [hL1000_cu]; exact hL_pow_le (by decide)
        linarith only [hL2, hL3]
      calc 128 * (W : ℝ) ^ 2 * (9 * (Real.log (N : ℝ)) ^ 2) / η_II
          ≤ 128 * (W : ℝ) ^ 2 * (9 * (4 * L ^ 2)) / (c_II / L ^ 9) := by
            rw [hη_def]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN2 (by norm_num)) (by positivity)) (by positivity)
        _ = (128 * (W : ℝ) ^ 2 * 36 / c_II) * L ^ 11 := by field_simp [hcII_pos.ne', hLpos.ne']; ring
        _ ≤ L * L ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = L ^ 12 := by rw [← pow_succ']
        _ ≤ L1000 ^ 3 / 2 := h2
        _ ≤ (D_cut : ℝ) := hDcut_ge
    have hB₂_δmin : (((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
        (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2))⁻¹) ≤ B₀ := by
      have h1 := inv_anti₀ (by positivity : 0 < c_δmin / p194) hδmin_lb
      rw [inv_div c_δmin p194, div_eq_mul_inv p194 c_δmin, mul_comm p194] at h1
      have hc : c_δmin⁻¹ ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have hL : p194 ≤ L1000 ^ 2 := by rw [hp194, hL1000_sq]; exact hL_pow_le (by decide)
      exact h1.trans (by rw [hB₀_def]; exact mul_le_mul hc hL hp194_pos.le hC₀pos.le)
    have hB₂_δ : (min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)))⁻¹ ≤ B₀ := by
      have h1 := inv_anti₀ (by positivity : 0 < c_δ / L ^ 11) hδ_lb
      rw [inv_div c_δ (L ^ 11), div_eq_mul_inv (L ^ 11) c_δ, mul_comm (L ^ 11)] at h1
      have hc : c_δ⁻¹ ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have hL : L ^ 11 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
      exact h1.trans (by rw [hB₀_def]; exact mul_le_mul hc hL (by positivity) hC₀pos.le)
    have hB₂_ρ : ρ⁻¹ ≤ B₀ := by
      have h1 := inv_anti₀ (by positivity : 0 < B₀⁻¹) hB_ρ0; rwa [inv_inv] at h1
    have hB₂_CMK : max 1 (144 * (M : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ 2 / η_II) ≤ B₀ := by
      refine max_le hB₀1 ?_
      have hc : 576 * (M : ℝ) * (W : ℝ) / c_II ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have hL : L ^ 11 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
      calc 144 * (M : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ 2 / η_II
          ≤ 144 * (M : ℝ) * (W : ℝ) * (4 * L ^ 2) / (c_II / L ^ 9) := by
            rw [hη_def]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN2 (by positivity)) (by positivity)
        _ = (576 * (M : ℝ) * (W : ℝ) / c_II) * L ^ 11 := by field_simp [hcII_pos.ne', hLpos.ne']; ring
        _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hc hL (by positivity) hC₀pos.le
    have hB₂_eps : (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4 ≤ B₀ := by
      have hc : (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * 16 ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hP4 : (Real.log (P : ℝ)) ^ 4 ≤ 16 * L ^ 4 :=
        (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hPp.pos)) hlogP_le 4).trans_eq (by ring)
      have hL : L ^ 4 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
      calc _ ≤ (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * (16 * L ^ 4) := mul_le_mul_of_nonneg_left hP4 (by positivity)
        _ = ((16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * 16) * L ^ 4 := by ring
        _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hc hL (by positivity) hC₀pos.le
    have hMb_big : max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) /
        ((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
          (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12) /
        min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2))) ≤ (((D_cut / 2) / W : ℕ) : ℝ) := by
      obtain ⟨p2328, hp2328⟩ : ∃ x : ℝ, x = L ^ (2328 : ℕ) := ⟨_, rfl⟩
      obtain ⟨p2339, hp2339⟩ : ∃ x : ℝ, x = L ^ (2339 : ℕ) := ⟨_, rfl⟩
      have hp2328_pos : 0 < p2328 := by rw [hp2328]; positivity
      have h194_12 : p194 ^ 12 = p2328 := by rw [hp194, hp2328, ← pow_mul L 194 12]
      have h2328_11 : p2328 * L ^ 11 = p2339 := by rw [hp2328, hp2339, ← pow_add L 2328 11]
      have h2339_pos : 0 < p2339 := by rw [hp2339]; positivity
      have h1 : (10000000000000000 : ℝ) /
          ((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
            (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12 ≤
          (10000000000000000 : ℝ) / c_δmin ^ 12 * p2328 := by
        refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) hδmin_lb 12)).trans_eq ?_
        rw [div_pow, div_div_eq_mul_div, h194_12]; ring
      have h2 : max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) /
          ((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
            (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12) /
          min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2))) ≤ C_Mb * p2339 := by
        calc _ ≤ max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) / c_δmin ^ 12 * p2328) / (c_δ / L ^ 11)) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (by positivity) hδ_lb) (by positivity)
          _ = C_Mb * (p2328 * L ^ 11) := by rw [hCMb_def]; field_simp [hcδmin_pos.ne', hcδ_pos.ne', hLpos.ne']
          _ = C_Mb * p2339 := by rw [h2328_11]
      have h3 : L1000 ^ 3 / (8 * (W : ℝ)) ≤ (((D_cut / 2) / W : ℕ) : ℝ) := by
        have hdm1 : D_cut ≤ 2 * (D_cut / 2) + 1 := by omega
        have hdm2 : D_cut / 2 ≤ W * ((D_cut / 2) / W) + W := by
          have := Nat.div_add_mod (D_cut / 2) W; have := Nat.mod_lt (D_cut / 2) hWpos; omega
        have hD_le : (D_cut : ℝ) ≤ 2 * (W : ℝ) * (((D_cut / 2) / W : ℕ) : ℝ) + 2 * (W : ℝ) + 1 := by
          have h2m := Nat.mul_le_mul_left 2 hdm2
          have : D_cut ≤ 2 * W * ((D_cut / 2) / W) + 2 * W + 1 := by linarith only [hdm1, h2m]
          exact_mod_cast this
        have hW4 : 2 * (W : ℝ) + 1 ≤ (D_cut : ℝ) / 2 := by
          have h1 : 8 * (W : ℝ) ≤ (D_cut : ℝ) := by exact_mod_cast hDcut_8W
          have h2 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
          linarith only [h1, h2]
        rw [div_le_iff₀ (by positivity)]
        linarith only [hD_le, hW4, hDcut_ge]
      have h4 : C_Mb * p2339 ≤ L1000 ^ 3 / (8 * (W : ℝ)) := by
        have hL_Mb : 8 * (W : ℝ) * C_Mb ≤ L := by
          rw [hLmin_def] at hL_ge
          exact le_trans (by linarith only [hWposR] : _ ≤ 8 * (W : ℝ) * C_Mb + 16 * (W : ℝ) + 1)
            ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)))
        rw [le_div_iff₀ (by positivity)]
        calc C_Mb * p2339 * (8 * (W : ℝ)) = (8 * (W : ℝ) * C_Mb) * p2339 := by ring
          _ ≤ L * p2339 := mul_le_mul_of_nonneg_right hL_Mb h2339_pos.le
          _ = L ^ (2340 : ℕ) := by rw [hp2339, ← pow_succ' L 2339]
          _ ≤ L1000 ^ 3 := by rw [hL1000_cu]; exact hL_pow_le (by decide)
      exact h2.trans (h4.trans h3)
    exact dyadic_boxes_to_corr_le hPp hH16 hM hP_lo hP_hi hWpos hb1 hb hN_def hX₀ hPNT hDcut_8W S hSd
      hρ hρc hκ0 hκ_hi hρ_supp hρ_hi hφ t f₂ hL₁_ge1 hE_nn hε_tgt hf₂_L1 hExp_f₂ hB₀10 hB₂B hB_ρ hB_dCL
      hB_κ hB_L1 hB_P hB_exp ψ hM₀_ge1 hψ_b hψ_supp hψ_L1 hj₁₂ hℓ₁₂ hj₂ hℓ₂ hj₁ hℓ₁ α_j β_ℓ hα hβ
      hηII_pos hsum_II hbd_cut hB₂_δmin hB₂_δ hB₂_ρ hB₂_CMK hB₂_eps hMb_big hBohr_big
  -- Unified Small-d Type I trigger
  have hTypeI_run : ∀ {D₁ : ℕ}, 1 ≤ D₁ → D₁ ≤ D_cut * D_cut →
      ∀ (wt_bd : ℕ → ℝ) {W_max η_I : ℝ}, 1 ≤ W_max → W_max ≤ 4 * L → 0 < η_I → c_II / L ^ 3 ≤ η_I →
      (∀ r ∈ Icc 1 D₁, wt_bd r ≤ W_max) → ∀ (lo hi : ℕ → ℕ),
      η_I * (H : ℝ) ≤ ∑ r ∈ Icc 1 D₁, wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ →
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
        ε_tgt / 4 := by
    intro D₁ hD₁1 hD₁_sq wt_bd W_max η_I hWmax hWmax_le hηI hηI_lb hwt_le lo hi hsum_I
    have hlogD : 1 + Real.log (D₁ : ℝ) ≤ 6001 * L := by
      have hD1_L : (D₁ : ℝ) ≤ L ^ (6000 : ℕ) :=
        (by exact_mod_cast hD₁_sq : (D₁ : ℝ) ≤ (D_cut : ℝ) * (D_cut : ℝ)).trans
          ((mul_le_mul hDcut_le hDcut_le (Nat.cast_nonneg _) (by positivity)).trans_eq hL6000)
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hD₁1) hD1_L
      rw [Real.log_pow] at h1
      have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith only [])
      push_cast at h1; linarith only [h1, hlogL, hL1]
    have hfac : W_max * (1 + Real.log (D₁ : ℝ)) / η_I ≤ (25000 / c_II) * L ^ 5 := by
      calc W_max * (1 + Real.log (D₁ : ℝ)) / η_I
          ≤ (4 * L) * (6001 * L) / (c_II / L ^ 3) :=
            div_le_div₀ (by positivity) (mul_le_mul hWmax_le hlogD (by positivity) (by positivity))
              (by positivity) hηI_lb
        _ = (24004 / c_II) * L ^ 5 := by field_simp [hcII_pos.ne', hLpos.ne']; ring
        _ ≤ (25000 / c_II) * L ^ 5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hcII_pos.le) (by positivity)
    have hC_I : 50000 * max M₀ (M : ℝ) / c_II ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hL5 : L ^ 5 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
    have hB₁_Mδ : 2 * M₀ * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₁ := by
      have h1 : 2 * M₀ * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₀ := by
        rw [mul_div_assoc]
        calc 2 * M₀ * (W_max * (1 + Real.log (D₁ : ℝ)) / η_I)
            ≤ 2 * max M₀ (M : ℝ) * ((25000 / c_II) * L ^ 5) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hfac (by positivity) (by positivity)
          _ = (50000 * max M₀ (M : ℝ) / c_II) * L ^ 5 := by ring
          _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hC_I hL5 (by positivity) hC₀pos.le
      exact h1.trans (by rw [hB₁_def]; exact le_self_pow₀ hB₀1 (by norm_num))
    have hB₁_P : 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₁ := by
      have h1 : 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₀ := by
        rw [mul_div_assoc]
        calc 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ)) / η_I)
            ≤ 2 * max M₀ (M : ℝ) * ((25000 / c_II) * L ^ 5) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hfac (by positivity) (by positivity)
          _ = (50000 * max M₀ (M : ℝ) / c_II) * L ^ 5 := by ring
          _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hC_I hL5 (by positivity) hC₀pos.le
      exact h1.trans (by rw [hB₁_def]; exact le_self_pow₀ hB₀1 (by norm_num))
    have hB₁_d : (4 : ℝ) ^ (d + 1) * (D₁ : ℝ) ≤ B₁ := by
      have hc4 : (4 : ℝ) ^ (d + 1) ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hD1_le : (D₁ : ℝ) ≤ L1000 ^ 6 :=
        (by exact_mod_cast hD₁_sq : (D₁ : ℝ) ≤ (D_cut : ℝ) * (D_cut : ℝ)).trans
          ((mul_le_mul hDcut_le hDcut_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))
      calc (4 : ℝ) ^ (d + 1) * (D₁ : ℝ) ≤ C₀ * L1000 ^ 6 := mul_le_mul hc4 hD1_le (Nat.cast_nonneg _) hC₀pos.le
        _ ≤ C₀ ^ 4 * L1000 ^ 8 := mul_le_mul (le_self_pow₀ hC₀1 (by norm_num))
            (pow_le_pow_right₀ hL1000_ge1 (by norm_num)) (by positivity) (by positivity)
        _ = B₁ := by rw [hB₁_def, hB₀_def]; ring
    exact weighted_ap_small_d_to_corr_le hPp hH16 hM hP_lo hP_hi hWpos hb hbcop S hSd hρ hρc hκ0 hκ_hi
      hρ_supp hρ_hi hφ t f₂ hL₁_ge1 hE_nn hε_tgt hf₂_L1 hExp_f₂ hB₁10 hB_def.symm.le hB_ρ hB_dCL hB_κ hB_L1
      hB_P hB_exp ψ hM₀_pos hψ_b hψ_supp hψ_L1 hD₁1 (hD₁_sq.trans hDcut2_H) wt_bd hWmax hηI hwt_le
      lo hi hsum_I hB₁_Mδ hB₁_P hB₁_ρ hB₁_d
  by_contra hgt; push Not at hgt
  have hgt' : ε < ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
      ((ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ N) (W * h + b) : ℝ) : ℂ) *
        ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    simpa only [ψ, Complex.ofReal_natCast] using hgt

  have hf₂_gt : 3 * ε / 4 <
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ :=
    lt_trans (by linarith only [hε] : 3 * ε / 4 < ε) hgt'
  have hsplit_cases :
      ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (lambdaQ (roughQ N) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ ∨
      ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    by_contra hboth; push Not at hboth
    have heq :
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ N) (W * h + b) : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) =
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) -
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQ (roughQ N) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun h _ => by push_cast; ring
    have htr := norm_sub_le
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQ (roughQ N) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
    rw [heq] at hgt'; linarith only [hgt', htr, hboth.1, hboth.2, hε]
  suffices hcontra :
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
        ε_tgt / 4 by
    rw [hεt_def] at hcontra; linarith only [hf₂_gt, hcontra]
  rcases hsplit_cases with hCase1 | hCase2

  · obtain ⟨hwt_b, hwt_supp, hsand, -⟩ := hFL N w b hN16 hwQ (by rwa [hW_prim])
    have hDcut_sq : (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε) ≤ Real.sqrt (H : ℝ) := by
      have h1 : 32 * (W : ℝ) * Real.exp 8 / ε ≤ C_tail := by
        rw [hCtail_def]
        have hWε : 0 < (W : ℝ) * Real.exp 8 / ε := by positivity
        have h32 : 32 * (W : ℝ) * Real.exp 8 / ε = 32 * ((W : ℝ) * Real.exp 8 / ε) := by ring
        have h128 : 128 * (W : ℝ) * Real.exp 8 / ε = 128 * ((W : ℝ) * Real.exp 8 / ε) := by ring
        exact (by linarith only [hWε, h32, h128] :
          32 * (W : ℝ) * Real.exp 8 / ε ≤ 128 * (W : ℝ) * Real.exp 8 / ε + 1).trans (le_max_left _ _)
      have h2 : L1000 ^ 3 * L ^ 3 ≤ L ^ (6006 : ℕ) := by
        rw [hL1000_cu, ← pow_add L 3000 3]; exact hL_pow_le (by decide)
      calc (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε)
          = (32 * (W : ℝ) * Real.exp 8 / ε) * ((D_cut : ℝ) * L ^ 3) := by ring
        _ ≤ C_tail * (L1000 ^ 3 * L ^ 3) := mul_le_mul h1 (mul_le_mul_of_nonneg_right hDcut_le (by positivity))
            (by positivity) hCtail_pos.le
        _ ≤ C_tail * L ^ (6006 : ℕ) := mul_le_mul_of_nonneg_left h2 hCtail_pos.le
        _ ≤ Real.sqrt (H : ℝ) := hHtl_p
    have hfl_err' : (H : ℝ)⁻¹ * ∑ n ∈ Icc 1 H,
        (sieveTypeI ((Ioc w (roughQ N)).filter Nat.Prime)
          (brunWtUpper ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N))) (W * n + b) -
         sieveTypeI ((Ioc w (roughQ N)).filter Nat.Prime)
          (brunWtLower ((Ioc w (roughQ N)).filter Nat.Prime) (brunK (roughQ N) (sieveD N))) (W * n + b)) ≤

        ε / (16 * (W : ℝ)) := by rw [hN_def]; exact hGap
    exact lambdaQ_case_to_corr_le hWpos hW_prim hH16 hb1 hb hN_def hDcut_1 hDcut2_H hlogNL hSieve hL16 hε
      hcII_pos hcII_le1 hDcut_sq ψ φ t hψ_b hF_ap_le1 hCase1
      (fun d => (hwt_b d).1) (fun d hd => hwt_supp d (Or.inl hd))
      (fun n => by simpa only [hW_prim] using hsand n)
      hfl_err'
      hTypeI_run hTypeII_run
  · have hS0_bd : (D_cut : ℝ) * (2 * L) ≤ (ε / 32) * (H : ℝ) := by
      have hC64 : 64 / ε ≤ C_tail := by
        rw [hCtail_def]; exact (by linarith only [] : 64 / ε ≤ 64 / ε + 1).trans (le_max_right _ _)
      have hL_p : L1000 ^ 3 * L ≤ L ^ (6006 : ℕ) := by
        rw [hL1000_cu, ← pow_succ L 3000]; exact hL_pow_le (by decide)
      have hsq : (D_cut : ℝ) * (2 * L) * (32 / ε) ≤ Real.sqrt (H : ℝ) := by
        calc _ = (64 / ε) * ((D_cut : ℝ) * L) := by ring
          _ ≤ C_tail * L ^ (6006 : ℕ) :=
              mul_le_mul hC64 ((mul_le_mul_of_nonneg_right hDcut_le hLpos.le).trans hL_p) (by positivity) hCtail_pos.le
          _ ≤ Real.sqrt (H : ℝ) := hHtl_p
      have hsqH : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hHpos, show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)])
        rwa [Real.sqrt_sq hHpos.le] at this
      rw [show (ε / 32) * (H : ℝ) = (H : ℝ) / (32 / ε) by field_simp [hε.ne'], le_div_iff₀ (by positivity)]
      exact hsq.trans hsqH

    have hL_sq_T : 300000 * (W : ℝ) / ε ≤ L ^ 2 := by
      have h1 : Real.sqrt (300000 * (W : ℝ) / ε) ≤ L := by
        rw [hLmin_def] at hL_ge
        exact (by linarith only [] : _ ≤ 1 + Real.sqrt (300000 * (W : ℝ) / ε)).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)))
      have hmul := mul_le_mul h1 h1 (Real.sqrt_nonneg _) hLpos.le
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hmul
    exact vonMangoldt_case_to_corr_le hWpos hH16 hb1 hb hN_def hDcut_1 hDcut2_H hL16 hlogN_ge hlogNL
      hε hcII_pos hcII_le2 hS0_bd hL_sq_T ψ φ t hF_ap_le1 hCase2 hTypeI_run hTypeII_run

end

end BilateralAnchor
