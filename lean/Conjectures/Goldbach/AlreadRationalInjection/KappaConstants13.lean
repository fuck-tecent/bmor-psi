import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants6
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants8
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants9
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants10

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
逐层估计辅助常数，累积各步骤的幂塔开销。
-/

/- P.M92155 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
set_option maxHeartbeats 1600000 in
/-- 若某个线性形式在给定向量上消失，直接取其核。其余情形取对数，使用逐次极小值和高度界。 -/
theorem submodZMod_72 : ArithRothCond_53 := by
  intro G C₃ C₇ Cₛ naturalAux_49 hMin hMk dualNumber_36 hSc hSP argumentAux_4 n R d t hn K _ _ hd L T infinitePlaceAux_42 submoduleZMod_2 hF x hx hlhs hA
  obtain ⟨hHs, hBaseChangeEq_2, arithmeticAllDegreesForm, -, -, -, hHfv_12, hValEqEq_2⟩ := heightLogHeight_2
  by_cases hD0 : (∃ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (submoduleZMod_2 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, hvAux, i, h0⟩
    · exact ⟨infinitePlaceAux_42 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨submoduleZMod_2 v i, (hF.2 v hvAux).ne_zero i, h0⟩
  right
  push Not at hD0
  obtain ⟨hI, hT⟩ := hD0
  have hn0Aux : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (infinitePlaceAux_42 w₀ ⟨0, hn0Aux⟩)
  have hDPos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, cardAux_125, hL0Aux, permAux_12⟩ := hHfv_12 K n R L T
  obtain ⟨hrel0, finrankBound_20⟩ := arithmeticAllDegreesForm K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hDPos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0Aux
  have hCardLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhh' : prodMemF L T = 1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) := rfl
  obtain ⟨m, hm, hInt, log153⟩ := hSc n R d K hd L
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have hHLEq : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have hByEq_79 : IsIntegralHouseCond L' h₁ := by
    intro r j
    rw [hHLEq, hh₁]
    exact hInt r j
  have hByEq_84 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hMulEqBy_28 : h₁ ≤ (Cₛ n R d : ℝ) * prodMemF L T := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  have hLogEq_82 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact log153 r
  have hMinpolyEq : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hLinearIndependentGt : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (hMinpolyEq _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames L' T infinitePlaceAux_42 submoduleZMod_2 := ⟨fun w => hLinearIndependentGt _ (hF.1 w), fun v hvAux => hLinearIndependentGt _ (hF.2 v hvAux)⟩
  obtain ⟨μ, hμ, hValuePos_29, finsuppWeight_36, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (naturalAux_49 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have etaleAux_15 : c ≤ (naturalAux_49 d : ℝ) * prodMemF L T := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at finsuppWeight_36
  rw [← hx', ← hc] at hμf
  have hMulNeZeroDistinct : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have hMapMulDistinct_2 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact hValuePos_29 j
  have hElim : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (infinitePlaceAux_42 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hElim]
    exact mul_ne_zero (mul_ne_zero (hMinpolyEq _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (submoduleZMod_2 v i) ⬝ᵥ x' ≠ 0 := fun v hvAux i => by
    rw [hElim]
    exact mul_ne_zero (mul_ne_zero (hMinpolyEq _) hμ) (hT v hvAux i)
  have hLhs : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x' ≠ 0 := fun v hvAux i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v hvAux i)
  have hgx' : affHt x' = affHt x := by
    rw [hx']
    exact hHs K n x μ hμ
  have hLhsEq : lhs L T infinitePlaceAux_42 submoduleZMod_2 x' = lhs L T infinitePlaceAux_42 submoduleZMod_2 x := by
    rw [hx']
    exact hBaseChangeEq_2 K n R L T infinitePlaceAux_42 submoduleZMod_2 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have smSpan52 : x' ∈ weierstrassPE (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) a := by
    rw [ha]
    exact xMemInfMatrix L' T infinitePlaceAux_42 submoduleZMod_2 (fun r j => (hByEq_79 r j).1) hMapMulDistinct_2 hT'
  have hbnImpl : infinitePlaceExp (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) b x' = 1 := by
    rw [hb]
    exact infMatrixEqOne L' T infinitePlaceAux_42 submoduleZMod_2 hn0Aux hI'
  have hLogLeAdd_2 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hLogEqBy_57 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affHt x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := expBound_18 w (fun j => (hByEq_79 r j).2) x'
      have h2 := finsuppWeight_36 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affHt x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, hCard4⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have hByEq_35 : 0 ≤ S₀ := by
    rw [hCard4]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affHt x + S₀ := by
    rw [hB, hCard4]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) hCardLeR
    linarith
  have hbSAux : ∀ w i, b w i ≤ affHt x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have hadmissible : -infinitePlaceMult_3 (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) a b ≤ d * (R * affHt x + S₀) := by
    have h1 := infMatrixLeFinrank L' T infinitePlaceAux_42 submoduleZMod_2 hF' (fun r j => (hByEq_79 r j).1) hMapMulDistinct_2 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affHt x + S₀) := by
          rw [hB, hCard4]
          ring
  obtain ⟨xs, lam, hsmImpl⟩ := hMin n R K L' T infinitePlaceAux_42 submoduleZMod_2 hF' a b
  obtain ⟨hlpAux, hlm⟩ := hValEqEq_2 K n R L' T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl
  have hli : LinearIndependent K xs := hsmImpl.1
  have htop : maxIdealMem xs n = ⊤ := topEq_15 hli
  obtain ⟨mvPA, hk0Aux, hMvPoly_34⟩ : ∃ mvPA, x' ∈ maxIdealMem xs mvPA ∧ ∀ k < mvPA, x' ∉ maxIdealMem xs k := by
    classical
    have hex : ∃ k, x' ∈ maxIdealMem xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hOneLeMvPoly : 1 ≤ mvPA := by
    rcases Nat.eq_zero_or_pos mvPA with h0 | h0
    · rw [h0, botEq_13, Submodule.mem_bot] at hk0Aux
      exact absurd hk0Aux hMulNeZeroDistinct
    · exact h0
  have hMvPolyLeN : mvPA ≤ n := by
    by_contra hcon
    push Not at hcon
    exact hMvPoly_34 n hcon (by rw [htop]; exact Submodule.mem_top)
  have hLamLeOne_2 : lam ⟨mvPA - 1, by omega⟩ ≤ 1 := by
    have h1 := (hsmImpl.2 ⟨mvPA - 1, by omega⟩).2.2 x' smSpan52 (hMvPoly_34 (mvPA - 1) (by omega))
    rwa [hbnImpl] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + naturalAux_49 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have hMatrixNonneg : (kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold kappa38
    push_cast
    ring
  obtain ⟨hMPos, hAddEqBy_4, hGLeM, hPowNonneg_8, hZM⟩ := powNonneg_3 (C₃ n R d) (C₇ n R d) (Cₛ n R d) (naturalAux_49 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at hGLeM hPowNonneg_8 hZM
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have hRecInlEqCastNonneg : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have frameAux_4 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have valuationSubringAux_119 : (0 : ℝ) ≤ prodMemF L T := by linarith
  have modA : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * prodMemF L T ≤ (kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t : ℝ) * prodMemF L T := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [hMatrixNonneg]; linarith) valuationSubringAux_119
  have hsS : logDiscr_5 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * prodMemF L T := by
    have e : logDiscr_5 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    rw [e]
    linarith
  have hLogDiscrEqBy : logDiscr_5 K h₁ + Real.log (idealAbsNorm T) + S₀ ≤ M * prodMemF L T := by
    have e : logDiscr_5 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have i1A : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * prodMemF L T + Cₛ n R d * prodMemF L T + naturalAux_49 d * prodMemF L T) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * prodMemF L T := le_mul_of_one_le_right (by linarith) permAux_12
      linarith
    have i2A : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + naturalAux_49 d)) * prodMemF L T ≤ M * prodMemF L T :=
      mul_le_mul_of_nonneg_right hAddEqBy_4 valuationSubringAux_119
    have i3A : 1 + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) ≤ prodMemF L T := by
      rw [hhh']
      linarith
    have i4A : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + naturalAux_49 d)) * prodMemF L T =
        prodMemF L T + Cₛ n R d * prodMemF L T + R * (n * prodMemF L T + Cₛ n R d * prodMemF L T + naturalAux_49 d * prodMemF L T) := by
      ring
    rw [e, hCard4]
    linarith
  have hFieldTermLeMul : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (logDiscr_5 K h₁ + Real.log (idealAbsNorm T) + S₀) ≤ affHt x := by
    rw [← hg]
    have i1A : g * (logDiscr_5 K h₁ + Real.log (idealAbsNorm T) + S₀) ≤ g * (M * prodMemF L T) :=
      mul_le_mul_of_nonneg_left hLogDiscrEqBy hg0
    have i2A := modA (g * M) hGLeM
    have i3A : g * (M * prodMemF L T) = g * M * prodMemF L T := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos hn0Aux 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos hn0Aux 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hCoeffNeMapZero : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have ht0Aux : (t : ℝ) + 1 ≠ 0 := by positivity
  have hAddDistinct_2 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have hPowNePowNeZero_3 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, mvPA ≤ k ∧
      affHt x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    obtain ⟨k, hk, hLogEqBy_27, hMatBd⟩ := hE
    have hk1Aux : 1 ≤ k := le_trans hOneLeMvPoly hLogEqBy_27
    have hω := argumentAux_4 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ hByEq_79 hByEq_84 T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl (affHt x) S₀ hByEq_35 hbSAux hadmissible k hk hk1Aux hMatBd
      hFieldTermLeMul
    rw [hu₁] at hω
    rw [hs₁] at hMatBd
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affHt x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affHt (dim4 (castLEAux xs k hk.le)) ≤
        affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω hRecInlEqCastNonneg
    have e3A : (C₇ n R d : ℝ) * logDiscr_5 K h₁ < affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have i1A : (C₇ n R d : ℝ) * logDiscr_5 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * prodMemF L T) :=
        mul_le_mul_of_nonneg_left hsS h7
      have i2A := mul_le_mul_of_nonneg_right i1A
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have i4A := modA _ hPowNonneg_8
      linarith
    have dualNumber_35 := dualNumber_36 n R d K hd L' h₁ hByEq_79 hByEq_84 T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl k hk hk1Aux
      (by linarith)
    refine ⟨maxIdealMem xs k, castLEMembershipCastLEInjective L hli hk hk1Aux ?_, ?_⟩
    · have e := submodEq_42 L hMinpolyEq (dim4 (castLEAux xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact dualNumber_35
    · have h1 : x' ∈ maxIdealMem xs k := submodSpanMonoLe xs hLogEqBy_27 hk0Aux
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    exfalso
    push Not at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affHt x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    have hq0Aux : 0 ≤ q := by
      rw [hq']
      exact div_nonneg finrankBound_20 hq.le
    have hEImpl : ∀ k (hk : k < n), mvPA ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q := by
      intro k hk hLogEqBy_27
      have := hE k hk hLogEqBy_27
      rwa [hs₁, ← hq'] at this
    have hsum := logLeMul_4 lam hlpAux hlm hOneLeMvPoly hMvPolyLeN (fun _ => hLamLeOne_2) hq0Aux hEImpl
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affHt x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have hkeyAux : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have hmkImpl := hMk n R d K hd L' h₁ hByEq_79 hByEq_84 T infinitePlaceAux_42 submoduleZMod_2 hF' a b xs lam hsmImpl
    rw [Real.log_prod (fun j _ => (hlpAux j).ne')] at hmkImpl
    have hmk' := (abs_le.mp hmkImpl).1
    have hdSImpl : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤ d * (ε' / 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans hkeyAux) (by linarith)
    have hV := infMatrixLeLog L L' m hHLEq T infinitePlaceAux_42 submoduleZMod_2 hMulNeZeroDistinct hMapMulDistinct_2 hm hLogEq_82 hLhs hT''
    rw [← ha, ← hb, hd] at hV
    have hd0Aux : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hrel : Real.log (relativeLogHeight x) = d * affHt x := by
      have e : affHt x = Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ) := rfl
      rw [e, hd]
      field_simp
    have hLogEqMulPos : 0 < lhs L T infinitePlaceAux_42 submoduleZMod_2 x' := lhsPosAux L T infinitePlaceAux_42 submoduleZMod_2 hMulNeZeroDistinct hLhs hT''
    have hL1Aux : Real.log (lhs L T infinitePlaceAux_42 submoduleZMod_2 x') ≤ -(n * (d * affHt x)) - d * ε' := by
      have h1 := Real.log_le_log hLogEqMulPos (hLhsEq.symm ▸ hlhs)
      rw [Real.log_rpow hrel0, hrel] at h1
      have e : -((n : ℝ) + 1 / ((t : ℝ) + 1)) * ((d : ℝ) * affHt x) =
          -(n * (d * affHt x)) - d * ε' := by
        rw [hε']
        ring
      linarith
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infiniteNormPos w hMulNeZeroDistinct) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') ≤ d * affHt x + c := by
      have h1 : Real.log (relativeLogHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') := by
        unfold relativeLogHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infiniteNormPos w hMulNeZeroDistinct) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight x') = d * affHt x := by
        have e : affHt x' = Real.log (relativeLogHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have hnW := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have j1A : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * prodMemF L T) := by
      have i1A := mul_le_mul_of_nonneg_left hsS h3
      have i2A : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * prodMemF L T ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * prodMemF L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have j2A : (n : ℝ) * c ≤ d * ((n : ℝ) * naturalAux_49 d * prodMemF L T) := by
      have i1A := mul_le_mul_of_nonneg_left etaleAux_15 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have i2A : (n : ℝ) * naturalAux_49 d * prodMemF L T ≤ d * ((n : ℝ) * naturalAux_49 d * prodMemF L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hValGtPS : (n : ℝ) * Real.log (idealAbsNorm T) ≤ d * ((n : ℝ) * prodMemF L T) := by
      have h1 : Real.log (idealAbsNorm T) ≤ prodMemF L T := by
        rw [hhh']
        linarith
      have i1A := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have i2A : (n : ℝ) * prodMemF L T ≤ d * ((n : ℝ) * prodMemF L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hPSGt : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * prodMemF L T) := by
      have i1A := mul_le_mul_of_nonneg_left hMulEqBy_28 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    have hZImpl : (d : ℝ) * (ε' / 2) ≤ d * (prodMemF L T * ((n : ℝ) * (naturalAux_49 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by
      have e : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * prodMemF L T) +
          d * ((n : ℝ) * naturalAux_49 d * prodMemF L T) + d * ((n : ℝ) * prodMemF L T) +
          d * ((n : ℝ) * Cₛ n R d * prodMemF L T) = d * (prodMemF L T * ((n : ℝ) * (naturalAux_49 d + Cₛ n R d + 1) +
            (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by ring
      have e2 : (n : ℝ) * (d * affHt x + c) = n * (d * affHt x) + n * c := by ring
      linarith
    have hZ' := le_of_mul_le_mul_left hZImpl (by linarith : (0 : ℝ) < d)
    have hH : affHt x ≤ 2 * ((t : ℝ) + 1) * ((n : ℝ) * (naturalAux_49 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1)) * prodMemF L T := by
      have e : affHt x = 2 * ((t : ℝ) + 1) * (ε' / 2) := by
        rw [hε']
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hZ' (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
      linarith
    have := modA _ hZM
    linarith
/-- 由线性关系推出ArithRothCond_24。 -/
theorem hhhListHeight : ArithRothCond_24 := by
  intro G C₃ C₇ Cₛ naturalAux_49 hMin hMk dualNumber_36 nhdsAux valuationCond_92 hSc hSP argumentAux_4 n R d t hn K _ _ hd L T infinitePlaceAux_42 submoduleZMod_2 hF x hx
    hlhs hA
  obtain ⟨-, -, -, -, -, monicAux_34, hHfv_12, -⟩ := heightLogHeight_2
  obtain ⟨hD, cardAux_125, hL0Aux, permAux_12⟩ := hHfv_12 K n R L T
  have hhh' : prodMemF L T = 1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) := rfl
  have hs : (0 : ℝ) ≤ Cₛ n R d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hMatrixNonneg : (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) ≤ (kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t : ℝ) := by
    unfold kappa38
    push_cast
    have : (0 : ℝ) ≤ 8 * n ^ 2 * (t + 1) * ((C₃ n R d + C₇ n R d + naturalAux_49 d + 1) * (Cₛ n R d + 1) *
        (n + R + 1) * (d + 1) * (R ^ n + 1)) * (G n R d (n ^ 2 * (t + 1) - 1)
          (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) := by positivity
    linarith
  have hK : (4 : ℝ) ^ n * n * (Cₛ n R d + n) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
    have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have valuationSubringAux_119 : (0 : ℝ) ≤ prodMemF L T := by linarith
  rcases submodZMod_72 G C₃ C₇ Cₛ naturalAux_49 hMin hMk dualNumber_36 hSc hSP argumentAux_4 n R d t hn K hd L T infinitePlaceAux_42 submoduleZMod_2 hF x
    hx hlhs hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := monicAux_34 K n R L r hr0
    have e1 : prodMemF L T ≤ (kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t : ℝ) * prodMemF L T := by
      have : (1 : ℝ) ≤ kappa38 G C₃ C₇ Cₛ naturalAux_49 n R d t := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hn1)
            (by linarith)
        linarith
      exact le_mul_of_one_le_left valuationSubringAux_119 this
    rw [hhh'] at e1 ⊢
    linarith
  · obtain ⟨m, hm, hInt, -⟩ := hSc n R d K hd L
    have hMinpolyEq : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
    have hU' : IsRigid (fun r => (m r : K) • L r) U :=
      ⟨hU.1, hU.2.1, by rw [submodEq_42 L hMinpolyEq]; exact hU.2.2⟩
    have hValueNonneg_60 : (0 : ℝ) ≤ (Cₛ n R d : ℝ) * (1 + listHeight L) := mul_nonneg hs (by linarith)
    have hHUEq := nhdsAux n R K (fun r => (m r : K) • L r) _ hInt hValueNonneg_60 U hU'
    obtain ⟨y, hy0, hyU, hyh⟩ := valuationCond_92 n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have e1 : (Cₛ n R d : ℝ) * (1 + listHeight L) ≤ Cₛ n R d * prodMemF L T :=
      mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) hs
    have e2 : (n : ℝ) ≤ n * prodMemF L T := le_mul_of_one_le_right (by linarith) permAux_12
    have e3A : (4 : ℝ) ^ n * n * ((Cₛ n R d : ℝ) * (1 + listHeight L) + n) ≤
        (4 : ℝ) ^ n * n * (Cₛ n R d + n) * prodMemF L T := by
      have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
      have i1A := mul_le_mul_of_nonneg_left
        (by linarith : (Cₛ n R d : ℝ) * (1 + listHeight L) + n ≤ (Cₛ n R d + n) * prodMemF L T) this
      linarith
    have e4 := mul_le_mul_of_nonneg_right (hK.trans hMatrixNonneg) valuationSubringAux_119
    linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M40121 -/
/- 用子式的最大绝对值控制子空间高度。只有无穷位的估计付出阶乘因子。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix Height Height.AdmissibleAbsValues
section Admissible
variable {F : Type*} [Field F] [AdmissibleAbsValues F]
/-- 用反证法证明nonarchAbsVal。 -/
theorem nonarchAbsValAux {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i, (Function.mulSupport fun v : nonarchAbsVal (K := F) ↦
      if x i = 0 then (1 : ℝ) else v.val (x i)).Finite := by
    intro i
    by_cases h : x i = 0
    · simp [h]
    · simp only [if_neg h]
      exact AdmissibleAbsValues.hasFiniteMulSupport h
  refine (Set.finite_iUnion hfin).subset fun v hvAux => ?_
  rw [Set.mem_iUnion]
  by_contra! H
  apply hvAux
  have H1 : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi => by
    have := H i
    rw [Function.notMem_mulSupport, if_neg hi] at this
    exact this
  refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le i₀ (H1 i₀ hi₀).ge)
  by_cases hi : x i = 0
  · rw [hi, map_zero]; exact zero_le_one
  · exact (H1 i hi).le
/-- 整理多项式得mulHeight的上界。 -/
private theorem mulHeightBoundWithArchimedeanFactor {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → F} {X : ι' → F}
    (hX : X ≠ 0) {c : ℝ} (hc : 1 ≤ c)
    (hExpBound_8 : ∀ v ∈ archAbsVal (K := F), ⨆ i, v (x i) ≤ c * ⨆ i, v (X i))
    (hna : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v (x i) ≤ ⨆ i, v (X i)) :
    mulHeight x ≤ c ^ totalWeight F * mulHeight X := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_mulHeight X)
  rw [mulHeight_eq hx, mulHeight_eq hX]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤
      c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v ↦ c * ⨆ i, v (X i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) hExpBound_8
      _ = c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hF : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) :=
    finprod_le_finprod₀ (nonarchAbsValAux hx)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (nonarchAbsValAux hX)
      fun v => hna v.1 v.2
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  have hA0Aux : 0 ≤ c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (Multiset.prod_nonneg fun a ha => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha
        exact Real.iSup_nonneg_of_nonnegHomClass v _)
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod * ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i)
      ≤ (c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod) *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) := mul_le_mul hA hF hF0 hA0Aux
    _ = c ^ totalWeight F * ((archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i)) := by ring
/-- 改写后证明mulHeight为一。 -/
theorem oneEq_128 (n : ℕ) : mulHeight (Fin.cons (1 : F) (0 : Fin n → F)) = 1 := by
  have hNeA : (Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp⟩
  have h1 : ∀ v : AbsoluteValue F ℝ, ⨆ t, v ((Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) t) = 1 :=
    fun v => le_antisymm
      (ciSup_le fun t => Fin.cases (by simp) (fun t => by simp) t)
      (Finite.le_ciSup_of_le 0 (by simp))
  rw [mulHeight_eq hNeA]
  simp only [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, finprod_one, mul_one]
end Admissible
variable {K : Type} [Field K] [NumberField K]
/-- 用归纳法证明所需的A存在。 -/
theorem dimEq_24 {n R k : ℕ} {L : Fin R → Fin n → K}
    {ω : Fin (n.choose k) → K} (hω : ω ≠ 0) (hR : submodAux_107 L ω = K ∙ ω) :
    ∃ (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) K) (i₀ j₀ : Fin (n.choose k)) (c : K),
      A i₀ = Pi.single j₀ 1 ∧ (∀ i, i ≠ i₀ → ∃ J : Fin k → Fin R, A i = dimAux_6 L J) ∧
      c ≠ 0 ∧ c • ω = A.cramer (Pi.single i₀ 1) := by
  classical
  let N := n.choose k
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => dimAux_6 L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => dimAux_6 L J.1
  have hmem : ∀ z, z ∈ submodAux_107 L ω ↔
      ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ ω = 0 → dimAux_6 L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have hkerAux : LinearMap.ker F.mulVecLin = submodAux_107 L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J hJA
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJA⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have hFinrankEq_11 : Module.finrank K (submodAux_107 L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [hkerAux, hFinrankEq_11, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, hsWImpl, hFieldEq_2⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card hFieldEq_2
    rw [Subtype.range_coe, hsWImpl] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, hMulLeAdd⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨hFieldEq_2, by rw [Subtype.range_coe, hsWImpl]; exact hMulLeAdd⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have hdetAux : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have mulLeAdd : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [mulLeAdd, Equiv.apply_symm_apply] at h1
    have hNeA : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, hNeA] using h1
  have hvj : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [mulLeAdd, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have hv0Aux : v ≠ 0 := fun h => hdetAux (by rw [← hvj, h, Pi.zero_apply])
  have hvW : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have aevalPderiv_4 : v ∈ submodAux_107 L ω := by
    rw [hmem]
    intro J hJA
    apply hvW
    rw [hsWImpl]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJA⟩⟩, rfl⟩
  rw [hR] at aevalPderiv_4
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp aevalPderiv_4
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv0Aux (by rw [← hc, zero_smul])
  refine ⟨A, e.symm none, j₀, c, ?_, fun i hi => ?_, hc0, hc⟩
  · show g (e (e.symm none)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · have hsome : e i ≠ none := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rcases heiImpl : e i with _ | ⟨r, hr⟩
    · exact absurd heiImpl hsome
    · obtain ⟨J, hJA⟩ := hsF hr
      refine ⟨J.1, ?_⟩
      show g (e i) = _
      rw [heiImpl]
      exact hJA.symm
/-- 改写后证明dimAux_6的上界。 -/
theorem dimCons {n R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R)
    (I : Fin (n.choose k)) (v : AbsoluteValue K ℝ) (C : ℝ)
    (hC : C = k.factorial ∨ (C = 1 ∧ IsNonarchimedean v)) :
    v (dimAux_6 L J I) ≤
      C * ∏ a, ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) := by
  let M : Matrix (Fin k) (Fin k) K := (Matrix.of fun a b => L (J b) (cardFin n k I a))ᵀ
  have hM : ∀ a b, v (M a b) ≤ ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) :=
    fun a b => Finite.le_ciSup_of_le (cardFin n k I b).succ (by simp [M])
  have hdetAux : dimAux_6 L J I = M.det := (Matrix.det_transpose _).symm
  rw [hdetAux]
  rcases hC with rfl | ⟨rfl, hvAux⟩
  · have := matrixDetApply K v k M (fun a => ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t))
      (fun _ => 1) (fun _ => 1) 1 zero_le_one
      (fun a => Real.iSup_nonneg_of_nonnegHomClass v _) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (fun a b => by simpa using hM a b)
    simpa using this
  · rw [one_mul]
    exact matrixDetApply_2 K v hvAux k M _ hM
/- 共用 P.M31271 的 affineHeightEqLog 以及形式高度非负性。 -/
set_option maxHeartbeats 1500000 in
/-- 分情形证明NumFieldSubmodCond_2。 -/
theorem finrankDim : NumFieldSubmodCond_2 := by
  intro n R K _ _ L T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := dim4 (finrankAux_2 T) with expAux_161
  have hknAux : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have hk1Aux : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos hknAux
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hL0Aux : 0 ≤ listHeight L := Real.iSup_nonneg fun r => formHeightNonneg (L r)
  have hbound : 0 ≤ (4 : ℝ) ^ n * n * (listHeight L + n) := by positivity
  unfold affineHeightDim
  rw [← expAux_161]
  by_cases hω : ω = 0
  · rw [hω]
    have hNumFieldEq : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    refine (affineHeightLeLog le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [hNumFieldEq]; exact zero_le_one
    · rw [Real.log_one]; exact hbound
  obtain ⟨A, i₀, j₀, c, hA0Aux, dependsOnAux_17, hc0, hc⟩ := dimEq_24 hω hR
  choose J hJA using dependsOnAux_17
  let b : Fin N → K := Pi.single i₀ 1
  let v : Fin N → K := A.cramer b
  have hv0Aux : v ≠ 0 := by
    intro h
    apply hω
    have h' : c • ω = 0 := hc.trans h
    exact (smul_eq_zero.mp h').resolve_left hc0
  rw [← affineHeightEq_5 hω hc0, hc]
  let ℓ : Fin N → Fin k → Fin n → K := fun i a => if h : i = i₀ then 0 else L (J i h a)
  let y : Fin N × Fin k → Fin (n + 1) → K := fun p => Fin.cons 1 (ℓ p.1 p.2)
  have hy0 : ∀ p, y p ≠ 0 := fun p => Function.ne_iff.mpr ⟨0, by simp [y]⟩
  let X : (Fin N × Fin k → Fin (n + 1)) → K := fun I => ∏ p, y p (I p)
  have hClBallMem : X ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 0, by simp [X, y]⟩
  have hProdEq_6 : ∀ w : AbsoluteValue K ℝ, ⨆ I, w (X I) = ∏ p, ⨆ t, w (y p t) := fun w => by
    simp_rw [X, map_prod]
    exact Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass w
  have hMvPolyEq_7 : mulHeight X = ∏ p, mulHeight (y p) := mulHeight_fun_prod_eq hy0
  have hloc : ∀ (w : AbsoluteValue K ℝ) (mvPolySubring_2 GaloisActionOnPoints : ℝ), 1 ≤ mvPolySubring_2 → 0 ≤ GaloisActionOnPoints →
      (∀ (J : Fin k → Fin R) (I : Fin N), w (dimAux_6 L J I) ≤
        mvPolySubring_2 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t)) →
      (∀ (P : Matrix (Fin N) (Fin N) K) (β : Fin N → ℝ), (∀ i, 0 ≤ β i) →
        (∀ i j, w (P i j) ≤ β i) → w P.det ≤ GaloisActionOnPoints * ∏ i, β i) →
      ⨆ j, w (v j) ≤ GaloisActionOnPoints * mvPolySubring_2 ^ N * ⨆ I, w (X I) := by
    intro w mvPolySubring_2 GaloisActionOnPoints hFinrankEqBy_2 hCNImpl hfw hdetAux
    have hQ1Aux : ∀ p, 1 ≤ ⨆ t, w (y p t) := fun p => Finite.le_ciSup_of_le 0 (by simp [y])
    let β : Fin N → ℝ := fun i => mvPolySubring_2 * ∏ a, ⨆ t, w (y (i, a) t)
    have hAddBd15 : ∀ i, 1 ≤ β i := fun i => one_le_mul_of_one_le_of_one_le hFinrankEqBy_2
      ((Finset.prod_const_one).symm.le.trans
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => hQ1Aux (i, a)))
    have h01Aux : ∀ (i : Fin N) (x : K), (x = 0 ∨ x = 1) → w x ≤ β i := by
      rintro i x (rfl | rfl)
      · rw [map_zero]; exact zero_le_one.trans (hAddBd15 i)
      · rw [map_one]; exact hAddBd15 i
    have hrows : ∀ j i j', w (A.updateCol j b i j') ≤ β i := by
      intro j i j'
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply h01Aux
        by_cases hi : i = i₀
        · right; simp [b, hi]
        · left; simp [b, hi]
      · by_cases hi : i = i₀
        · apply h01Aux
          rw [hi, hA0Aux]
          by_cases hj : j' = j₀
          · right; simp [hj]
          · left; simp [hj]
        · have hy : ∀ a, y (i, a) = Fin.cons 1 (L (J i hi a)) := fun a => by simp [y, ℓ, hi]
          calc w (A i j') = w (dimAux_6 L (J i hi) j') := by rw [hJA i hi]
            _ ≤ mvPolySubring_2 * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J i hi a)) : Fin (n + 1) → K) t) := hfw _ _
            _ = β i := by
              show _ = mvPolySubring_2 * ∏ a, ⨆ t, w (y (i, a) t)
              congr 1
              refine Finset.prod_congr rfl fun a _ => ?_
              rw [hy a]
    have hprodA : ∏ i, β i = mvPolySubring_2 ^ N * ⨆ I, w (X I) := by
      rw [hProdEq_6, Fintype.prod_prod_type]
      show ∏ i, (mvPolySubring_2 * ∏ a, ⨆ t, w (y (i, a) t)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hISupNonnegEq : 0 ≤ GaloisActionOnPoints * mvPolySubring_2 ^ N * ⨆ I, w (X I) :=
      mul_nonneg (mul_nonneg hCNImpl (pow_nonneg (zero_le_one.trans hFinrankEqBy_2) _))
        (Real.iSup_nonneg_of_nonnegHomClass w _)
    refine Real.iSup_le (fun j => ?_) hISupNonnegEq
    show w (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply, mul_assoc, ← hprodA]
    exact hdetAux _ β (fun i => zero_le_one.trans (hAddBd15 i)) (hrows j)
  have hk! : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hN! : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hc1 : (1 : ℝ) ≤ (N.factorial : ℝ) * (k.factorial : ℝ) ^ N :=
    one_le_mul_of_one_le_of_one_le hN! (one_le_pow₀ hk!)
  have hH : mulHeight v ≤ ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X := by
    refine mulHeightBoundWithArchimedeanFactor hClBallMem hc1 (fun w _ => ?_) (fun w hw => ?_)
    · refine hloc w k.factorial N.factorial hk! (Nat.cast_nonneg _)
        (fun J I => dimCons L J I w _ (Or.inl rfl)) fun P β hβ hP => ?_
      have h := matrixDetApply K w N P β (fun _ => 1) (fun _ => 1) 1 zero_le_one hβ
        (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i j => by simpa using hP i j)
      simpa using h
    · have hLe_49 := isNonarchimedean w hw
      have h := hloc w 1 1 le_rfl zero_le_one
        (fun J I => dimCons L J I w _ (Or.inr ⟨rfl, hLe_49⟩))
        fun P β _ hP => by rw [one_mul]; exact matrixDetApply_2 K w hLe_49 N P β hP
      simpa using h
  have hd' : (totalWeight K : ℝ) = Module.finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have diffExp : Real.log (mulHeight v) ≤ Module.finrank ℚ K *
      Real.log ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) + ∑ p, Real.log (mulHeight (y p)) := by
    calc Real.log (mulHeight v)
        ≤ Real.log (((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X) :=
          Real.log_le_log (mulHeight_pos _) hH
      _ = _ := by
          rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hc1) _).ne' (mulHeight_ne_zero _),
            Real.log_pow, hMvPolyEq_7, Real.log_prod fun p _ => mulHeight_ne_zero _, hd']
  have nonnegGt : ∀ p, Real.log (mulHeight (y p)) = Module.finrank ℚ K * formHeight (ℓ p.1 p.2) := by
    intro p
    have h := affineHeightEqLog (hy0 p)
    have h2 : formHeight (ℓ p.1 p.2) = affHt (y p) := rfl
    rw [h2, h]
    field_simp
  have hF : ∀ p : Fin N × Fin k, formHeight (ℓ p.1 p.2) ≤ listHeight L := by
    rintro ⟨i, a⟩
    by_cases hi : i = i₀
    · have hNeA : (Fin.cons (1 : K) (0 : Fin n → K) : Fin (n + 1) → K) ≠ 0 :=
        Function.ne_iff.mpr ⟨0, by simp⟩
      have h0 : formHeight (ℓ i a) = 0 := by
        simp only [ℓ, dif_pos hi]
        unfold formHeight
        rw [affineHeightEqLog hNeA, oneEq_128, Real.log_one, zero_div]
      rw [h0]
      exact hL0Aux
    · simp only [ℓ, dif_neg hi]
      exact Finite.le_ciSup_of_le (J i hi a) le_rfl
  have hsum : ∑ p : Fin N × Fin k, formHeight (ℓ p.1 p.2) ≤ (N * k : ℝ) * listHeight L := by
    calc ∑ p : Fin N × Fin k, formHeight (ℓ p.1 p.2) ≤ ∑ _p : Fin N × Fin k, listHeight L :=
          Finset.sum_le_sum fun p _ => hF p
      _ = (N * k : ℝ) * listHeight L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  simp only [nonnegGt] at diffExp
  rw [← Finset.mul_sum, Real.log_mul (by positivity) (by positivity), Real.log_pow] at diffExp
  have hfin := logLePow_16 hk1Aux hknAux hN1 hN2 hL0Aux
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hfin
  rw [affineHeightEqLog hv0Aux, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hsum hd.le
  have h2 := mul_le_mul_of_nonneg_left hfin hd.le
  nlinarith [h1, h2, diffExp]
end Arithmetic.Roth.Subspace
end
end

/- P.M21706 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 用归纳法证明共轭绝对值的上界。 -/
theorem houseBound_17 {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))
/-- 逐步推得共轭绝对值的上界。 -/
theorem houseLeFactorial_3 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ) (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact houseBound_17 _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
/-- 化简后证明sg22恒等式。 -/
theorem subgroupEq_5 {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((sg22 y j : 𝓞 F) : F) = sg22 (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [sg22, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl
/-- 逐步推得共轭绝对值的上界。 -/
theorem houseLeFactorial_2 {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (sg22 y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold sg22
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i))) := house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i))) := by rw [h1, one_mul]
    _ ≤ _ := houseLeFactorial_3 _ E fun b i => hE b _
end Field
set_option maxHeartbeats 1500000 in
/-- 逐点验证kappa27。 -/
theorem hsmulHbasic (hMN : LinearIndependentSubgroupCond) (hPCImpl : NumFieldAffineHeightCond_3) (hP : NumFieldFinrankCond_64) :
    NumFieldFinrankCond_131 kappa27 := by
  intro N q d t u hN F _ _ hd B y hy J hyJImpl hJA ξ hξ hMonoEq_5 hSupportEqHCJ
  obtain ⟨hsmulA, -, -, -, hint, -, hbasic, -⟩ := heightLogHeight_2
  have hcoe : ∀ j, ((sg22 y j : 𝓞 F) : F) = sg22 (fun b i => ((y b i : 𝓞 F) : F)) j := subgroupEq_5 y
  obtain ⟨μ, hμ, hSmulNeZeroDistinct⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ hMonoEq_5
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = sg22 (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at hSmulNeZeroDistinct
  have hSubgroupEq_3 : ∀ j, ((sg22 y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have hXEq_7 : X = μ • ξ := funext fun j => by simp [hSmulNeZeroDistinct j]
  have hXne : X ≠ 0 := by rw [hXEq_7]; exact smul_ne_zero hμ hξ
  have hSmSF2 : affHt X = affHt ξ := by rw [hXEq_7]; exact hsmulA F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, hHLeAdd⟩ := hPCImpl N F hN X hXne
  have hValueEqZero_25 : sg22 y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (hSubgroupEq_3 j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, jjImpl, hjj, hM0Aux, hHnorm_2, hr1, hr2Aux, hrootsAux_8, hcc, htLeRk, hg, hnorm⟩ :=
    hP d F hd (sg22 y j₁) (sg22 y j₂) hValueEqZero_25
  have pair27 : (![((sg22 y j₁ : 𝓞 F) : F), ((sg22 y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [hSubgroupEq_3, hSubgroupEq_3]
  obtain ⟨H, hH⟩ : ∃ H, H = affHt (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [pair27, ← hH] at htLeRk hnorm
  rw [← hH] at hHLeAdd
  obtain ⟨S, hS⟩ : ∃ S, S = logDiscr_4 F d := ⟨_, rfl⟩
  rw [← hS] at htLeRk hnorm hg hHnorm_2
  have hd0Aux : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd0Aux
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (hbasic F 0 0 (fun _ _ => 0) ∅).1
  have housePhase : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (le_max_left _ _)
  have permAux_12 : 1 ≤ logDiscr_3 B := by unfold logDiscr_3; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold logDiscr_4; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSLeMul : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B := by
    rw [hS]; unfold logDiscr_4 kappa3 logDiscr_3; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse B) by linarith) h0
    linarith
  have hc : ((kappa27 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold kappa27; push_cast; ring
  rw [hc] at hJA
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at hJA
  have hfac : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hPowEqPowLePowRight_24 : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) hPowEqPowLePowRight_24
  have hIdealEqBy : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) permAux_12 (by norm_num) (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hdA : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have E1Impl : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * logDiscr_3 B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * logDiscr_3 B ≤
        64 * P * logDiscr_3 B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * logDiscr_3 B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have hY0Aux : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) hIdealEqBy.le
  obtain ⟨hLNonneg, hL0Aux⟩ : ∃ hLNonneg : ℝ, hLNonneg = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y := ⟨_, rfl⟩
  have hfac1 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hAddNonnegEq_2 : 0 ≤ hLNonneg := by
    rw [hL0Aux]; exact add_nonneg (Real.log_nonneg hfac1) (mul_nonneg (Nat.cast_nonneg _) hY0Aux)
  have isAlgAux148 : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := hyJImpl b i
    rw [← hY] at h1
    unfold modularCard.varLocalHeight at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have hMvPolyEq_7 : ∀ j, house (X j) ≤ Real.exp hLNonneg := fun j => by
    rw [hX]
    refine (houseLeFactorial_2 _ _ isAlgAux148 j).trans (le_of_eq ?_)
    rw [hL0Aux, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, modularCard.varLocalHeight (sg22 y j) ≤ hLNonneg := fun j => by
    unfold modularCard.varLocalHeight
    rw [hSubgroupEq_3]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp hLNonneg)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (hMvPolyEq_7 j))
      _ = hLNonneg := by rw [max_eq_right (Real.one_le_exp hAddNonnegEq_2), Real.log_exp]
  have realAux_55 : H ≤ hLNonneg := by
    rw [hH]
    refine hint F 2 _ hLNonneg (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact hSubgroupEq_3 j₁ ▸ RingOfIntegers.isIntegral_coe (sg22 y j₁)
      · show IsIntegral ℤ (X j₂)
        exact hSubgroupEq_3 j₂ ▸ RingOfIntegers.isIntegral_coe (sg22 y j₂)
    · intro k
      fin_cases k
      · exact hMvPolyEq_7 j₁
      · exact hMvPolyEq_7 j₂
  have E2 : hLNonneg + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hfac1)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) = (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hIdealEqBy.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * logDiscr_3 B := le_mul_of_one_le_right (by positivity) permAux_12
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B ≤ 16 * P * logDiscr_3 B := by gcongr
      have h6Aux : 0 ≤ (N.factorial : ℝ) * logDiscr_3 B := by positivity
      have h7 : 0 ≤ P * logDiscr_3 B := mul_nonneg hP0 (by linarith)
      linarith
    rw [hL0Aux]
    linarith
  have eNNRealOfReal_12 : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [hSmSF2.symm] at hSupportEqHCJ
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le hSupportEqHCJ hHLeAdd
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have hSizeEq : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) < H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have hCoeffAux_8 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ kappa21 N q d t := by
    have : N + 1 ≤ kappa21 N q d t := by unfold kappa21; omega
    exact_mod_cast this
  have hHJ : H / J * J = H := div_mul_cancel₀ H hIdealEqBy.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], modularCard.varLocalHeight x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J := fun x hx => by
    rw [mul_assoc, hHJ]
    have h1 := htLeRk x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have hCardEqBy_6 : ∀ x ∈ [a, cc, s₀, t₀], modularCard.varLocalHeight x ≤ (kappa21 N q d t : ℝ) * J := fun x hx => by
    have h1 := htLeRk x hx
    have h2 := mul_le_mul_of_nonneg_right hwb hIdealEqBy.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 hM0Aux) hValueEqZero_25 hr1
  refine ⟨j₁, j₂, jjImpl, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { valueNeZero_11 := hj
      valuationNeZeroIffLe := hjj
      hValueNeZero_5 := hM0Aux
      hOBound := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B ≤ 16 * P * logDiscr_3 B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * logDiscr_3 B := by positivity
        have h3 : 0 ≤ P * logDiscr_3 B := mul_nonneg hP0 (by linarith)
        linarith
      pMembership := hr1
      totalDegreeEqZero_2 := hr2Aux
      cardMemIdeal := hrootsAux_8
      hValueNeZero_2 := hg0
      hCcNeZero := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) = ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div hIdealEqBy]
        exact eNNRealOfReal_12
      h_le := by rw [div_le_iff₀ hIdealEqBy]; linarith
      hAddBound_6 := hsize a (by simp)
      hAddBound_5 := hsize cc (by simp)
      hMulBound_5 := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      hMulBound_7 := hCardEqBy_6 s₀ (by simp)
      hMulBound_8 := hCardEqBy_6 t₀ (by simp)
      norm := by
        rw [mul_assoc, hHJ]
        have := mul_le_mul_of_nonneg_right hd1Aux hS0
        linarith }
end Arithmetic.Roth.Subspace
end
end

/- P.M83011 -/
/- 若元素不属于给定理想，选择包含商理想的极大理想，用对应的有限位否定局部赋值条件。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Arithmetic
/-- 用反证法证明属于Ideal.span。 -/
theorem xMemIdeal_4 {F : Type} [Field F] [NumberField F] {ι : Type}
    (W : ι → 𝓞 F) (hW : ∀ g, W g ≠ 0) (x : 𝓞 F)
    (h : ∀ v : FinitePlace F, ∃ g, v (x : F) ≤ v (W g : F)) :
    x ∈ Ideal.span (Set.range W) := by
  by_contra hx
  have hJA : (Ideal.span (Set.range W)).colon {x} ≠ ⊤ := by
    intro hJA
    apply hx
    have h1 : (1 : 𝓞 F) ∈ (Ideal.span (Set.range W)).colon {x} := hJA ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal _ hJA
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPmax (RingOfIntegers.not_isField F)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, hPmax.isPrime, hP0⟩
  obtain ⟨g, hg⟩ := h (FinitePlace.mk v)
  have hle : v.intValuation x ≤ v.intValuation (W g) := by
    rw [FinitePlace.mk_apply, FinitePlace.mk_apply, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, FinitePlace.norm_embedding_int, FinitePlace.norm_embedding_int,
      NNReal.coe_le_coe] at hg
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le.mp hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuation (W g) = WithZero.exp (-(n : ℤ)) :=
    ⟨_, v.intValuation_if_neg (hW g)⟩
  have hdx : v.asIdeal ^ n ∣ Ideal.span {x} :=
    (v.intValuation_le_pow_iff_dvd x n).mp (hle.trans hn.le)
  have distAux_16 : v.asIdeal ^ n ∣ Ideal.span {W g} :=
    (v.intValuation_le_pow_iff_dvd (W g) n).mp hn.le
  have hAsIdealEqBy_2 : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {W g} := by
    intro h'
    have h2 := (v.intValuation_le_pow_iff_dvd (W g) (n + 1)).mpr h'
    rw [hn, WithZero.exp_le_exp] at h2
    push_cast at h2
    omega
  obtain ⟨Q, hQ⟩ := distAux_16
  have hQP : ¬ Q ≤ P := by
    intro hQP
    apply hAsIdealEqBy_2
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hQP)
  obtain ⟨r, hLeTransEq_23, asIdealAux_4⟩ := IsConcreteLE.not_le_iff_exists.mp hQP
  apply asIdealAux_4
  apply hJP
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hdvd : Ideal.span {W g} ∣ Ideal.span {r * x} := by
    rw [hQ, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {r})]
    exact mul_dvd_mul hdx (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLeTransEq_23)))
  obtain ⟨c, hc⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd
  rw [hc]
  exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨g, rfl⟩)
/-- 改写后证明该量非负。 -/
private theorem valueNonneg_135 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (y : F) :
    0 ≤ w y := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_nonneg _
/-- 改写后证明指数的上界。 -/
private theorem expBound_26 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) (w : InfinitePlace F) :
    w (a : F) ≤ Real.exp (modularCard.varLocalHeight a) := by
  unfold modularCard.varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  refine le_trans ?_ (le_max_right _ _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _
/-- 由线性关系推出varLocalHeight的上界。 -/
private theorem tBound_14 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp t) : modularCard.varLocalHeight a ≤ t := by
  have hh : house (a : F) ≤ Real.exp t := by
    unfold house
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  have h1 : (1 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  unfold modularCard.varLocalHeight
  rw [← Real.log_exp t]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h1 hh)
/-- 用反证法证明该结论。 -/
theorem finrankPosLogDiscr (hR : NumFieldFinrankCond_73) (hN : NumFieldFinrankCond_171) : NumFieldFinrankCond_58 := by
  intro d F _ _ hd ι _ _ V x hV hx hloc
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdm : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
    linarith
  have hS1 : 1 ≤ logDiscr_4 F d := by
    unfold logDiscr_4 kappa3
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have diffExp : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
    have exp148 : (1 : ℝ) ≤ ((16 * (d + 1) ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 16 * (d + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have := mul_le_mul exp148 (show (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith) zero_le_one
      (by positivity)
    linarith
  have hUnfoldEq_3 : ∀ a : 𝓞 F, 0 ≤ modularCard.varLocalHeight a := fun a => Real.log_nonneg (le_max_left _ _)
  have hLogEqLogNonneg_18 : 0 ≤ intHt x := Real.log_nonneg (le_max_left _ _)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ∑ g, modularCard.varLocalHeight (V g) := ⟨_, rfl⟩
  have hL0Aux : 0 ≤ L := hLdef ▸ Finset.sum_nonneg fun g _ => hUnfoldEq_3 _
  obtain ⟨W, hWdef⟩ : ∃ W : ι → 𝓞 F, ∀ g, W g = ∏ g' ∈ Finset.univ.erase g, V g' := ⟨_, fun _ => rfl⟩
  have hW : ∀ g, W g ≠ 0 := fun g => by
    rw [hWdef]
    exact Finset.prod_ne_zero_iff.mpr fun g' _ => hV g'
  have hVW : ∀ g, V g * W g = ∏ g', V g' := fun g => by
    rw [hWdef]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ g)
  have hsizeAux_2 : ∀ g (w : InfinitePlace F),
      w (W g : F) ≤ Real.exp (∑ g' ∈ Finset.univ.erase g, modularCard.varLocalHeight (V g')) := by
    intro g w
    rw [hWdef, RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun g' _ => valueNonneg_135 _ _) fun g' _ => expBound_26 (V g') w
  obtain ⟨B, hB⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (xMemIdeal_4 W hW (x : 𝓞 F) fun v => by
      obtain ⟨g, hg⟩ := hloc v
      exact ⟨g, by rw [hWdef]; exact hg⟩)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra hNeA
    rw [not_nonempty_iff] at hNeA
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hB
    exact hx (by exact_mod_cast hB.symm)
  have hred : ∀ g, ∃ θ : 𝓞 F, ∀ w : InfinitePlace F,
      w ((B g : F) - (θ : F) * (V g : F)) ≤ Real.exp (logDiscr_4 F d + modularCard.varLocalHeight (V g)) := by
    intro g
    obtain ⟨β, hβ⟩ := hR d F hd ((B g : F) / (V g : F))
    refine ⟨β, fun w => ?_⟩
    have coreAux_97 : (V g : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hV g)
    have heq : (B g : F) - (β : F) * (V g : F) = (V g : F) * ((B g : F) / (V g : F) - (β : F)) := by
      field_simp <;> ring
    rw [heq, map_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul (expBound_26 (V g) w) (hβ w) (valueNonneg_135 _ _) (Real.exp_pos _).le
  choose θ hθ using hred
  obtain ⟨A, hA0Aux, hADistinct_2⟩ : ∃ A : ι → 𝓞 F,
      A g₀ = B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ ∧
      ∀ g, g ≠ g₀ → A g = B g - θ g * V g :=
    ⟨fun g => if g = g₀ then B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ else B g - θ g * V g,
      if_pos rfl, fun g hg => if_neg hg⟩
  have hsum : ∑ g, A g * W g = (x : 𝓞 F) := by
    rw [← hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀),
      ← Finset.add_sum_erase _ (fun g => B g * W g) (Finset.mem_univ g₀)]
    have h1 : ∑ g ∈ Finset.univ.erase g₀, A g * W g =
        ∑ g ∈ Finset.univ.erase g₀, (B g * W g - θ g * ∏ g', V g') :=
      Finset.sum_congr rfl fun g hg => by
        rw [hADistinct_2 g (Finset.ne_of_mem_erase hg), sub_mul, mul_assoc, hVW]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hA0Aux, add_mul, mul_assoc, hVW]
    ring
  have hFactorialBound : ∀ g, g ≠ g₀ → ∀ w : InfinitePlace F,
      w (A g : F) ≤ Real.exp (logDiscr_4 F d + modularCard.varLocalHeight (V g)) := by
    intro g hg w
    rw [hADistinct_2 g hg]
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] using hθ g w
  have hExpBound_17 : ∀ w : InfinitePlace F, w (A g₀ : F) ≤ Real.exp (intHt x + logDiscr_4 F d + L +
      (Fintype.card ι : ℝ) + ((d : ℝ) - 1) * L) := by
    intro w
    let ψ : 𝓞 F →+* ℂ := w.embedding.comp (algebraMap (𝓞 F) F)
    have hψ : ∀ a : 𝓞 F, w (a : F) = ‖ψ a‖ := fun a => (InfinitePlace.norm_embedding_eq w _).symm
    have hsplit : A g₀ * W g₀ = (x : 𝓞 F) - ∑ g ∈ Finset.univ.erase g₀, A g * W g := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      ring
    have hnorm : ‖ψ (A g₀)‖ * ‖ψ (W g₀)‖ ≤
        Real.exp (intHt x) + (Fintype.card ι : ℝ) * Real.exp (logDiscr_4 F d + L) := by
      rw [← norm_mul, ← map_mul, hsplit, map_sub, map_sum]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [map_intCast, Complex.norm_intCast]
        unfold intHt
        rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        exact le_max_right _ _
      · refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Real.exp (logDiscr_4 F d + L)) fun g hg => ?_).trans ?_
        · rw [map_mul, norm_mul, ← hψ, ← hψ]
          calc w (A g : F) * w (W g : F) ≤ Real.exp (logDiscr_4 F d + modularCard.varLocalHeight (V g)) *
                Real.exp (∑ g' ∈ Finset.univ.erase g, modularCard.varLocalHeight (V g')) :=
                mul_le_mul (hFactorialBound g (Finset.ne_of_mem_erase hg) w) (hsizeAux_2 g w) (valueNonneg_135 _ _)
                  (Real.exp_pos _).le
            _ = Real.exp (logDiscr_4 F d + L) := by
                rw [← Real.exp_add, add_assoc,
                  Finset.add_sum_erase _ (fun g' => modularCard.varLocalHeight (V g')) (Finset.mem_univ g), hLdef]
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (Real.exp_pos _).le
    have finiteIndexAux_27 : Real.exp (-(((d : ℝ) - 1) * L)) ≤ ‖ψ (W g₀)‖ := by
      have hByEq_338 : modularCard.varLocalHeight (W g₀) ≤ L := by
        refine (tBound_14 (W g₀) (Finset.sum_nonneg fun g _ => hUnfoldEq_3 _) (hsizeAux_2 g₀)).trans ?_
        rw [hLdef]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun g _ _ => hUnfoldEq_3 _
      have hpos : 0 < w (W g₀ : F) := InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hW g₀))
      have h1 := (hN d F hd (W g₀)).2 (hW g₀) w
      rw [← hψ, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hByEq_338 hdm)) h1)
    have hExpBound_13 : Real.exp (intHt x) + (Fintype.card ι : ℝ) * Real.exp (logDiscr_4 F d + L) ≤
        Real.exp (intHt x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) := by
      have e1 : Real.exp (intHt x) ≤ Real.exp (intHt x + logDiscr_4 F d + L) := Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp (logDiscr_4 F d + L) ≤ Real.exp (intHt x + logDiscr_4 F d + L) :=
        Real.exp_le_exp.mpr (by linarith)
      have e3A : 1 + (Fintype.card ι : ℝ) ≤ Real.exp (Fintype.card ι : ℝ) := by
        linarith [Real.add_one_le_exp (Fintype.card ι : ℝ)]
      calc Real.exp (intHt x) + (Fintype.card ι : ℝ) * Real.exp (logDiscr_4 F d + L)
          ≤ Real.exp (intHt x + logDiscr_4 F d + L) + (Fintype.card ι : ℝ) * Real.exp (intHt x + logDiscr_4 F d + L) :=
            (add_le_add) e1 (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
        _ = Real.exp (intHt x + logDiscr_4 F d + L) * (1 + (Fintype.card ι : ℝ)) := by ring
        _ ≤ Real.exp (intHt x + logDiscr_4 F d + L) * Real.exp (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left e3A (Real.exp_pos _).le
        _ = Real.exp (intHt x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) := by rw [← Real.exp_add]
    have key : ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) ≤
        Real.exp (intHt x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) :=
      (mul_le_mul_of_nonneg_left finiteIndexAux_27 (norm_nonneg _)).trans (hnorm.trans hExpBound_13)
    rw [hψ]
    calc ‖ψ (A g₀)‖ = ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) * Real.exp (((d : ℝ) - 1) * L) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (intHt x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) * Real.exp (((d : ℝ) - 1) * L) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]
  have hn : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * logDiscr_4 F d :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hS1
  have hcnAux : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  refine ⟨A, ?_, fun g => ?_⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl fun g _ => by rw [hWdef]
  · by_cases hg : g = g₀
    · rw [hg]
      refine (tBound_14 (A g₀) (by nlinarith) hExpBound_17).trans ?_
      rw [← hLdef]
      nlinarith
    · refine (tBound_14 (A g) (by linarith [hUnfoldEq_3 (V g)]) (hFactorialBound g hg)).trans ?_
      have hVMemL : modularCard.varLocalHeight (V g) ≤ L := hLdef ▸ Finset.single_le_sum (fun g' _ => hUnfoldEq_3 (V g')) (Finset.mem_univ g)
      rw [← hLdef]
      nlinarith
end Arithmetic.Roth.Subspace
end
end

/- P.M88289 -/
/- 用行列式的展开公式估计总次数，再用 κ 常数控制多项式的变量数和次数。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open MvPolynomial NumberField
section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}
/-- 改写后证明mvPolyAux_111至多为一。 -/
theorem totalDegreeTotalDegreeFinsetSumLe (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (mvPolyAux_111 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolyLeOne_2 _)
/-- 逐步推得mvPolyAux_134的上界。 -/
theorem totalDegreeTotalDegreeMul (j : Fin N) :
    (mvPolyAux_134 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (InrCarrierCarrier N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvPolyEqZero_10, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvPolyLeOne_2 _
    _ = N - 1 := by simp
/-- 逐步推得乘积的上界。 -/
theorem mvPolyLeCard_6 {G : InrCarrier_2 N q r₁ → ℕ} {sa8 : ℕ} (hG : ∀ g, G g ≤ sa8)
    (s : Finset (InrCarrier_2 N q r₁)) :
    (∏ g ∈ s, (X (InrCarrierCarrier.u g) : MvPolynomial (InrCarrierCarrier N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (InrCarrier_2 N q r₁) * sa8 := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (mvPolyLeOne_2 _)).trans (by rw [mul_one]))
    _ ≤ ∑ g : InrCarrier_2 N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : InrCarrier_2 N q r₁, sa8 := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (InrCarrier_2 N q r₁) * sa8 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
/-- 由整数约束推出mvPolyAux_65的上界。 -/
theorem subgroupLeCard (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : InrCarrier_2 N q r₁ → ℕ) (subgroupAux_8 sa8 : ℕ) (hG : ∀ g, G g ≤ sa8)
    (x : InrCarrierCarrier_2 N q d r₁) :
    (mvPolyAux_65 R B finIdx15 M M₀ jjImpl j₁ j₂ e G subgroupAux_8 x).totalDegree ≤
      Fintype.card (InrCarrier_2 N q r₁) * sa8 + e + r₁ + N + 3 := by
  have hX : ∀ l : InrCarrierCarrier N q d r₁, (X l : MvPolynomial (InrCarrierCarrier N q d r₁) R).totalDegree ≤ 1 :=
    mvPolyLeOne_2
  have ec2 : ∀ l l' : InrCarrierCarrier N q d r₁, (X l * X l' : MvPolynomial (InrCarrierCarrier N q d r₁) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (InrCarrierCarrier N q d r₁) R).totalDegree = 0 := fun a => totalDegree_C a
  have hAdd11 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (InrCarrierCarrier N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (mvPolyAux_134 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    totalDegreeTotalDegreeMul
  have hP := mvPolyLeCard_6 (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (InrCarrierCarrier.epImpl ρ); have := totalDegreeTotalDegreeFinsetSumLe (d := d) (r₁ := r₁) B (finIdx15 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((ec2 _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (InrCarrierCarrier.epImpl ρ) : MvPolynomial (InrCarrierCarrier N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (InrCarrierCarrier.epImpl ρ) : MvPolynomial (InrCarrierCarrier N q d r₁) R)) e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX InrCarrierCarrier.polyMvP
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX InrCarrierCarrier.maxLeRange
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := hAdd11 (M : R) r₁
      have := totalDegreeTotalDegreeFinsetSumLe (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (InrCarrierCarrier.u g) : MvPolynomial (InrCarrierCarrier N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (InrCarrierCarrier.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hAdd11]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (InrCarrierCarrier.A g)
      have hw : (mvPolyAux_131 (d := d) R G g).totalDegree ≤ Fintype.card (InrCarrier_2 N q r₁) * sa8 := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((ec2 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((ec2 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((ec2 _ _).trans (by omega)) ((ec2 _ _).trans (by omega)))
end
/-- 由整数约束推出arithmeticRoth_7的上界。 -/
theorem unfoldSumLeSumLe (N q t : ℕ) (g : InrCarrier_2 N q (kappa5 N t)) : arithmeticRoth_7 N q t g ≤ kappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold arithmeticRoth_7 kappa15
  calc kappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) - kappa8 N q ≤ kappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = kappa9 N q t * N * kappa5 N t := by rw [mul_assoc]
/-- 由整数约束推出Monotone。 -/
theorem monotoneAux_41 (N q d t u : ℕ) : Monotone (kappa18 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [kappa18]
  · show kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)
    omega
/-- 由整数约束推出所需的S存在。 -/
theorem powEq_247 (N q d t u : ℕ) : ∃ S : ℕ, kappa22 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    kappa10 N q t ≤ S ∧ kappa5 N t ≤ S ∧ kappa12 N q d t ≤ S ∧ kappa13 N q d t ≤ S ∧ kappa15 N q t ≤ S ∧
    kappa20 N q t ≤ S ∧ kappa19 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩
/-- 由整数约束推出CardCond_23。 -/
theorem cardCond_7 : CardCond_23 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := powEq_247 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have hPowEqMulLeMul_3 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hPowEqMulLeMul_5 : kappa20 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by rw [pow_three])
  have hcard : Fintype.card (InrCarrier_2 N q (kappa5 N t)) = kappa20 N q t := by
    simp [InrCarrier_2, kappa20]
  have hL : Fintype.card (InrCarrierCarrier N q d (kappa5 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      kappa20 N q t + kappa20 N q t * (N * (N - 1)) + kappa20 N q t + 8 := by
    simp only [InrCarrierCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (InrCarrierCarrier_2 N q d (kappa5 N t)) = d * (N * (N - 1)) + d + 2 +
      kappa20 N q t * (N * (N - 1)) + 4 := by
    simp only [InrCarrierCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨xLePow_12 hS ?_, xLePow_12 hS ?_, xLePow_12 hS (by omega),
    xLePow_12 hS (by omega), fun j hj => xLePow_12 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [arithmeticRoth_6]; omega
    · have hj' : kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u d := monotoneAux_41 N q d t u (by omega)
      have : arithmeticRoth_6 N q d t u (j + 1) ≤ kappa19 N q d t u (d + 1) := by
        simp only [arithmeticRoth_6, kappa19, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B finIdx15 M M₀ jjImpl j₁ j₂ x
    refine (subgroupLeCard B finIdx15 M M₀ jjImpl j₁ j₂ _ _ _ _ (unfoldSumLeSumLe N q t) x).trans
      (xLePow_12 hS ?_)
    have hIndepGt : kappa20 N q t * kappa15 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega
/-- 由线性关系推出该结论。 -/
theorem logDiscr_10 : NumFieldMatrixCond_10 := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold logDiscr_3
  linarith
end Arithmetic.Roth.Subspace
end
end
