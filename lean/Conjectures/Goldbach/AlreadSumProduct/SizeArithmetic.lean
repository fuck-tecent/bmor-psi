import Conjectures.Goldbach.AlreadSumProduct.PlacesAndVarieties3
import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes5
import Conjectures.Goldbach.AlreadSumProduct.TaylorHenselLifting3
import Conjectures.Goldbach.AlreadSumProduct.TaylorHenselLifting4

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 跟踪代数运算中的次数与系数界。合并有限位与无穷位的高度贡献。通过泰勒展开逐次提升方程的解。 -/

/- P.M96632 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF NumberField Module AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 证明 1000 * (y + 1) ^ 6 ≤ G y。 -/ private theorem powBoundAux_356 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCond a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold arithmeticAux
  have exp148 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) exp148
/-- 证明 a + y + 2 ≤ G y。 -/ private theorem addBound_159 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCond a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)
/-- 归纳得 G^[i] x ≤ G^[j] x。 -/ private theorem powBoundAux_6 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCond a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (addBound_159 h _))
/-- 证明 ν (o.elim 1 v * v (inv y)) ≤ 1。 -/ private theorem elimLeOne {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (honeA : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, honeA]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1
/-- 证明 z ≤ ρ * J。 -/ private theorem zLeMul {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (hJA : Y * z ≤ J) : z ≤ ρ * J := by
  have kAux : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY kAux) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left hJA kAux
/-- 证明 AbcStatement.ht x 非负。 -/ private theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 估计 AbcStatement.ht (x - y) 的上界。 -/ private theorem subLeLog {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement.ht (x - y) ≤ Real.log 2 + AbcStatement.ht x + AbcStatement.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold AbcStatement.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr
/-- 证明条件 CardBddDegreeCond g₁ 𝓜。 -/ private theorem mvPolyBddDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : BinGauss γ s Φ B} {g g₁ : ℕ} (h : CardBddDegreeCond g 𝓜) (hg : g ≤ g₁) : CardBddDegreeCond g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, BddDegA g P → BddDegA g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, NatDegreeBddDegreeCond g q → NatDegreeBddDegreeCond g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩
/-- 证明条件 BddDegreeCond_2 g₁ 𝒜。 -/ private theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : Arithmetic.V.UniformlyEncardCond γ ι ζ φ} {g g₁ : ℕ}
    (h : BddDegreeCond_2 g 𝒜) (hg : g ≤ g₁) : BddDegreeCond_2 g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, BddDegA g P → BddDegA g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, NatDegreeBddDegreeCond g q → NatDegreeBddDegreeCond g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩
/-- 证明条件 𝒞.CardAbs g₁。 -/ private theorem arithmeticAux_127 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : WittVectorData Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.CardAbs g) (hg : g ≤ g₁) : 𝒞.CardAbs g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩
/-- 证明条件 WittVectorCond_2。 -/ theorem sizesStep : WittVectorCond_2 := by
  intro sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize hs hn
    hgen F _ _ hdim J c t ϑ v u f₀ f₁ hJA hcJ hI hptAux hvAux hu hinf hfin horder
  have hcastAux := step.1
  set d := finrank ℚ F with hSubEqD
  obtain ⟨D, hcompG, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn (by omega)
  set b : ℕ := g * (D * g ^ 2 * d + 1) with hcposAux_3
  obtain ⟨hCardEqBy_19, -⟩ := hvalid.2.2
  have hCardEq_11 := hsize.1
  set N := G g with hN
  have hCoeffLeN : g ≤ N := (by omega : g ≤ a + g + 2).trans (addBound_159 hcastAux g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (addBound_159 hcastAux g)
  have hDLeN : d ≤ N + 1 := by omega
  have isIntAdj72 : b ≤ 2 * (N + 1) ^ 6 := by
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) := by
      rw [hcposAux_3]
      gcongr
      · omega
      · omega
      · omega
      · exact Nat.one_le_pow _ _ (by omega)
    have h5 : (N + 1) ^ 5 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) =
        (N + 1) ^ 5 + (N + 1) ^ 6 := by ring
    omega
  have hPowEqLeTrans_9 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hg₁ : g + b + D ≤ G N := by
    have := powBoundAux_356 hcastAux N
    omega
  set M := G (G N) with hM
  have encodeAux_9 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (addBound_159 hcastAux _)
  set E := G (g + b) with hE
  have coreAux_94 : E ≤ M := hcastAux.1 (by omega)
  have hgEImpl : g < E := (by omega : g < a + (g + b) + 2).trans_le (addBound_159 hcastAux _)
  set g' := G M with hg'
  have hAddEqAddBound_3 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (addBound_159 hcastAux _)
  have hCardEq_13 := powBoundAux_356 hcastAux M
  have hMulEqOne_2 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hCardEqMulLeMul_3 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have htLeRk : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have hPowEqPowBound : G g' ≤ G' g := by
    have hMulLeMulOfNonnegLeftEq_5 := powBoundAux_6 hcastAux (by norm_num : 5 ≤ 9) g
    exact hMulLeMulOfNonnegLeftEq_5.trans (step.2 g)
  have hLeMulOfPosLeftEq : E ≤ G' g := by
    have pointsAux_15 : G^[3] g ≤ G^[9] g := powBoundAux_6 hcastAux (by norm_num) g
    exact coreAux_94.trans (pointsAux_15.trans (step.2 g))
  obtain ⟨𝒜, hcov, hEt, pderivAux_13, hpts⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (mvPolyBddDegree_2 hvalid.2.2 (by omega)) (arithmeticAux_127 hsize (by omega)) (by omega)
  have hcov' : BddDegreeCond_2 g' 𝒜 := boundedDegree_12 hcov ((hcastAux.1 hg₁).trans (by omega))
  have hPrimeAevalCond : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', AevalCond_2 I c' → SubfieldMvPolyCond 𝒜 p n E E c' :=
    fun p _ hp c' hc' => pderivAux_13 p n E c' (hD b p hp c' hc' (hgen p (hgEImpl.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with hvalidAux
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [hvalidAux]; exact_mod_cast this
  have hQ1Aux : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, hDenEq_3⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E d g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (hEt I hvalid.1) hPrimeAevalCond htLeRk hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ hQ1Aux.ne').symm)
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hvalid.1 F c t ϑ v hI hptAux.1 hptAux.2.1 hptAux.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have hValuePos_4 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI hptAux.1 hptAux.2.1 hptAux.2.2).1
  have hv0Aux : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hMvPolyNeMulNeZero : ∀ f, 𝒞.mvP4 v u f ≠ 0 := fun f => mul_ne_zero (hv0Aux _) (Units.ne_zero _)
  obtain ⟨hD0, hPolyGtMap, hz, hβ⟩ := hpts F c t ϑ v u hptAux
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))
  have hQ2Aux : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have hHahnSeriesEq : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ hQ2Aux
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le hHahnSeriesEq
      (by linarith : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    linarith
  have hJ0Aux : 0 ≤ J := by linarith
  have hClBallMem : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ hQ2Aux hPowEqPowBound
  have hd0Aux : (0 : ℝ) < d := by rw [hSubEqD]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hgJ : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [hvalidAux]; linarith) hJ0Aux
  have hEvalDerivationEqBy : 1 * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c x ϑ (𝒜.β f) / derivationAux_2 c x 𝒜.D) a' b' := by
    have hfunAux : (fun f => evalDerivation c x ϑ (𝒜.β f) / derivationAux_2 c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.mvP4 v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [hfunAux, FinitePlaceCoreTheory.powEqAdd_2 (fun f : ψ × Φ => 𝒞.mvP4 v u f.1) (fun f => v f.2)
      (fun f => hMvPolyNeMulNeZero _) (fun f => hv0Aux _) b D a' b']
    have hS : infinitePlaceMult_2 (fun f : ψ × Φ => 𝒞.mvP4 v u f.1) a' b' = infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ infinitePlaceMult_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := FinitePlaceCoreTheory.infinitePlaceLeLogHeight_2 sizes v hv0Aux y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := hvAux f
        rw [AbcStatement.ht, ← hSubEqD, div_le_iff₀ hd0Aux] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have finiteIndexAux_16 : (b : ℝ) = g * (D * g ^ 2 * d + 1) := by rw [hcposAux_3]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 * d := by positivity
    have h1 : (D * g ^ 2 * d + 1) * J ≤ (b : ℝ) * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ := by
      rw [finiteIndexAux_16]
      calc ((D : ℝ) * g ^ 2 * d + 1) * J
          ≤ (D * g ^ 2 * d + 1) * (g * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 * d + 1) * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * infinitePlaceMult_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * d * J := by ring
    have h4 : ((D : ℝ) * g ^ 2 * d + 1) * J = D * g ^ 2 * d * J + J := by ring
    linarith
  have hdisc : 1 + Real.log |(discr F : ℝ)| ≤ ρ * J := zLeMul hClBallMem hXY hρ (by linarith) hJA
  have hCBound_4 : ∀ j, AbcStatement.ht (c j) ≤ ρ * J :=
    fun j => zLeMul hClBallMem hXY hρ (valNonneg2 _) (hcJ j)
  have hxC : ∀ l, AbcStatement.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change AbcStatement.ht (t i) ≤ C * J
      rw [← oneLeExpExp i]
      exact (hvAux _).trans hgJ
    · exact (hu j).trans hgJ
  have hAbcStatementEqBy : AbcStatement.ht ϑ ≤ C * J := by
    rw [← hValuePos_4]
    have h1 := subLeLog (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := hvAux a₁
    have h4 := hvAux a₂
    rw [hvalidAux]
    linarith
  have filter54 : ∀ f, evalDerivation c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (hMvPolyNeMulNeZero f.1)) (pow_ne_zero _ (hv0Aux f.2)) h1.symm
  have hfin' : ∀ (w : FinitePlace F) i, w (evalDerivation c x ϑ (𝒜.z (b' w) i) / derivationAux_2 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact elimLeOne (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have hLogEqBy_8 :
      ∀ (w : InfinitePlace F) i, w (evalDerivation c x ϑ (𝒜.z (a' w) i) / derivationAux_2 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact elimLeOne (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, hH0, hdegAux, hcoefA, htRank⟩ :=
    hDenEq_3 F hSubEqD.symm J c x ϑ a' b' hdisc hI hCBound_4 hxC hAbcStatementEqBy hD0 hPolyGtMap filter54 hfin' hLogEqBy_8 hEvalDerivationEqBy
  exact ⟨H, hH0, hdegAux.trans hLeMulOfPosLeftEq, fun α => (hcoefA α).trans_eq (inv_mul_eq_div _ _), htRank⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M66579 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 归纳得 P.valueAux (f ^ n) = P.valueAux f ^ n。 -/ private theorem valueEq_5 {k F : Type} [Field k] [Field F] [Algebra k F] {V : Variety k} (P : V.PtA F) {f : V.K}
    (hf : RegAt P.pt f) (n : ℕ) : P.valueAux (f ^ n) = P.valueAux f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.schemeEq, map_one]
  | succ n ih => rw [pow_succ, pow_succ, P.mulDistinct ((localRing P.pt).pow_mem hf n) hf, ih]
/-- 归纳得 w.norm (x ^ n) = w.norm x ^ n。 -/ private theorem normEqFn (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero =>
    have h := (hL F).1 w 1 1
    have h1 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
    have h2 := h.1
    rw [one_mul] at h2
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm)
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]
/-- 证明 w.norm x 为正。 -/ private theorem normPos (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F) {x : F} (hx : x ≠ 0) :
    0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h.symm)
/-- 证明 w.bound (N i) ≤ w.bound (∏ j, N j)。 -/ private theorem boundBound_10 (hL : NumFieldPlaceCond) {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (w : PlaceA F) (N : ι → ℕ+) (i : ι) : w.bound (N i) ≤ w.bound (∏ j, N j) := by
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1
/-- 选取满足所列约束的 N''。 -/ theorem placeBound (hL : NumFieldPlaceCond) (hP : NumFieldAdjoinCond) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (A : V.Divisor) (a : Fin (q + 1) → V.K)
    (ha : ∀ i, A.EqnCond_3 (𝒜.U i) (a i)) (m : ℕ) (σ₀ : V.K) (hσ : A.WittVectorMvPolyCond m σ₀) (N : ℕ+) :
    ∃ N'' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (c : PlaceA F → Fin (q + 1)),
      (∀ w, P.pt ∈ (𝒜.U (c w)).1) → P.pt ∉ A.supportEq_2 → IsUnitAt P.pt σ₀ →
      (∀ (w : PlaceA F) j, w.norm (P.valueAux (𝒜.t (c w) j)) ≤ w.bound N) →
        (fun w : PlaceA F ↦ -Real.log (w.norm (P.valueAux (a (c w))))).support.Finite ∧
          -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w : PlaceA F, -Real.log (w.norm (P.valueAux (a (c w)))) := by
  classical
  have hmem : ∀ i, σ₀ * a i ^ m ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    (𝒜.coordinates i _).1 fun x hx => by
      have he := A.eqnNeZero x
      have h : σ₀ * a i ^ m = σ₀ * A.eqn x ^ m * (a i / A.eqn x) ^ m := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m he)]
      rw [h]
      exact (localRing x).mul_mem (hσ x) ((localRing x).pow_mem (ha i x hx).2.1 m)
  choose N' hN' using fun i => hP k V (Fin s) (𝒜.t i) _ (hmem i) N
  refine ⟨∏ i, N' i, fun F _ _ _ P c hc hA hCardEq_12 ht => ?_⟩
  have hunit : ∀ w, IsUnitAt P.pt (a (c w)) := fun w => by
    have h2 : IsUnitAt P.pt (A.eqn P.pt) := by
      by_contra h
      exact hA h
    have h3 := (ha (c w) P.pt (hc w)).mul h2
    rwa [div_mul_cancel₀ _ (A.eqnNeZero _)] at h3
  have hx0 : P.valueAux σ₀ ≠ 0 := P.valueIff.2 hCardEq_12
  have key : ∀ w : PlaceA F, Real.log (w.norm (P.valueAux σ₀)) - Real.log (w.bound (∏ i, N' i)) ≤
      m * -Real.log (w.norm (P.valueAux (a (c w)))) := fun w => by
    have hreg : ∀ j, RegAt P.pt (𝒜.t (c w) j) := fun j =>
      (𝒜.coordinates (c w) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hc w)
    obtain ⟨-, hle⟩ := hN' (c w) F P w hreg (ht w)
    rw [P.mulDistinct hCardEq_12.2.1 ((localRing P.pt).pow_mem (hunit w).2.1 m), valueEq_5 P (hunit w).2.1,
      ((hL F).1 w _ _).1, normEqFn hL] at hle
    have hx := normPos hL w hx0
    have hy := normPos hL w (P.valueIff.2 (hunit w))
    have h := Real.log_le_log (by positivity) (hle.trans (boundBound_10 hL w N' (c w)))
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    rw [mul_neg]
    linarith
  have hpiece : ∀ i, {w : PlaceA F | P.valueAux (a i) ≠ 0 ∧ w.norm (P.valueAux (a i)) ≠ 1}.Finite := fun i => by
    by_cases h : P.valueAux (a i) = 0
    · exact Set.finite_empty.subset fun w hw => hw.1 h
    · exact ((hL F).2.2.1 _ h).1.subset fun w hw => hw.2
  have hfin : (fun w : PlaceA F ↦ -Real.log (w.norm (P.valueAux (a (c w))))).support.Finite := by
    refine (Set.finite_iUnion hpiece).subset fun w hw => Set.mem_iUnion.2 ⟨c w, ?_⟩
    refine ⟨P.valueIff.2 (hunit w), fun h1 => hw ?_⟩
    simp [h1]
  have h1 : (fun w : PlaceA F ↦ Real.log (w.norm (P.valueAux σ₀))).support.Finite :=
    ((hL F).2.2.1 _ hx0).1.subset fun w hw h => hw (by simp [h])
  have inlInr : (((∏ i, N' i : ℕ+) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have h2 : (fun w : PlaceA F ↦ Real.log (w.bound (∏ i, N' i))).support.Finite :=
    ((hL F).2.2.1 _ inlInr).1.subset fun w hw h => hw (by simp only [PlaceA.bound, h, inv_one, max_self, Real.log_one])
  have hsum := finsum_le_finsum ((h1.union h2).subset (Function.support_sub _ _))
    (hfin.subset (Function.support_mul_subset_right _ _)) key
  rw [finsum_sub_distrib h1 h2, ((hL F).2.2.1 _ hx0).2, (hL F).2.2.2.1, ← mul_finsum] at hsum
  exact ⟨hfin, by linarith⟩
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M75123 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 选取 i 使 𝒜.IsMaxSet P w i。 -/ theorem exists_isMaxOrderIndexSet {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : PlaceA F) :
    ∃ i, 𝒜.IsMaxSet P w i := by
  classical
  obtain ⟨i, hi, hminAux⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.valueAux (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.valueAux (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.valueAux (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := hminAux i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.valueAux (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M40159 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 选取 φ 使 K.RegAtEqnCond (φ • dim4 τ)。 -/ theorem existsDim_2 (hR : RankDimCond) (hD : NumFieldDimCond) (hE : NumFieldCharZeroCond) {k : Type}
    [Field k] [NumberField k] {V : Variety k} (K : V.Divisor) (hK : K.IsHomogEvalCond) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.RegAtEqnCond (φ • dim4 τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, evalEqPoly, hderAux⟩ := hD k V τ hτ
  obtain ⟨E, hVolumeBound, hEi⟩ := hE k V.K V.dim (hR k V) evalEqPoly
  have h1 : E (dim4 τ) = 1 := by
    have hm : (Matrix.of fun i j => evalEqPoly j (τ i)) = 1 := by
      ext i j
      simp [hderAux, Matrix.one_apply]
    rw [dim4, hVolumeBound, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have hSc4 : ω = E ω • dim4 τ := by
    apply hEi
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← hSc4]
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M97119 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 证明加入新坐标后的代数关系界。 -/ private theorem algOfSize_6 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩
/-- 选取 g 使 n ≤ g。 -/ private theorem nBound_45 {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩
/-- 估计 Real.log (w.bound N₁) 的上界。 -/ private theorem logBound_137 (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)
/-- 证明条件 IsUnitAt x f。 -/ private theorem hDEqn {k : Type} [Field k] {V : Variety k} {D : V.Divisor} {U : V.X.affineOpens}
    {f : V.K} (hf : D.EqnCond_3 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.supportEq_2) : IsUnitAt x f := by
  have hu : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.eqnNeZero x)] at h
/-- 证明集合的有限性。 -/ private theorem placeGtLog (hL : NumFieldPlaceCond) {k : Type} [Field k] {V : Variety k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.PtA F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt P.pt (f i))
    (c : PlaceA F → Fin (q + 1)) : (fun w : PlaceA F => -Real.log (w.norm (P.valueAux (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.valueIff).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]
/-- 选取满足条件的自然数 g。 -/ theorem ptsLeEval (hL : NumFieldPlaceCond) (isInt181 : NumFieldEqnCondCond) (containsSpecialLinearLog : NumFieldCond_9) (finrankAux_22 : NumFieldDimCond)
    (hRankEqDim : RankDimCond) (formHeight : NumFieldCharZeroCond) (finrankAux_27 : NumFieldAdjoinCond) (finrankAux_25 : NumFieldAffineOpensCond)
    (finrankAux_26 : ClosedsSupportEqCond) {G₀ : ℕ → ℕ} (finrankAux_28 : NumFieldPointCond G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : NumFieldDimCond_4 e err) (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ)
    (D : Fin p → V.Divisor) (hK : K.IsHomogEvalCond) (hA : A.AtTopDimCond) (hD : ∀ i, (D i).IsClosedPresheafCond) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (hXEq_3 submoduleSubfield_3 : V.LocalHeight) (logDiscr : Fin p → V.LocalHeight), K.IsWeilFunction hXEq_3 → A.IsWeilFunction submoduleSubfield_3 →
        (∀ i, (D i).IsWeilFunction (logDiscr i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.PtA F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (PlaceA F)) (j : T → Fin p),
            hXEq_3.height P + (∑ w : T, (logDiscr (j w) F P w - w.1.logNorm)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * submoduleSubfield_3.height P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := containsSpecialLinearLog k V A hA
  let elimAux_173 : Option (Option (Fin p)) → V.Divisor := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, hNeA, heq⟩ := isInt181 k V (Option (Option (Fin p))) elimAux_173
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := existsDim_2 hRankEqDim finrankAux_22 formHeight K hK 𝒜.τ 𝒜.independent
  choose sz htLeRk using (finrankAux_22 k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := nBound_45
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have modelCond_11 : 𝒜.CardAbs g := ⟨by omega, fun i j => algOfSize_6 (hgb (.inl (i, j))) (htLeRk _)⟩
  have hasCompactSupportAux_6 : AlgOfSize g 𝒜.τ φ := algOfSize_6 (by omega) (htLeRk φ)
  have hfsImpl : ∀ o i, AlgOfSize g 𝒜.τ (f o i) := fun o i => algOfSize_6 (hgb (.inr (.inl (o, i)))) (htLeRk _)
  have sizedAux_31 : ∀ l, AlgOfSize g 𝒜.τ (σ l) := fun l => algOfSize_6 (hgb (.inr (.inr l))) (htLeRk _)
  have hmgAux : m ≤ g := by omega
  have hSingleEqBy : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, hZImpl, hZP⟩ := exClosedsMvP finrankAux_26 𝒜 hNeA (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) elimAux_173
  refine ⟨Z, hZImpl, fun hXEq_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr => ?_⟩
  let N : ℕ+ := factorial (G₀ g)
  obtain ⟨SubfieldAlgIndependent_2, ext15⟩ := normLeBound_2 hL finrankAux_25 𝒜 K hXEq_3 (f none) hValueNonneg_38 (hf none) N
  obtain ⟨MulIdentityElimBoundCondition, hNoetherian⟩ := normLeBound_2 hL finrankAux_25 𝒜 A submoduleSubfield_3 (f (some none)) hlAImpl (hf (some none)) N
  choose PolyEvalCond transcendentalZMod using fun i => normLeBound_2 hL finrankAux_25 𝒜 (D i) (logDiscr i) (f (some (some i))) (hOneLeLogDiscr i)
    (hf (some (some i))) N
  obtain ⟨N'', hNLeM⟩ := placeBound hL finrankAux_27 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let GsDist : ℕ+ := SubfieldAlgIndependent_2 * MulIdentityElimBoundCondition * ∏ i, PolyEvalCond i
  have hFinrankLeFactorial : SubfieldAlgIndependent_2 ∣ GsDist := dvd_mul_of_dvd_left (dvd_mul_right SubfieldAlgIndependent_2 MulIdentityElimBoundCondition) _
  have hdA : MulIdentityElimBoundCondition ∣ GsDist := dvd_mul_of_dvd_left (dvd_mul_left MulIdentityElimBoundCondition SubfieldAlgIndependent_2) _
  have hDBound : ∀ i, PolyEvalCond i ∣ GsDist := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (GsDist : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P hAddLeZ hE T j => ?_⟩
  obtain ⟨hallAux, hunit, hsupp, hExceptionalEq⟩ := hZP F P hAddLeZ
  have hResolveLeftEq_2 := (finrankAux_28 g k V q s 𝒜 modelCond_11 F P hallAux).resolve_left
    (hExceptionalEq _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => exists_isMaxOrderIndexSet 𝒜 P ⟨0, hallAux 0⟩ w
  have hcoord : ∀ (w : PlaceA F) j, w.norm (P.valueAux (𝒜.t (c w) j)) ≤ w.bound N := fun w => hResolveLeftEq_2 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ modelCond_11 hφ hasCompactSupportAux_6
    (fun i => ⟨hf none i, hfsImpl none i⟩) hσ hmgAux sizedAux_31 (fun i => ⟨hf (some none) i, hfsImpl (some none) i⟩) F P hallAux).resolve_left
    (hExceptionalEq _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), hfsImpl _ _⟩)
  obtain ⟨locAux_64, hLogBound_42⟩ : ∃ u : PlaceA F → ℝ, ∀ w (h : w ∈ T), u w = logDiscr (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then logDiscr (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨sm51, hAlgEqEval2⟩ : ∃ u : PlaceA F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.valueAux (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.valueAux (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have hSLeMul_2 : ∑ w : T, (logDiscr (j w) F P w - w.1.logNorm) = ∑ w ∈ T, (locAux_64 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hLogBound_42 w w.2]
  have hLogEq_54 : ∑ w : T, (-Real.log (w.1.norm (P.valueAux (f (some (some (j w))) (c w)))) - w.1.logNorm) =
      ∑ w ∈ T, (sm51 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hAlgEqEval2 w w.2]
  have aevalPderiv_5 : ∀ w : PlaceA F, |hXEq_3 F P w - -Real.log (w.norm (P.valueAux (f none (c w))))| ≤ Real.log (w.bound GsDist) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (ext15 F P w (c w) (hc w).1 (hsupp none) (hcoord w)).trans (logBound_137 hL w hFinrankLeFactorial)
  have hAb : ∀ w : PlaceA F, |submoduleSubfield_3 F P w - -Real.log (w.norm (P.valueAux (f (some none) (c w))))| ≤
      Real.log (w.bound GsDist) := fun w => by
    rw [sub_neg_eq_add]
    exact (hNoetherian F P w (c w) (hc w).1 (hsupp (some none)) (hcoord w)).trans (logBound_137 hL w hdA)
  have hDb : ∀ w ∈ T, locAux_64 w ≤ sm51 w + Real.log (w.bound GsDist) := fun w hw => by
    rw [hLogBound_42 w hw, hAlgEqEval2 w hw]
    have h₁ := (le_abs_self _).trans
      (transcendentalZMod (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (hcoord w))
    have h₂ := logBound_137 hL w (hDBound (j ⟨w, hw⟩))
    linarith
  have hfK := placeGtLog hL P (f none)
    (fun i => hDEqn (hf none i) (hallAux i) (hsupp none)) c
  have hlowAux := hNLeM F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) hcoord
  have hest := sumLeSubmodSubfield hL GsDist N'' (fun w => hXEq_3 F P w) (fun w => submoduleSubfield_3 F P w)
    (fun w => -Real.log (w.norm (P.valueAux (f none (c w)))))
    (fun w => -Real.log (w.norm (P.valueAux (f (some none) (c w))))) locAux_64 sm51 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 hSingleEqBy hfK hlowAux.1 aevalPderiv_5 hAb hDb
    (by rw [← hLogEq_54]; exact hineq) hlowAux.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hdegAux : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [hSLeMul_2] at ⊢
  unfold LocalHeight.height
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [hdegAux] at hest
  linarith [hest]
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M10999 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 证明条件 NumFieldClosedsCond_4。 -/ theorem formHeightAux_8 (hL : NumFieldPlaceCond) (isInt181 : NumFieldEqnCondCond) (containsSpecialLinearLog : NumFieldCond_9) (finrankAux_22 : NumFieldDimCond)
    (hRankEqDim : RankDimCond) (formHeight : NumFieldCharZeroCond) (finrankAux_27 : NumFieldAdjoinCond) (finrankAux_25 : NumFieldAffineOpensCond)
    (finrankAux_26 : ClosedsSupportEqCond) {G₀ : ℕ → ℕ} (finrankAux_28 : NumFieldPointCond G₀) {G : ℕ → ℕ} (h : NumFieldPointCond_5 G) : NumFieldClosedsCond_4 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := ptsLeEval hL isInt181 containsSpecialLinearLog finrankAux_22 hRankEqDim formHeight finrankAux_27 finrankAux_25 finrankAux_26 finrankAux_28 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, hZImpl, insertOnePoint⟩ := hg {G g}
  refine ⟨Z, hZImpl, fun hXEq_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr r => ?_⟩
  obtain ⟨C, hC⟩ := insertOnePoint hXEq_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j => ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have hHcoordEachEq : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have hGLeMul : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d => G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le hHcoordEachEq))
  have hL0Aux : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have hErrBd : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hGLeMul (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have hCm : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * submoduleSubfield_3.height P + C := key
    _ ≤ ε * submoduleSubfield_3.height P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M71467 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
/-- 证明条件 NumFieldClosedsCond。 -/ theorem errFormHeight (hL : NumFieldPlaceCond) (isInt181 : NumFieldEqnCondCond) (containsSpecialLinearLog : NumFieldCond_9) (finrankAux_22 : NumFieldDimCond)
    (hRankEqDim : RankDimCond) (formHeight : NumFieldCharZeroCond) (finrankAux_27 : NumFieldAdjoinCond) (finrankAux_25 : NumFieldAffineOpensCond)
    (finrankAux_26 : ClosedsSupportEqCond) {G₀ : ℕ → ℕ} (finrankAux_28 : NumFieldPointCond G₀) {G : ℕ → ℕ} (h : NumFieldPointCond_2 G) : NumFieldClosedsCond := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := ptsLeEval (e := atSum G) (err := fun g d L ↦ L + G (g + d)) hL isInt181 containsSpecialLinearLog finrankAux_22 hRankEqDim formHeight
    finrankAux_27 finrankAux_25 finrankAux_26 finrankAux_28 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, hZImpl, insertOnePoint⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (atSum G g))
  refine ⟨Z, hZImpl, fun hXEq_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr ↦ ?_⟩
  obtain ⟨C, hC⟩ := insertOnePoint hXEq_3 submoduleSubfield_3 logDiscr hValueNonneg_38 hlAImpl hOneLeLogDiscr
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have hdegAux : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have hFinrankEqMemRange : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hdegAux)
  have hGLeMul : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) hFinrankEqMemRange
  have hbound := hC F P hP (Finset.mem_image_of_mem _ hFinrankEqMemRange) T j
  have hdivAux : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast hGLeMul
  simp only [add_div] at hbound
  unfold logDiscr_9
  linarith
end Arithmetic.IsComplete.ArithCond_9
end
end

/- P.M68802 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_57
open TopologicalSpace Variety
/-- 选取满足条件的有限集 T。 -/ theorem sumEq_308 {α : Type*} {l : α → ℝ} (hl : l.support.Finite)
    (p : α → Prop) :
    ∃ T : Finset α, (∀ w ∈ T, p w) ∧ ∑ᶠ (w : α) (_ : p w), l w = ∑ w ∈ T, l w := by
  classical
  refine ⟨hl.toFinset.filter p, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hl.toFinset.filter p)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [finsum_eq_if, (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Function.mem_support, finsum_eq_if] at hw
    split_ifs at hw with hp
    · simp [hp, hw]
    · exact absurd rfl hw
/-- 证明 w.logNorm 非负。 -/ theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (w : PlaceA F) : 0 ≤ w.logNorm := by
  cases w with
  | inl v => simp [PlaceA.logNorm]
  | inr v => exact Real.log_natCast_nonneg _
/-- 选取 Z' 使 Z' ≠ ⊤。 -/ theorem supportEqDistinct (hU : ClosedsSupportEqCond) {k : Type} [Field k] {V : Variety k}
    (D : V.Divisor) (Z : Closeds V.X) (hZImpl : Z ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ Z ≤ Z' ∧ D.supportEq_2 ⊆ Z' := by
  obtain ⟨-, hsupp, hunion⟩ := hU k V
  obtain ⟨Z₁, dependsOn15, hs⟩ := hsupp D
  obtain ⟨Z', hZ', hle⟩ :=
    hunion Bool (fun b => if b then Z else Z₁) (by intro b; cases b <;> simpa)
  exact ⟨Z', hZ', by simpa using hle true,
    hs.trans (by simpa using SetLike.coe_subset_coe.2 (hle false))⟩
end Arithmetic.IsComplete.ArithCond_57
end
end

/- P.M89400 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_57
open NumberField Module TopologicalSpace Variety
/-- 选取 T₁ 等，使所列约束同时成立。 -/ private theorem minLeSum_2 {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith
/-- 证明条件 NumFieldClosedsCond_2。 -/ theorem logDiscrSubmodSubfield_2 (hW : NumFieldPointCond_4) (hU : ClosedsSupportEqCond) (hS : NumFieldBelowCond)
    (h : NumFieldClosedsCond) : NumFieldClosedsCond_2 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, dependsOnAux_13, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, hZImpl, hIteFalse_3, extAux_22⟩ := supportEqDistinct hU D Z₀ dependsOnAux_13
  refine ⟨Z, hZImpl, fun S hXEq_3 logDiscr submoduleSubfield_3 hValueNonneg_38 hOneLeLogDiscr hlAImpl => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H hXEq_3 submoduleSubfield_3 (fun _ => logDiscr) hValueNonneg_38 hlAImpl (fun _ => hOneLeLogDiscr)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hr P hP => ?_⟩
  have hfin := hW k V D logDiscr hOneLeLogDiscr F P fun hx => hP (extAux_22 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    minLeSum_2 (n := fun w : PlaceA F => w.logNorm) hfin logNonneg_3
      (fun w => ∃ v ∈ S, w.LiesOver v) (fun w => ∀ v ∈ S, ¬ w.LiesOver v) fun w => by simp
  have hT := hC₀ F hr P (fun hx => hP (hIteFalse_3 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => logDiscr F P w - w.logNorm)] at hT
  have hIteFalse_2 := hC F T₁ hT₁
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have hRk36 : (∑ w ∈ T₁, w.logNorm) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _)
      (hIteFalse_2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  change hXEq_3.height P + (∑ᶠ w, logDiscr F P w) / finrank k F ≤
    (∑ᶠ (w : PlaceA F) (_ : ∀ v ∈ S, ¬ w.LiesOver v), min (logDiscr F P w) w.logNorm) / finrank k F +
      logDiscr_9 k F + ε * submoduleSubfield_3.height P + (C₀ + max C 0)
  linarith
end Arithmetic.IsComplete.ArithCond_57
end
end

/- P.M99377 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_57
open NumberField Module TopologicalSpace Variety
/-- 证明条件 NumFieldClosedsCond_3。 -/ theorem hrestLogDiscr (hW : NumFieldPointCond_4) (hU : ClosedsSupportEqCond) (hS : NumFieldBelowCond)
    (h : NumFieldClosedsCond) : NumFieldClosedsCond_3 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, dependsOnAux_13, hrestA⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, hZImpl, hIteFalse_3, extAux_22⟩ := supportEqDistinct hU D Z₀ dependsOnAux_13
  refine ⟨Z, hZImpl, fun S hXEq_3 logDiscr submoduleSubfield_3 hValueNonneg_38 hOneLeLogDiscr hlAImpl => ?_⟩
  obtain ⟨C₀, hC₀⟩ := hrestA hXEq_3 submoduleSubfield_3 (fun _ => logDiscr) hValueNonneg_38 hlAImpl (fun _ => hOneLeLogDiscr)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have hdAux : P.pt ∉ D.supportEq_2 := fun hx => hP (extAux_22 hx)
  obtain ⟨T, hTS, hT⟩ := sumEq_308 (hW k V D logDiscr hOneLeLogDiscr F P hdAux)
    (fun w : PlaceA F => ∃ v ∈ S, w.LiesOver v)
  have key := hC₀ F hF P (fun hx => hP (hIteFalse_3 hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => logDiscr F P w - w.logNorm), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.logNorm) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have hAddBound_28 : logDiscr.placeFinrank P S = (∑ w ∈ T, logDiscr F P w) / finrank k F := by
    rw [LocalHeight.placeFinrank, hT]
  rw [hAddBound_28]
  linarith
end Arithmetic.IsComplete.ArithCond_57
end
end

/- P.M20412 -/
section
noncomputable section
namespace Arithmetic.IsComplete.ArithCond_57
open NumberField Module TopologicalSpace Variety
/-- 证明条件 NumFieldClosedsCond_5。 -/ theorem hKHD (h : NumFieldClosedsCond_4) : NumFieldClosedsCond_5 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, hZImpl, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, hZImpl, fun F _ _ _ S hXEq_3 logDiscr submoduleSubfield_3 hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H hXEq_3 submoduleSubfield_3 (fun _ => logDiscr) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.logNorm) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => logDiscr F P w - PlaceA.logNorm w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith
end Arithmetic.IsComplete.ArithCond_57
end
end

/- P.M21800 -/
section
namespace Arithmetic.IsComplete
open ArithCond_57
/-- 证明条件 ArithCond_57。 -/ theorem arithmeticAux_155 : ArithCond_57 := fun _ hW hU hS =>
  ⟨fun h =>
    ⟨hrestLogDiscr hW hU hS h, logDiscrSubmodSubfield_2 hW hU hS h⟩,
    hKHD⟩
end Arithmetic.IsComplete
end

/- P.M66622 -/
section
namespace Arithmetic.IsComplete
/-- 证明条件 ArithCond_9。 -/ theorem formHeightAux_3 : ArithCond_9 := fun hL isInt181 containsSpecialLinearLog finrankAux_22 hRankEqDim formHeight finrankAux_27 finrankAux_25 finrankAux_26 _ finrankAux_28 _ ↦
  ⟨ArithCond_9.errFormHeight hL isInt181 containsSpecialLinearLog finrankAux_22 hRankEqDim formHeight finrankAux_27 finrankAux_25 finrankAux_26 finrankAux_28,
    ArithCond_9.formHeightAux_8 hL isInt181 containsSpecialLinearLog finrankAux_22 hRankEqDim formHeight finrankAux_27 finrankAux_25 finrankAux_26 finrankAux_28⟩
end Arithmetic.IsComplete
end

/- P.M16970 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
/-- 证明条件 ChainValid。 -/ theorem bGtCardMembership (bGt : MonotoneCondCond) (rankLePow : ArithCond_16) (cardMembership : HeightResidueShortCoversData)
    (passAux : CardCondArithCond) (wide : ExplicitInequalitiesEffectiveForm_2) (filter2 : ExplicitInequalitiesEffectiveForm_3) (trueGt : EffectiveFormExplicitInequalities)
    (mvPolyDistinct : ExplicitInequalitiesEffectiveForm) (root : ArithCond_26) (trace : ArithCond_31)
    (descendsImpl : ArithCond_29) (cover : ExplicitInequalitiesEffectiveForm_4) (arithmeticEffectiveForm_2 : TaylorExpansionCond)
    (maxAux_9 : RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (AbcPoly.towerSz AbcPoly.ar7)) (pass : BlockSizeCardCond blockSize)
    (clear : WittTaylorExpansion.PrimeCharPCond_8) (elim : WittVan.MvPIsHom) (lifts : IdealMvPolyCond_9)
    (sizes : FinitePlaceCoreTheory.NumFieldInfinitePlaceCond_4) (a : ℕ) : ChainValid (exLogCard a 7) (ModelIsAdmissibleCond_2 a) :=
  bGtLtSuccSelf ⟨bGt, rankLePow, cardMembership, passAux, wide, filter2, trueGt, mvPolyDistinct, root, trace, descendsImpl,
    cover, arithmeticEffectiveForm_2, cardUnit, subsingletonOrNontrivial, algebraicClosureIdealMap, hCompSubring,
    hstepIsAdmissible, clearHstep, hDPowBound, hstepCard, sizesStep⟩
    maxAux_9 pass clear elim lifts sizes a
end Arithmetic.V.SubIffFam
end

/- P.M81242 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond CharZeroMvPolyCond_8)
open Fintype (card)
/-- 取值为 2 ^ 2 ^ L。 -/ def size (L : ℕ) : ℕ := 2 ^ 2 ^ L
/-- 取值为 (1000 * (a + 1)) ^ k。 -/ def dimA (a k : ℕ) : ℕ := (1000 * (a + 1)) ^ k
/-- 要求存在 P 使 P ≠ 0。 -/ def Sized (X L : ℕ) {σ K : Type} [CommRing K] (y : σ → K) (f : K) : Prop :=
  ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ MatDer X (size L) P ∧ aeval (fun o : Option σ => o.elim f y) P = 0
/-- 汇集 K、s 等数据。 -/ structure Germ (F : Type) [Field F] : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis ℚ T
  D : Fin s → Derivation ℚ K K
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
  z : PtA K F
  isLocal : SubmonoidEtaleCoordinatesIsOpenData z
  mvPolyEqEval : Subfield.closure (z.A : Set K) = ⊤
  mem : ∀ i, T i ∈ z.A
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType81242 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection81242Aux1Part0 : projectionType81242 @Germ.field := @Germ.field
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection81242Aux1Part1 : projectionType81242 @Germ.charZero := @Germ.charZero
namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)
/-- 规定 f ∈ 𝒢.z.A ∧ Sized X L 𝒢.T f。 -/ def CoeffEvalH (X L : ℕ) (f : 𝒢.K) : Prop := f ∈ 𝒢.z.A ∧ Sized X L 𝒢.T f
/-- 规定 LinearIndependent 的适用条件。 -/ def LeadInlCarrier (X L : ℕ) {κ : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  LinearIndependent 𝒢.K v ∧ ∀ a i, 𝒢.CoeffEvalH X L (v a (𝒢.T i))
/-- 规定 𝒢.LeadInlCarrier X L (Sum.elim v u) 等条件。 -/ def Eval2 (X L : ℕ) {κ β : Type} [Fintype κ] [Fintype β] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop := 𝒢.LeadInlCarrier X L (Sum.elim v u) ∧ card κ + card β = 𝒢.s
/-- 用矩阵定义 mvPIffEval。 -/ def mvPIffEval {κ ι : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) : Matrix κ ι F :=
  Matrix.of fun a l => 𝒢.z.val (v a (f l))
/-- 规定 𝒢.s ≤ a 等条件。 -/ def MidMask (a X L k : ℕ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 2 ≤ X ∧
  ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → MatDer X (size (L + dimA a k)) H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0
/-- 规定 𝒢.s ≤ a 等条件。 -/ def DisjointSubgroupEquivCond (a X L L' : ℕ) (J : ℝ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 0 < L ∧ 2 ≤ X ∧
  ∃ m : ℕ, ((m + 2) ^ size L' : ℕ) * Real.log X ≤ J ∧
    ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → Arithmetic.CharZeroH (size L') m J H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0
/-- 规定 card ι ≤ a 等条件。 -/ def NormalizedUnitProximity (a X L : ℕ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  card ι ≤ a ∧ ∀ l, 𝒢.CoeffEvalH X L (f l) ∧ 𝒢.z.val (f l) ≠ 0
/-- 规定 𝒢.NormalizedUnitProximity a X L f 等条件。 -/ def GenElim (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  𝒢.NormalizedUnitProximity a X L f ∧ ∑ l, logHeight₁ (𝒢.z.val (f l)) ≤ a * J
/-- 汇集 j、e 等数据。 -/ structure EtaleCoordinatesCoordConstPrimesData {F' : Type} [Field F'] [Algebra F F'] (𝒢' : Germ F') where
  j : 𝒢.K →+* 𝒢'.K
  e : Fin 𝒢.s ↪ Fin 𝒢'.s
  coord : ∀ i, 𝒢'.T (e i) = j (𝒢.T i)
  val : ∀ x ∈ 𝒢.z.A, j x ∈ 𝒢'.z.A ∧ 𝒢'.z.val (j x) = algebraMap F F' (𝒢.z.val x)
  deriv : ∀ x, (∀ i, 𝒢'.D (e i) (j x) = j (𝒢.D i x)) ∧ ∀ k ∉ Set.range e, 𝒢'.D k (j x) = 0
end Germ
/-- 规定所给表示的规模界。 -/ def CharZeroMvPolyCond_47 : Prop := ∀ (a X L : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (h : MvPolynomial ι ℤ) (x : ι → K), card ι ≤ 2 ^ (a + 2) → a ≤ L → 2 ≤ X →
  (∀ i, MatDer X (size L) (ρ i)) → MatDer X (size L) h → AevalPderivCond T ρ x →
    Sized X (L + 900 * (a + 1)) (fun t : T => x t) (aeval x h)
/-- 逐一检验参数所需的条件。 -/ def CharZeroIsTranscendenceBasis : Prop := ∀ (a X L s : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Fin s → K) (y : ι → K),
  IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, Sized X L T (y l)) →
    (∀ P, MatDer X (size L) P → Sized X (L + dimA a 1) T (aeval y P)) ∧ ∀ f, Sized X L T f → AlgebraicIndependent ℚ y →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f → Sized X (L + dimA a 1) y f
/-- 要求存在 P 等，使所列约束同时成立。 -/ def CharZeroIsTranscendenceBasis_3 : Prop := ∀ (a X L s : ℕ) (K μ : Type) [Field K] [CharZero K] [Fintype μ] (T : Fin s → K) (y : μ → K)
  (b : K), IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, Sized X L T (y m)) → Sized X L T b →
  IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → ∃ (P : Polynomial (MvPolynomial μ ℤ)) (N : ℕ), 0 < N ∧
    P.leadingCoeff = C (N : ℤ) ∧ submoduleMatrix.NumberFieldSide.NatDegreeCoeffCond X (size (L + dimA a 3)) P ∧ P.eval₂ (aeval y).toRingHom b = 0
/-- 规定所列各项多项式取值条件。 -/ def CharZeroGermCond : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.CoeffEvalH X L f → 𝒢.CoeffEvalH X' L' f) ∧ (2 ≤ X → 𝒢.LeadInlCarrier X L 𝒢.D ∧ ∀ i, 𝒢.CoeffEvalH X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a →
    (∀ l, 𝒢.CoeffEvalH X L (y l)) → MatDer X (size L) P → 𝒢.CoeffEvalH X (L + dimA a 1) (aeval y P)) ∧
  (∀ f, 𝒢.MidMask a X L 0 → 𝒢.CoeffEvalH X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.CoeffEvalH X (L + 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.MidMask a X L 2 → 𝒢.CoeffEvalH X L f → (∀ i, 𝒢.CoeffEvalH X L (v (𝒢.T i))) →
    𝒢.CoeffEvalH X (L + dimA a 2) (v f)) ∧
  ∀ L' J, 𝒢.DisjointSubgroupEquivCond a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧ ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ →
    (L₁' ≤ L' → 𝒢.DisjointSubgroupEquivCond a₁ X L₁ L₁' J) ∧ (∀ k, L₁ + dimA a₁ k ≤ L' → 𝒢.MidMask a₁ X L₁ k) ∧
    ∀ k, L₁ + dimA a₁ k < L' → 𝒢.MidMask a₁ (X ^ 2 ^ size L₁) L₁ k
/-- 规定两组条件等价。 -/ def PrimeCharPCond_4 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ), 𝒢.MidMask a X L 2 →
  (∀ (μ ν : Type) [Fintype μ] [Fintype ν] (M : Matrix μ ν 𝒢.K), card ν ≤ a → (∀ i j, 𝒢.CoeffEvalH X L (M i j)) →
    (M.map 𝒢.z.val).rank = M.rank) ∧
  (∀ (μ : Type) [Fintype μ] [DecidableEq μ] (M : Matrix μ μ 𝒢.K), card μ ≤ a → (∀ i j, 𝒢.CoeffEvalH X L (M i j)) →
    𝒢.CoeffEvalH X (L + dimA a 2) M.det ∧ (∀ i j, 𝒢.CoeffEvalH X (L + dimA a 2) (M⁻¹ i j)) ∧ M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹) ∧
  ∀ (κ : Type) [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X L v → card κ ≤ 𝒢.s ∧
    (∀ c : κ → 𝒢.K, (∀ i, 𝒢.CoeffEvalH X L ((∑ b, c b • v b) (𝒢.T i))) → ∀ b, 𝒢.CoeffEvalH X (L + dimA a 2) (c b)) ∧
    ∀ (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K), (∀ m i, 𝒢.CoeffEvalH X L (A m i)) → (∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X (L + dimA a 2) (Sum.elim v u) ∧ ∀ d : Derivation ℚ 𝒢.K 𝒢.K,
        d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔ ∀ m, ∑ i, A m i * d (𝒢.T i) = 0
/-- 要求存在满足条件的矩阵 P。 -/ def CharZeroGermCond_2 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (t : κ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.MidMask a X L 3 → 𝒢.NormalizedUnitProximity a X L t → 𝒢.LeadInlCarrier X L v →
  matrixDet_2 v t ≠ 0 → ∃ P : Matrix κ κ 𝒢.K, let v' := fun i => ∑ b, P i b • v b
    (∀ i b, 𝒢.CoeffEvalH X (L + dimA a 3) (P i b)) ∧ P.map 𝒢.z.val = (matrixAux_80 (𝒢.z.val ∘ t) (𝒢.mvPIffEval v t) id)⁻¹ ∧
    (matrixAux_80 (𝒢.z.val ∘ t) (𝒢.mvPIffEval v t) id).det ≠ 0 ∧ 𝒢.LeadInlCarrier X (L + dimA a 3) v' ∧
    (∀ i k, v' i (t k) = if i = k then t k else 0) ∧
    (ArithCond_18 (Submodule.span 𝒢.K (Set.range v)) → ∀ i k, ⁅v' i, v' k⁆ = 0)
/-- 规定所列各项多项式取值条件。 -/ def InrInlCarrier : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (β : Type) [Fintype β] (y : β → 𝒢.K),
  (AlgebraicIndependent ℚ y ↔ LinearIndependent 𝒢.K fun b i => 𝒢.D i (y b)) ∧ ∀ (a X L : ℕ) (f : 𝒢.K),
    𝒢.MidMask a X L 2 → AlgebraicIndependent ℚ y → (∀ b, 𝒢.CoeffEvalH X L (y b)) → 𝒢.CoeffEvalH X L f →
    (∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0) → ∃ P : MvPolynomial (Option β) ℤ,
      MatDer X (size (L + dimA a 2)) P ∧ aeval (fun o : Option β => o.elim f y) P = 0 ∧
        aeval (fun o : Option β => 𝒢.z.val (o.elim f y)) (pderiv none P) ≠ 0
/-- 限制 w (𝒢.z.val b) 的上界。 -/ def CharZeroGermCond_7 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L d : ℕ) (μ : Type) [Fintype μ]
  (y : μ → 𝒢.K) (b : 𝒢.K) (w : AbsoluteValue F ℝ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, 𝒢.CoeffEvalH X L (y m)) →
  𝒢.CoeffEvalH X L b → IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → (∀ n : ℕ, n ≠ 0 → 1 ≤ w n * n ^ d) →
  (∀ m, w (𝒢.z.val (y m)) ≤ 1) → w (𝒢.z.val b) ≤ X ^ ((d + 1) * size (L + dimA a 4))
/-- 要求存在 𝒢' 等，使所列约束同时成立。 -/ def CharZeroGermCond_4 : Prop := ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (a X L : ℕ)
  (π τ : Type) [Fintype π] [Fintype τ] (p : π → 𝒢.K) (U : Finset τ) (ρ : τ → MvPolynomial (π ⊕ τ) ℤ) (ω : τ → F),
  𝒢.s ≤ a → a ≤ L → 2 ≤ X → card π + card τ ≤ 2 ^ a → (∀ k, 𝒢.CoeffEvalH X L (p k)) → (∀ i, MatDer X (size L) (ρ i)) →
  AevalPderivCond U (fun i => subst (fun k => algebraMap F₀ F (𝒢.z.val (p k))) (ρ i)) ω →
    ∃ (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : τ → 𝒢'.K) (e : Fin 𝒢.s ⊕ U ≃ Fin 𝒢'.s),
      (∀ i, 𝒢'.CoeffEvalH X (L + dimA a 1) (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧ (∀ i, e (.inl i) = ε.e i) ∧
      (∀ i, 𝒢'.T (e (.inr i)) = c i) ∧ ∀ i ∉ U, aeval (Sum.elim (ε.j ∘ p) c) (ρ i) = 0
/-- 要求存在 𝒢' 等，使所列约束同时成立。 -/ def EtaleCoordinatesCardCond : Prop := ∀ (𝒢 : Germ ℚ) (a X L A : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), 𝒢.s + card τ ≤ a →
  dimA a 3 ≤ A → 𝒢.DisjointSubgroupEquivCond a X L (A ^ (2 * card τ + 2) * L) J →
    ∃ (𝒢' : Germ ℚ) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : τ → 𝒢'.K) (X' L' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' ≤ A ^ (2 * card τ + 1) * L ∧
      𝒢'.s ≤ 𝒢.s + card τ ∧ (∀ i, 𝒢'.CoeffEvalH X' L' (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧
      (∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) ∧ 𝒢'.DisjointSubgroupEquivCond a X' L' (A * L') J
/-- 规定所列各项函数芽条件。 -/ def GermSizeCond : Prop := (∀ (F₀ F : Type) [Field F₀] [Field F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
    (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (X L : ℕ) f, 𝒢.CoeffEvalH X L f → 𝒢'.CoeffEvalH X L (ε.j f)) ∧
  ∃ 𝒢 : Germ ℚ, 𝒢.s = 0 ∧ ∀ a L L' (J : ℝ), a ≤ L → 0 < L → (2 ^ size L' : ℕ) ≤ J → 𝒢.DisjointSubgroupEquivCond a 2 L L' J
/-- 排除指定的阶乘条件。 -/ def MatFld : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < a → 𝒢.DisjointSubgroupEquivCond a X L (dimA a 9 * L) J →
  𝒢.GenElim a X L J f → 𝒢.Eval2 X L v u → (∀ i l, v i (f l) = 0) → LinearIndependent ℚ (𝒢.mvPIffEval u f).row →
    ¬ ComputableFactorialCond (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPIffEval u f) (J / a)
/-- 规定条件 CharZeroMvPolyCond_47。 -/ def DualCondCond_4 : Prop := SubIffFam.MonotoneCondCond → (∀ a, SubIffFam.CharZeroMvPolyCond_4 a (SubIffFam.arithmeticAux a)^[81]) → CharZeroMvPolyCond_47
/-- 规定条件 CharZeroIsTranscendenceBasis。 -/ def DualCondCond_3 : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroMvPolyCond_47 → CharZeroIsTranscendenceBasis
/-- 规定条件 CharZeroGermCond。 -/ def DualCondCond_6 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroIsTranscendenceBasis → CharZeroGermCond
/-- 规定条件 PrimeCharPCond_4。 -/ def DualCondCond_7 : Prop := CharZeroGermCond → PrimeCharPCond_4
/-- 规定条件 CharZeroGermCond_2。 -/ def DualCondLiftCondCond_3 : Prop := CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_2
/-- 规定条件 InrInlCarrier。 -/ def LiftCountCond_3 : Prop := DualCond_2 → CharZeroIsTranscendenceBasis → CharZeroGermCond → InrInlCarrier
/-- 规定条件 CharZeroIsTranscendenceBasis_3。 -/ def DualCondLiftCondCond_2 : Prop := SubIffFam.MonotoneCondCond → (∀ a, SubIffFam.NumFieldMvPolyCond_21 a (SubIffFam.arithmeticAux a)^[81]) → CharZeroIsTranscendenceBasis →
  CharZeroIsTranscendenceBasis_3
/-- 规定条件 CharZeroGermCond_7。 -/ def DualCondLiftCondCond : Prop := CharZeroIsTranscendenceBasis_3 → CharZeroGermCond_7
/-- 规定条件 CharZeroGermCond_4。 -/ def DualCondLiftCondCond_4 : Prop := CharZeroPointCond → DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroMvPolyCond_47 → CharZeroGermCond_4
/-- 规定条件 EtaleCoordinatesCardCond。 -/ def LiftCond_9 : Prop := CharZeroMvPolyCond_8 → CharZeroGermCond → CharZeroGermCond_4 → EtaleCoordinatesCardCond
/-- 规定条件 MatFld。 -/ def UnivDualCondCond : Prop := One.NumFieldRelativeInequalityAt → MatrixCond_19 → CharZeroGermCond → PrimeCharPCond_4 → InrInlCarrier → MatFld
end Arithmetic.V.SharpForm
end
end

/- P.M24345 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory
open Fintype (card)
/-- 取值为 a + 4 + dimA (2 * a + 4) 1。 -/ private def polyE2 (a : ℕ) : ℕ := a + 4 + dimA (2 * a + 4) 1
/-- 证明 3 * polyE2 a + 1 ≤ dimA a 2。 -/ private theorem expBound_33 (a : ℕ) : 3 * polyE2 a + 1 ≤ dimA a 2 := by
  unfold polyE2 dimA
  simp only [pow_one]
  nlinarith [Nat.zero_le a]
/-- 证明 4 ≤ polyE2 a。 -/ private theorem polynomialEqBound_5 (a : ℕ) : 4 ≤ polyE2 a := by
  unfold polyE2
  omega
/-- 证明 size L ≤ size L'。 -/ private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
/-- 证明 supportCoeff (u • P) = supportCoeff P 等条件。 -/ private theorem suppCoeffE3 {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    supportCoeff (u • P) = supportCoeff P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, supportCoeffEq, totalDegree_neg]
    exact ⟨rfl, rfl⟩
/-- 化简左端为 1。 -/ private theorem supportCoeffEqOne_2 {ι : Type} (i : ι) : supportCoeff (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, supportCoeffLeNatAbs]
  rfl
/-- 证明所列各项总次数条件。 -/ private theorem supportCoeffLeCard_7 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, supportCoeff (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    supportCoeff M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [det_apply]
  constructor
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, supportCoeff (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(suppCoeffE3 _ _).1]
          exact (supportCoeffBound_5 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(suppCoeffE3 _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp
/-- 选取 r 等，使所列约束同时成立。 -/ private theorem linearIndependentEqSubmod {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hspanA, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hspanA]
/-- 选取 r 等，使所列约束同时成立。 -/ private theorem matrixNeSubmod {K μ ι : Type} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hspanA⟩ := linearIndependentEqSubmod (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, linearIndependentAux_54, hspan'⟩ := linearIndependentEqSubmod (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card linearIndependentAux_54
    rw [hspan', ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := linearIndependentAux_54
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hspanA]
    exact Submodule.subset_span ⟨m, rfl⟩
/-- 证明 r ≤ N.rank。 -/ private theorem rLeRank {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) {r : ℕ}
    (f : Fin r → μ) (e : Fin r → ν) (h : (N.submatrix f e).det ≠ 0) : r ≤ N.rank := by
  classical
  have hli : LinearIndependent K (N.submatrix f e).row :=
    linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have linearIndependentAux_54 : LinearIndependent K (N.row ∘ f) := LinearIndependent.of_comp (LinearMap.funLeft K K e) hli
  rw [rank_eq_finrank_span_row]
  calc r = Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) := by
        rw [finrank_span_eq_card linearIndependentAux_54, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
/-- 选取 r 等，使所列约束同时成立。 -/ private theorem valuationStrictBound_5 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), (N.submatrix f e).det ≠ 0 ∧ N.rank ≤ r := by
  obtain ⟨r, f, e, hdetAux, hspanA⟩ := matrixNeSubmod N
  refine ⟨r, f, e, hdetAux, ?_⟩
  rw [rank_eq_finrank_span_row]
  calc _ ≤ Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hspanA m))
    _ ≤ r := by
      have h := finrank_range_le_card (R := K) (N.row ∘ f)
      rw [Set.finrank] at h
      simpa using h
/-- 选取满足所列约束的 frameA。 -/ private theorem xEqZero_33 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ frameA : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ frameA, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ frameA, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun frameA => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ frameA, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨frameA, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have overAux_24 : P frameA := (Finset.mem_filter.1 hF).2
  refine ⟨frameA, overAux_24, fun x hx h0 => ?_⟩
  by_contra hNeA
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hNeA
  have hIntegrableEq_3 : i ∉ frameA := fun h => hi (h0 i h)
  have hPi : P (insert i frameA) := by
    intro t
    obtain ⟨w, hw, withZeroA⟩ := overAux_24 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [withZeroA f hf, h0 f hf]
  have := hmax (insert i frameA) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem hIntegrableEq_3] at this
  omega
/-- 给出 (∑ a ∈ s, c a • v a) x 的等价表达式。 -/ private theorem sumEq_9 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]
namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)
/-- 证明 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩。 -/ private theorem pointEq {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [PtA.val, h]
/-- 证明 𝒢.z.val 0 = 0。 -/ private theorem valEqZero2 : 𝒢.z.val 0 = 0 := by
  rw [pointEq 𝒢 (zero_mem _)]
  exact map_zero 𝒢.z.φ
/-- 选取 M' 使 M = M'.map (↑)。 -/ private theorem lift {m n : Type} (M : Matrix m n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    ∃ M' : Matrix m n 𝒢.z.A, M = M'.map (↑) ∧ M.map 𝒢.z.val = M'.map 𝒢.z.φ :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl, by ext i j; exact pointEq 𝒢 (h i j)⟩
/-- 证明 M.det ∈ 𝒢.z.A 等条件。 -/ private theorem detEqMatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    M.det ∈ 𝒢.z.A ∧ (M.map 𝒢.z.val).det = 𝒢.z.val M.det := by
  obtain ⟨M', hM, hvAux⟩ := lift 𝒢 M h
  have hdetAux : M.det = (M'.det : 𝒢.K) := by
    rw [hM, show M'.map (↑) = 𝒢.z.A.subtype.mapMatrix M' from rfl, ← RingHom.map_det]
    rfl
  refine ⟨hdetAux ▸ M'.det.2, ?_⟩
  rw [hvAux, pointEq 𝒢 (hdetAux ▸ M'.det.2), show M'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix M' from rfl, ← RingHom.map_det]
  congr 1
  exact Subtype.ext hdetAux.symm
variable {𝒢}
/-- 证明条件 𝒢.MidMask a X L' 0。 -/ private theorem sizeBoundDim {a X L L' : ℕ} (h : 𝒢.MidMask a X L 2) (hL : L ≤ L') (hL' : L' + 1 ≤ L + dimA a 2) :
    𝒢.MidMask a X L' 0 := by
  obtain ⟨hs, hALeL, hX, hH⟩ := h
  have htLeRk := sizeBound_2 (show L' + dimA a 0 ≤ L + dimA a 2 by simpa [dimA] using hL')
  exact ⟨hs, hALeL.trans hL, hX, fun H hH0 hsmImpl =>
    hH H hH0 ⟨hsmImpl.1.trans htLeRk, hsmImpl.2.trans (Nat.pow_le_pow_right (by omega) htLeRk)⟩⟩
variable [CharZero F]
/-- 证明函数属于指定子环且规模受控。 -/ private theorem sizedAux_2 (hR : CharZeroGermCond) {X L L' : ℕ} {f : 𝒢.K} (hX : 2 ≤ X) (h : L ≤ L') (hf : 𝒢.CoeffEvalH X L f) :
    𝒢.CoeffEvalH X L' f :=
  (hR F 𝒢 0 X L).1 X L' f (by omega) le_rfl h hf
/-- 证明函数属于指定子环且规模受控。 -/ private theorem polynomialEqAeval (hR : CharZeroGermCond) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {ι : Type}
    [Fintype ι] (hι : card ι ≤ (a + 2) * (a + 2)) (y : ι → 𝒢.K) (hy : ∀ l, 𝒢.CoeffEvalH X L (y l))
    (P : MvPolynomial ι ℤ) (hdegAux : P.totalDegree ≤ a + 2) (hl1Aux : supportCoeff P ≤ (a + 2) ^ (a + 2)) :
    𝒢.CoeffEvalH X (L + polyE2 a) (aeval y P) := by
  have h2 : a + 2 ≤ 2 ^ (a + 2) := Nat.lt_two_pow_self.le
  have hsq : (a + 2) * (a + 2) ≤ 2 ^ (2 * a + 4) := by
    rw [show 2 * a + 4 = (a + 2) + (a + 2) by ring, pow_add]
    exact Nat.mul_le_mul h2 h2
  have hN : (a + 2) * (a + 2) ≤ size (L + a + 4) := by
    refine hsq.trans ((Nat.pow_le_pow_right two_pos (by omega : 2 * a + 4 ≤ L + a + 4)).trans ?_)
    exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have finsuppSingle_53 : MatDer X (size (L + a + 4)) P := by
    refine ⟨hdegAux.trans ((Nat.le_mul_self _).trans hN), hl1Aux.trans ?_⟩
    calc (a + 2) ^ (a + 2) ≤ (2 ^ (a + 2)) ^ (a + 2) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((a + 2) * (a + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ size (L + a + 4) := Nat.pow_le_pow_right two_pos hN
      _ ≤ X ^ size (L + a + 4) := Nat.pow_le_pow_left hX _
  have h := (hR F 𝒢 (2 * a + 4) X (L + a + 4)).2.2.2.1 ι y P (by omega) (by omega) hX (hι.trans hsq)
    (fun l => sizedAux_2 hR hX (by omega) (hy l)) finsuppSingle_53
  have he : L + polyE2 a = L + a + 4 + dimA (2 * a + 4) 1 := by unfold polyE2; ring
  rwa [he]
/-- 证明函数属于指定子环且规模受控。 -/ private theorem coeffCondEq (hR : CharZeroGermCond) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) :
    𝒢.CoeffEvalH X (L + polyE2 a) 0 := by
  simpa using polynomialEqAeval hR hs hALeL hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 0 (by simp)
    (by simp [supportCoeffEqZero])
/-- 证明函数属于指定子环且规模受控。 -/ private theorem matrixEqOne_12 (hR : CharZeroGermCond) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) :
    𝒢.CoeffEvalH X (L + polyE2 a) 1 := by
  simpa using polynomialEqAeval hR hs hALeL hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 1 (by simp)
    (by rw [supportCoeffEqOne]; exact Nat.one_le_pow _ _ (by omega))
/-- 证明函数属于指定子环且规模受控。 -/ private theorem polynomialEq_5 (hR : CharZeroGermCond) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalH X L f) (hg : 𝒢.CoeffEvalH X L g) : 𝒢.CoeffEvalH X (L + polyE2 a) (f * g) := by
  have h := polynomialEqAeval hR hs hALeL hX (ι := Fin 2) (by simp; nlinarith) ![f, g]
    (fun l => by fin_cases l <;> assumption) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_ ?_
  · simpa using h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    omega
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [supportCoeffEqOne_2, supportCoeffEqOne_2]
    exact Nat.one_le_pow _ _ (by omega)
/-- 证明函数属于指定子环且规模受控。 -/ private theorem isRegularDet_2 (hR : CharZeroGermCond) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ a) (M : Matrix n n 𝒢.K) (hM : ∀ i j, 𝒢.CoeffEvalH X L (M i j)) :
    𝒢.CoeffEvalH X (L + polyE2 a) M.det := by
  let P : Matrix n n (MvPolynomial (n × n) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have hb := supportCoeffLeCard_7 P fun i j => by
    simp only [P, Matrix.of_apply, supportCoeffEqOne_2, totalDegree_X, le_refl, and_self]
  have h := polynomialEqAeval hR hs hALeL hX (ι := n × n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega))
    (fun p => M p.1 p.2) (fun p => hM _ _) P.det (hb.2.trans (by omega)) ?_
  · have he : aeval (fun p : n × n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rwa [he] at h
  · calc supportCoeff P.det ≤ (card n).factorial := hb.1
      _ ≤ card n ^ card n := Nat.factorial_le_pow _
      _ ≤ (a + 2) ^ card n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
/-- 证明关于系数的条件。 -/ private theorem addDistinct (hR : CharZeroGermCond) {a X L L' : ℕ} (h : 𝒢.MidMask a X L 2) (hL : L ≤ L')
    (hL' : L' + 1 ≤ L + dimA a 2) {f : 𝒢.K} (hf : 𝒢.CoeffEvalH X L' f) :
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.CoeffEvalH X (L' + 1) f⁻¹ :=
  (hR F 𝒢 a X L').2.2.2.2.1 f (sizeBoundDim h hL hL') hf
/-- 证明 (M.map 𝒢.z.val).rank = M.rank。 -/ private theorem rankEq_3 (hR : CharZeroGermCond) {a X L : ℕ} (hr : 𝒢.MidMask a X L 2) {μ ν : Type} [Fintype μ] [Fintype ν]
    (M : Matrix μ ν 𝒢.K) (hν : card ν ≤ a) (hM : ∀ i j, 𝒢.CoeffEvalH X L (M i j)) :
    (M.map 𝒢.z.val).rank = M.rank := by
  classical
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  have hkeyAux : ∀ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), r ≤ card ν →
      ((M.map 𝒢.z.val).submatrix f e).det = 𝒢.z.val (M.submatrix f e).det ∧
        ((M.submatrix f e).det ≠ 0 → 𝒢.z.val (M.submatrix f e).det ≠ 0) := by
    intro r f e hZModEq_19
    refine ⟨(detEqMatrix 𝒢 (M.submatrix f e) fun i j => (hM _ _).1).2, ?_⟩
    refine (addDistinct hR hr (Nat.le_add_right L (polyE2 a)) (by omega)
      (isRegularDet_2 hR hs hALeL hX (by simp; omega) _ fun i j => hM _ _)).1
  obtain ⟨r, f, e, h1, h2⟩ := valuationStrictBound_5 M
  obtain ⟨r', f', e', h1Impl, h2'⟩ := valuationStrictBound_5 (M.map 𝒢.z.val)
  have hr1 : r ≤ card ν := (rLeRank M f e h1).trans (rank_le_card_width M)
  have hFinrankEq_2 : r' ≤ card ν := (rLeRank _ f' e' h1Impl).trans (rank_le_card_width _)
  apply le_antisymm
  · refine h2'.trans (rLeRank M f' e' fun h0 => h1Impl ?_)
    rw [(hkeyAux r' f' e' hFinrankEq_2).1, h0, valEqZero2]
  · exact h2.trans (rLeRank _ f e (by rw [(hkeyAux r f e hr1).1]; exact (hkeyAux r f e hr1).2 h1))
/-- 证明 𝒢.CoeffEvalH X (L + dimA a 2) M.det 等条件。 -/ private theorem isPullbackSpec2 (hR : CharZeroGermCond) {a X L : ℕ} (hr : 𝒢.MidMask a X L 2) {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix μ μ 𝒢.K) (hμ : card μ ≤ a) (hM : ∀ i j, 𝒢.CoeffEvalH X L (M i j)) :
    𝒢.CoeffEvalH X (L + dimA a 2) M.det ∧ (∀ i j, 𝒢.CoeffEvalH X (L + dimA a 2) (M⁻¹ i j)) ∧
      M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹ := by
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  have h4 := polynomialEqBound_5 a
  have hdetAux := isRegularDet_2 hR hs hALeL hX hμ M hM
  have hA : ∀ i j, M i j ∈ 𝒢.z.A := fun i j => (hM i j).1
  have hValPoly := (detEqMatrix 𝒢 M hA).2
  have hPolyEqEqBy : ∀ i j, 𝒢.CoeffEvalH X (L + 3 * polyE2 a) (M⁻¹ i j) := by
    intro i j
    by_cases hd : M.det = 0
    · rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero)]
      exact sizedAux_2 hR hX (by omega) (coeffCondEq hR hs hALeL hX)
    · rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      have hi := (addDistinct hR hr (Nat.le_add_right L (polyE2 a)) (by omega) hdetAux).2
      have hadj : 𝒢.CoeffEvalH X (L + polyE2 a + polyE2 a) (M.updateRow j (Pi.single i 1)).det := by
        refine isRegularDet_2 hR hs (by omega) hX hμ _ fun i' j' => ?_
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          exacts [matrixEqOne_12 hR hs hALeL hX, coeffCondEq hR hs hALeL hX]
        · exact sizedAux_2 hR hX (by omega) (hM _ _)
      have := polynomialEq_5 hR hs (by omega) hX (sizedAux_2 hR hX (by omega) hi) hadj
      exact sizedAux_2 hR hX (by omega) this
  refine ⟨sizedAux_2 hR hX (by omega) hdetAux, fun i j => sizedAux_2 hR hX (by omega) (hPolyEqEqBy i j), ?_⟩
  by_cases hd : M.det = 0
  · have hDetEq_17 : (M.map 𝒢.z.val).det = 0 := by rw [hValPoly, hd, valEqZero2]
    rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ (by rw [hDetEq_17]; exact not_isUnit_zero)]
    ext i j
    simp [valEqZero2]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
    obtain ⟨M', hM', hExpEq_5⟩ := lift 𝒢 M hA
    obtain ⟨N', hN', hNMem⟩ := lift 𝒢 M⁻¹ fun i j => (hPolyEqEqBy i j).1
    have hinj : Function.Injective (𝒢.z.A.subtype.mapMatrix : Matrix μ μ 𝒢.z.A →+* Matrix μ μ 𝒢.K) :=
      fun x y h => by ext i j; exact congrFun (congrFun h i) j
    have h1 : M' * N' = 1 := hinj (by
      rw [map_mul, map_one, show 𝒢.z.A.subtype.mapMatrix M' = M from hM'.symm,
        show 𝒢.z.A.subtype.mapMatrix N' = M⁻¹ from hN'.symm]
      exact mul_nonsing_inv M hu)
    symm
    refine inv_eq_right_inv ?_
    rw [hExpEq_5, hNMem, show M'.map 𝒢.z.φ * N'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix (M' * N') by rw [map_mul]; rfl, h1,
      map_one]
/-- 证明 d = 0。 -/ private theorem dEqZero_12 (hR : CharZeroGermCond) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) : d = 0 := by
  rw [(hR F 𝒢 0 2 0).2.2.1 d]
  simp [h]
omit [CharZero F] in
/-- 证明 (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i。 -/ private theorem sumEq_271 (w : Fin 𝒢.s → 𝒢.K) (i : Fin 𝒢.s) : (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i := by
  rw [sumEq_9]
  simp [𝒢.dual]
/-- 证明 c = 0。 -/ private theorem coeffEqZero2 (hR : CharZeroGermCond) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (hvAux : LinearIndependent 𝒢.K v) (c : κ → 𝒢.K) (hc : ∀ i, ∑ b, c b * v b (𝒢.T i) = 0) : c = 0 := by
  have h0 : ∑ b, c b • v b = 0 := dEqZero_12 hR _ fun i => by rw [sumEq_9]; exact hc i
  funext b
  exact Fintype.linearIndependent_iff.1 hvAux c h0 b
/-- 证明 card κ ≤ 𝒢.s。 -/ private theorem rkLeNcard (hR : CharZeroGermCond) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (hvAux : LinearIndependent 𝒢.K v) : card κ ≤ 𝒢.s := by
  let matrixAux_25 : Derivation ℚ 𝒢.K 𝒢.K →ₗ[𝒢.K] (Fin 𝒢.s → 𝒢.K) :=
    { toFun := fun d i => d (𝒢.T i), map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent 𝒢.K (matrixAux_25 ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := coeffEqZero2 hR v hvAux c fun i => by
      have := congrFun hc i
      simpa [matrixAux_25, Finset.sum_apply] using this
    exact fun b => congrFun h b
  simpa using hL.fintype_card_le_finrank
/-- 选取满足所列约束的 c。 -/ private theorem polynomialEqEq_82 (hR : CharZeroGermCond) {a X L L₁ : ℕ} (hr : 𝒢.MidMask a X L 2) (hL : L ≤ L₁)
    (hL₁ : L₁ + 2 * polyE2 a + 1 ≤ L + dimA a 2) {μ ι : Type} [Fintype ι] (hι : card ι ≤ a) (A : μ → ι → 𝒢.K)
    (b : μ → 𝒢.K) (hA : ∀ m j, 𝒢.CoeffEvalH X L₁ (A m j)) (hb : ∀ m, 𝒢.CoeffEvalH X L₁ (b m))
    (aevalElim_16 : ∃ c : ι → 𝒢.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → 𝒢.K, (∀ j, 𝒢.CoeffEvalH X (L₁ + 2 * polyE2 a + 1) (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  have ⟨hs, hALeL, hX, _⟩ := hr
  obtain ⟨c', hc'⟩ := aevalElim_16
  obtain ⟨r, f, e, hdetAux, hspanA⟩ := matrixNeSubmod A
  set M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hkkImpl
    by_contra hNeA
    exact hdetAux (Matrix.det_zero_of_column_eq hNeA fun i => by simp [M, hkkImpl])
  let c0 : Fin r → 𝒢.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → 𝒢.K := Function.extend e c0 0
  have hsum : ∀ w : ι → 𝒢.K, ∑ j, w j * c j = ∑ k, w (e k) * c0 k := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have mulLeAdd : ∀ k, ∑ j, A (f k) j * c j = b (f k) := fun k => by
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hdetAux]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  have hr' : card (Fin r) ≤ a := (Fintype.card_le_of_injective e he).trans hι
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hvalAux : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hvalAux]
      have hd := isRegularDet_2 hR hs (hALeL.trans hL) hX hr' M fun k₁ k₂ => hA _ _
      have hi := (addDistinct hR hr (by omega) (by omega) hd).2
      have hn := isRegularDet_2 hR hs (hALeL.trans hL) hX hr' (M.updateCol k (b ∘ f)) fun k₁ k₂ => by
        rw [Matrix.updateCol_apply]
        split_ifs
        exacts [hb _, hA _ _]
      have := polynomialEq_5 hR hs (by omega) hX hi (sizedAux_2 hR hX (by omega) hn)
      exact sizedAux_2 hR hX (by omega) this
    · rw [show c j = 0 by simp [c, Function.extend_apply' _ _ _ hj]]
      exact sizedAux_2 hR hX (by omega) (coeffCondEq hR hs (hALeL.trans hL) hX)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hspanA m)
    have hlinAux : ∀ w : ι → 𝒢.K, ∑ j, A m j * w j = ∑ k, l k * ∑ j, A (f k) j * w j := fun w => by
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlinAux, ← hc', hlinAux]
    simp only [mulLeAdd, hc']
/-- 选取 n 等，使所列约束同时成立。 -/ private theorem derivationIffSum (hR : CharZeroGermCond) {a X L : ℕ} (hr : 𝒢.MidMask a X L 2) {κ : Type} [Fintype κ]
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (transcendentalAlgebraMap_9 : 𝒢.LeadInlCarrier X L v) (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K)
    (hA : ∀ m i, 𝒢.CoeffEvalH X L (A m i)) (algebraMapAux_153 : ∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X (L + dimA a 2) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔
        ∀ m, ∑ i, A m i * d (𝒢.T i) = 0 := by
  classical
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  obtain ⟨frameA, hsurj, hinj⟩ := xEqZero_33 A
  have hw : ∀ f : frameA, ∃ w : Fin 𝒢.s → 𝒢.K, (∀ j, 𝒢.CoeffEvalH X (L + polyE2 a + 2 * polyE2 a + 1) (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : frameA, w f' = if f' = f then 1 else 0 := by
    intro f
    have h0 : 𝒢.CoeffEvalH X (L + polyE2 a) 0 := coeffCondEq hR hs hALeL hX
    have h1 : 𝒢.CoeffEvalH X (L + polyE2 a) 1 := matrixEqOne_12 hR hs hALeL hX
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin 𝒢.s) then 1 else 0)
    obtain ⟨c, hc, hceq⟩ := polynomialEqEq_82 hR hr (L₁ := L + polyE2 a) (by omega) (by omega) (μ := μ ⊕ frameA)
      (ι := Fin 𝒢.s) (by simpa using hs)
      (Sum.elim A fun f' i => if i = (f' : Fin 𝒢.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by rintro (m | f') j; exacts [sizedAux_2 hR hX (by omega) (hA m j), by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      (by rintro (m | f'); exacts [h0, by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      ⟨x, by rintro (m | f'); exacts [by simpa using hx m, by simp [hxF _ f'.2]]⟩
    exact ⟨c, hc, fun m => by simpa using hceq (.inl m), fun f' => by simpa using hceq (.inr f')⟩
  choose w hAlgOfSizeEqHsize hWBound withZeroA using hw
  let U : frameA → Derivation ℚ 𝒢.K 𝒢.K := fun f => ∑ j, w f j • 𝒢.D j
  have hUT : ∀ f i, U f (𝒢.T i) = w f i := fun f => sumEq_271 (w f)
  let Q : Submodule 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
    { carrier := {d | ∀ m, ∑ i, A m i * d (𝒢.T i) = 0}
    , add_mem' := fun {d e} hd he m => by
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hd m, he m, add_zero]
      zero_mem' := fun m => by simp
      smul_mem' := fun c d hd m => by
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd m, mul_zero] }
  let t₀ : Set (Derivation ℚ 𝒢.K 𝒢.K) := Set.range v ∪ Set.range U
  have hByEq_295 : t₀ ⊆ Q := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩)
    · exact fun m => algebraMapAux_153 m b
    · exact fun m => by simp only [hUT]; exact hWBound f m
  have hDimEqBy_3 : ∀ d ∈ t₀, ∀ i, 𝒢.CoeffEvalH X (L + dimA a 2) (d (𝒢.T i)) := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩) i
    · exact sizedAux_2 hR hX (by omega) (transcendentalAlgebraMap_9.2 b i)
    · rw [hUT]
      exact sizedAux_2 hR hX (by omega) (hAlgOfSizeEqHsize f i)
  have hInjectiveEq_5 : Function.Injective v := transcendentalAlgebraMap_9.1.injective
  obtain ⟨B, hBt, hsB, htBImpl, hB⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff hInjectiveEq_5).2 transcendentalAlgebraMap_9.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (B \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hBt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ 𝒢.K 𝒢.K := fun k => (e k : Derivation ℚ 𝒢.K 𝒢.K)
  have hu : ∀ k, u k ∈ B \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have hInjectiveEq_31 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = B := by
    rw [Set.Sum.elim_range]
    have : Set.range u = B \ Set.range v := by
      ext d
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hu k, fun hd => ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩⟩
    rw [this, Set.union_sdiff_cancel hsB]
  have hinjImpl : Function.Injective (Sum.elim v u) :=
    hInjectiveEq_5.sumElim hInjectiveEq_31 (fun b k h => (hu k).2 ⟨b, h⟩)
  have hli : LinearIndependent 𝒢.K (Sum.elim v u) :=
    (linearIndepOn_id_range_iff hinjImpl).1 (by rw [hrange]; exact hB)
  have hspanA : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = Submodule.span 𝒢.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hBt) (Submodule.span_le.2 htBImpl)
  have hmem : ∀ b, Sum.elim v u b ∈ t₀ := fun b => hBt (hrange.subset (Set.mem_range_self b))
  refine ⟨_, u, ⟨hli, fun b i => hDimEqBy_3 _ (hmem b) i⟩, fun d => ?_⟩
  rw [hspanA]
  refine ⟨fun hd => Submodule.span_le.2 hByEq_295 hd, fun hd => ?_⟩
  · have hexpAux : d = ∑ f : frameA, d (𝒢.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : frameA, d (𝒢.T f) • U f) (𝒢.T i)) (fun m => ?_) (fun f hf => ?_)
      · exact dEqZero_12 hR _ fun i => congrFun hy i
      · simp only [Derivation.sub_apply, sumEq_9, hUT, mul_sub, Finset.sum_sub_distrib, hd m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hWBound _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : frameA => withZeroA f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [hexpAux]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))
end Germ
/-- 证明条件 DualCondCond_7。 -/ theorem expBoundGerm : DualCondCond_7 := by
  intro hR F _ _ 𝒢 a X L hr
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  refine ⟨fun μ ν _ _ M hν hM => Germ.rankEq_3 hR hr M hν hM,
    fun μ _ _ M hμ hM => Germ.isPullbackSpec2 hR hr M hμ hM, fun κ _ v hvAux => ?_⟩
  have hκ := Germ.rkLeNcard hR v hvAux.1
  refine ⟨hκ, fun c hc b => ?_, fun μ A hA algebraMapAux_153 => Germ.derivationIffSum hR hr v hvAux μ A hA algebraMapAux_153⟩
  obtain ⟨c', hc', heq⟩ := Germ.polynomialEqEq_82 hR hr le_rfl (by omega) (μ := Fin 𝒢.s) (ι := κ) (hκ.trans hs)
    (fun i b => v b (𝒢.T i)) (fun i => (∑ b, c b • v b) (𝒢.T i)) (fun i b => hvAux.2 b i) hc
    ⟨c, fun i => by rw [sumEq_9]; simp only [mul_comm]⟩
  have h : c - c' = 0 := Germ.coeffEqZero2 hR v hvAux.1 _ fun i => by
    have h := heq i
    rw [sumEq_9] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm]
  rw [sub_eq_zero.1 h]
  exact Germ.sizedAux_2 hR hX (by omega) (hc' b)
end Arithmetic.V.SharpForm
end
end

/- P.M82294 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Arithmetic.V Arithmetic.V.RationalAbc
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
namespace DualCondLiftCondCond_3
/-- 证明 dimA a k ≤ dimA a k'。 -/ theorem dimBound_8 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimA a k ≤ dimA a k' :=
  Nat.pow_le_pow_right (by positivity) h
/-- 证明 2 * dimA a 2 + 2 * dimA a 1 ≤ dimA a 3。 -/ theorem dimBound_32 (a : ℕ) : 2 * dimA a 2 + 2 * dimA a 1 ≤ dimA a 3 := by
  unfold dimA
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
/-- 证明 2 ≤ size L ∧ L ≤ size L。 -/ theorem szBd3 (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega
/-- 证明 2 * a ≤ 2 ^ a。 -/ theorem mulLePow_11 (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_2 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : MatDer X b P) :
    MatDer X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_16 {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : supportCoeff P ≤ N) : MatDer X (size N) P := by
  obtain ⟨h2, hN⟩ := szBd3 N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _
/-- 证明所列各项总次数条件。 -/ theorem mvPolyLeSupportCoeff_13 {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ supportCoeff (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc supportCoeff (X i * X j : MvPolynomial σ ℤ) ≤ supportCoeff (X i : MvPolynomial σ ℤ) * supportCoeff (X j : MvPolynomial σ ℤ) :=
          Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound_2 _ _
      _ = 1 := by simp [X, Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
section
variable {F : Type} [Field F] (𝒢 : Germ F)
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ theorem sizeDim {a X L k L' k' : ℕ} (h : 𝒢.MidMask a X L k) (ha : a ≤ L') (hL : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H hH0 hS => hH H hH0 (sizeAux_2 (by omega) (sizeBound_2 hL) hS)⟩
end
section
variable {K F : Type} [Field K] [Field F] (z : PtA K F)
/-- 证明 z.val x = z.φ x。 -/ theorem eval13 (x : z.A) : z.val x = z.φ x := by
  simp [PtA.val]
/-- 证明 z.val 0 = 0。 -/ theorem valEqZero2 : z.val 0 = 0 := by
  simpa using eval13 z 0
/-- 证明 z.val 1 = 1。 -/ theorem valEqOne : z.val 1 = 1 := by
  simpa using eval13 z 1
/-- 证明 z.val (x * y) = z.val x * z.val y。 -/ theorem algMap2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := eval13 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [eval13 z ⟨x, hx⟩, eval13 z ⟨y, hy⟩] using this
/-- 证明 z.val x⁻¹ = (z.val x)⁻¹。 -/ theorem eqOrNeInvZeroEq {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := algMap2 z hx hx'
  rw [mul_inv_cancel₀ h0, valEqOne] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)
/-- 给出 (M * N).map z.val 的等价表达式。 -/ theorem mulEq_399 {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have hvAux : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact eval13 z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, hvAux, hvAux, hvAux, Matrix.map_mul]
end
/-- 证明 (∑ b, c b • v b) x = ∑ b, c b * v b x。 -/ theorem sumEq_9 {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp
end DualCondLiftCondCond_3
open DualCondLiftCondCond_3 in
/-- 证明条件 DualCondLiftCondCond_3。 -/ theorem hcardDimBound : DualCondLiftCondCond_3 := by
  intro hR hgateAux F _ _ 𝒢 a X L κ _ _ t v hEvalGt hU htargetAux_2 hJA
  obtain ⟨hs, hALeL, hX, -⟩ := id hEvalGt
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := dimBound_32 a
  have hPowEqPowLePowRight_16 := dimBound_8 a (show 2 ≤ 3 by omega)
  have hDimBoundEq_3 := dimBound_8 a (show 0 ≤ 3 by omega)
  have hMaxEqLeMaxRight_4 : 1 ≤ dimA a 2 := Nat.one_le_pow _ _ (by positivity)
  have hSizeDimEq_3 : 𝒢.MidMask a X L 2 := sizeDim 𝒢 hEvalGt hALeL (by omega)
  have hIdealMembershipEqRpowNonneg : 𝒢.MidMask a X L 0 := sizeDim 𝒢 hEvalGt hALeL (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.CoeffEvalH X L₀ f → 𝒢.CoeffEvalH X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have ht0Aux : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, valEqZero2])
  have hAlgOfSizeEq : ∀ k, 𝒢.CoeffEvalH X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) hIdealMembershipEqRpowNonneg (ht k).1).2
  have hvt : ∀ b k, 𝒢.CoeffEvalH X (L + dimA a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) hSizeDimEq_3 (ht k).1 (fun i => htargetAux_2.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with hMdefA
  have hDimEq_2 : ∀ b k, 𝒢.CoeffEvalH X (L + dimA a 2 + dimA a 1) (M b k) := by
    intro b k
    have ha1Aux : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + dimA a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos ha1Aux : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (hAlgOfSizeEq k)])
      (sizeAux_16 hX (mvPolyLeSupportCoeff_13 0 1).1 ((mvPolyLeSupportCoeff_13 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have hDimEqSizeDim_2 : 𝒢.MidMask a X (L + dimA a 2 + dimA a 1) 2 := sizeDim 𝒢 hEvalGt (by omega) (by omega)
  obtain ⟨-, hHcomm_5, hPinfEqMax⟩ := (hgateAux F 𝒢 a X _ hDimEqSizeDim_2).2.1 κ M hcard hDimEq_2
  have hIsUnitEqIsUnitIffNeZero : IsUnit M.det := isUnit_iff_ne_zero.mpr hJA
  have hDetEq_12 : M.map 𝒢.z.val = matrixAux_80 (𝒢.z.val ∘ t) (𝒢.mvPIffEval v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, matrixAux_80, Germ.mvPIffEval, Function.comp, id, div_eq_mul_inv]
    rw [algMap2 _ (hvt b k).1 (hAlgOfSizeEq k).1, eqOrNeInvZeroEq _ (ht k).1.1 (hAlgOfSizeEq k).1 (ht0Aux k)]
  have honeA : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← mulEq_399 _ _ _ (fun i j => (hDimEq_2 i j).1) (fun i j => (hHcomm_5 i j).1), Matrix.mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero]
    exact Matrix.map_one _ (valEqZero2 _) (valEqOne _)
  have hDetDistinct_3 : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det honeA
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have hSpanGtWithLp : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have hExpEq_5 : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (ht0Aux k)]
    rw [hv', sumEq_9]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [hExpEq_5 b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hIsUnitEqIsUnitIffNeZero, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (hHcomm_5 i b), by rw [hPinfEqMax, hDetEq_12], by rwa [← hDetEq_12], ⟨?_, fun i j => ?_⟩,
    hSpanGtWithLp, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [sumEq_9, hSpanGtWithLp, Derivation.zero_apply] at h
    simpa [ht0Aux k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : MatDer X (size (L + dimA a 2 + dimA a 1 + dimA a 2)) Q := by
      refine sizeAux_16 hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (mvPolyLeSupportCoeff_13 _ _).1))
        ((Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound _ _).trans
          ((Finset.sum_le_sum fun b _ => (mvPolyLeSupportCoeff_13 _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + dimA a 2 + dimA a 1 + dimA a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := mulLePow_11 a; omega)
      (by rintro (b | b); exacts [hHcomm_5 i b, mono (by omega) (htargetAux_2.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have hkill : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, hSpanGtWithLp k j, hSpanGtWithLp i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, hSpanGtWithLp]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := hkill j
      rw [← hc, sumEq_9] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp
end Arithmetic.V.SharpForm
end
end

end
