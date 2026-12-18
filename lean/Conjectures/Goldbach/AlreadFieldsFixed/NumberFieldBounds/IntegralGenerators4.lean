import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.MinkowskiBounds

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 用迹、整方程和共轭绝对值估计整环生成元及其表示中的系数。 -/

/- P.M64582 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLogTheory
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

/-- 用和定义 idealAux_23。 -/
def idealAux_23 (x : F) : Ideal (𝓞 F) :=
  { carrier := {s | TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * x)}
  , add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      intro i
      obtain ⟨m, hm⟩ := ha i
      obtain ⟨n, hn⟩ := hb i
      refine ⟨m + n, ?_⟩
      simp only [id] at hm hn ⊢
      push_cast
      rw [add_mul, add_mul, map_add, hm, hn]
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      intro i
      exact ⟨0, by simp⟩
    smul_mem' := by
      intro c s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      intro i
      obtain ⟨m, hm⟩ := hs (c * i)
      refine ⟨m, ?_⟩
      simp only [id, smul_eq_mul] at hm ⊢
      push_cast at hm ⊢
      rw [← hm]
      congr 1
      ring }

lemma iffIdeal {x : F} {s : 𝓞 F} :
    s ∈ idealAux_23 x ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * x) := Iff.rfl

lemma subMulMapSubMap {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

lemma idealBound_20 (x y : F) : idealAux_23 x * idealAux_23 (x + y) ≤ idealAux_23 y := by
  rw [Ideal.mul_le]
  intro r hr s hs
  have h1 : r * s ∈ idealAux_23 x := Ideal.mul_mem_right s _ hr
  have h2 : r * s ∈ idealAux_23 (x + y) := Ideal.mul_mem_left _ r hs
  rw [iffIdeal] at h1 h2 ⊢
  have h3 := subMulMapSubMap h2 h1
  rwa [show ((r * s : 𝓞 F) : F) * (x + y) - ((r * s : 𝓞 F) : F) * x =
    ((r * s : 𝓞 F) : F) * y by ring] at h3

/-- 利用单调性证明绝对范数的比较关系。 -/
lemma oneLeNorm_5 {z : F} (hz : z ≠ 0) {J : Ideal (𝓞 F)} (hJA : J ≠ ⊥)
    (hle : J ≤ idealAux_23 z) :
    1 ≤ |(Algebra.norm ℚ z : ℝ)| * (Ideal.absNorm J : ℝ) * |(discr F : ℝ)| := by
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact hJA
  have ht : ∀ a ∈ I, Algebra.trace ℚ F (z * a) ∈ (algebraMap ℤ ℚ).range := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
    obtain ⟨m, hm⟩ := (hle hs) 1
    refine ⟨m, ?_⟩
    rw [eq_intCast, ← hm]
    change Algebra.trace ℚ F ((s : F) * z * ((1 : 𝓞 F) : F)) = Algebra.trace ℚ F (z * (s : F))
    congr 1
    rw [show ((1 : 𝓞 F) : F) = 1 from rfl, mul_one, mul_comm]
  have hmem : z ∈ FractionalIdeal.dual ℤ ℚ I :=
    (FractionalIdeal.mem_dual hI).2 (by simpa [Algebra.traceForm_apply] using ht)
  have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I ≤
      FractionalIdeal.dual ℤ ℚ 1 :=
    (FractionalIdeal.le_dual_iff ℤ ℚ hI).1 (FractionalIdeal.spanSingleton_le_iff_mem.2 hmem)
  have hd := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hNeA : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hX : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≤ 1 := by
    calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * ↑(differentIdeal ℤ (𝓞 F)) := by gcongr
      _ = 1 := by rw [hd, mul_inv_cancel₀ hNeA]
  obtain ⟨P, hP⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hX
  have hClBallMem : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hI) ?_
    · rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    · rw [hd]
      exact inv_ne_zero hNeA
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    exact hClBallMem (by rw [← hP]; simp)
  have h4 : (1 : ℚ) ≤ Ideal.absNorm P :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hP0)
  rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hP, map_mul, map_mul,
    FractionalIdeal.absNorm_span_singleton, hIdef, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F)] at h4
  have h5 : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ z| * (Ideal.absNorm J : ℚ) *
      ((discr F).natAbs : ℚ) : ℚ) : ℝ) := by exact_mod_cast h4
  simpa [Nat.cast_natAbs] using h5

def FlatH (R ε D : ℝ) (g y : F) : Prop := idealAux_23 y ≠ ⊥ ∧
  Real.log (Ideal.absNorm (idealAux_23 y)) +
    ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D

lemma existsIdealIdeal {g : F} {R ε D : ℝ} (h : IdealLogCond g R ε D) :
    ∃ y, FlatH R ε D g y := by
  obtain ⟨y, I, hI, hmem, hle⟩ := h
  have toExtAux_21 : I = idealAux_23 y := Ideal.ext fun s => (hmem s).trans iffIdeal.symm
  subst toExtAux_21
  exact ⟨y, hI, hle⟩

lemma xLeExp_8 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := by
        rw [Real.exp_le_exp, Real.posLog_def]
        exact le_max_right _ _

lemma tLeExp {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    t ≤ ε / R * Real.exp (Real.posLog (R * t / ε)) := by
  have h := xLeExp_8 (R * t / ε)
  calc t = ε / R * (R * t / ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma subMulMapSubMap_2 {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

lemma finrankBound_10 {D : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) :
    0 ≤ logRootDiscr F ∧ 0 ≤ Real.log (3 * finrankExp F) ∧ 2 * logRootDiscr F + 5 ≤ D ∧
      2 * Real.log (3 * finrankExp F) + 5 ≤ D := by
  have h1 : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  have h2 : 0 ≤ Real.log (3 * finrankExp F) := by
    apply Real.log_nonneg
    unfold finrankExp
    have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
    have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp h1
    have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith [mul_le_mul hd2Impl he zero_le_one (by positivity)]
  have hds : logAux_4 F = Real.log (3 * finrankExp F) + logRootDiscr F := rfl
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- 用反证法证明 y₃ = y₁ + y₂。 -/
lemma addEq_197 {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    {g₁ g₂ y₁ y₂ y₃ : F} (h₁ : FlatH (Real.exp (7 * D)) ε D g₁ y₁)
    (h₂ : FlatH (Real.exp (7 * D)) ε D g₂ y₂) (h₃ : FlatH (Real.exp (7 * D)) ε D (g₁ + g₂) y₃) :
    y₃ = y₁ + y₂ := by
  obtain ⟨hf₁, hf₂, hPowBd73, hPowBd75⟩ := finrankBound_10 hD
  obtain ⟨hI₁, hb₁⟩ := h₁
  obtain ⟨hI₂, hb₂⟩ := h₂
  obtain ⟨hI₃, hMul15⟩ := h₃
  set R := Real.exp (7 * D) with hSmEqMaxSm
  have hR : 0 < R := Real.exp_pos _
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  set z := y₃ - y₁ - y₂ with hz
  have hz0Aux : z ≠ 0 := fun h => hNeA (by rw [hz] at h; linear_combination h)
  have hJ0Aux : idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃ ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, Ideal.mul_eq_bot]
    tauto
  have hle : idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃ ≤ idealAux_23 z := by
    intro s hs
    have hUnionEq : s ∈ idealAux_23 y₁ * idealAux_23 y₂ :=
      Ideal.mul_le_left (I := idealAux_23 y₁ * idealAux_23 y₂) (J := idealAux_23 y₃) hs
    have e1 : s ∈ idealAux_23 y₁ := Ideal.mul_le_left (I := idealAux_23 y₁) (J := idealAux_23 y₂) hUnionEq
    have e2 : s ∈ idealAux_23 y₂ := Ideal.mul_le_right (I := idealAux_23 y₁) (J := idealAux_23 y₂) hUnionEq
    have e3A : s ∈ idealAux_23 y₃ :=
      Ideal.mul_le_right (I := idealAux_23 y₁ * idealAux_23 y₂) (J := idealAux_23 y₃) hs
    rw [iffIdeal] at e1 e2 e3A ⊢
    rw [hz, mul_sub, mul_sub]
    exact subMulMapSubMap_2 (subMulMapSubMap_2 e3A e1) e2
  have hlowAux := oneLeNorm_5 hz0Aux hJ0Aux hle
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hw : ∀ w : InfinitePlace F, Real.log (w z) ≤ Real.log 3 + Real.log ε - 7 * D +
      (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
        Real.posLog (R * w (g₁ + g₂ - y₃) / ε)) := by
    intro w
    have hwz : 0 < w z := InfinitePlace.pos_iff.mpr hz0Aux
    have e : z = (g₁ - y₁) + (g₂ - y₂) - (g₁ + g₂ - y₃) := by rw [hz]; ring
    have htriAux : w z ≤ w (g₁ - y₁) + w (g₂ - y₂) + w (g₁ + g₂ - y₃) := by
      rw [← InfinitePlace.norm_embedding_eq w z, ← InfinitePlace.norm_embedding_eq w (g₁ - y₁),
        ← InfinitePlace.norm_embedding_eq w (g₂ - y₂),
        ← InfinitePlace.norm_embedding_eq w (g₁ + g₂ - y₃), e,
        map_sub w.embedding ((g₁ - y₁) + (g₂ - y₂)), map_add]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    set p₁ := Real.posLog (R * w (g₁ - y₁) / ε)
    set p₂ := Real.posLog (R * w (g₂ - y₂) / ε)
    set p₃ := Real.posLog (R * w (g₁ + g₂ - y₃) / ε)
    have q₁ : 0 ≤ p₁ := Real.posLog_nonneg
    have q₂ : 0 ≤ p₂ := Real.posLog_nonneg
    have q₃ : 0 ≤ p₃ := Real.posLog_nonneg
    have k₁ : Real.exp p₁ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₂ : Real.exp p₂ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₃ : Real.exp p₃ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have hNNRealEq_7 : 0 ≤ ε / R := by positivity
    have hupAux : w z ≤ 3 * (ε / R) * Real.exp (p₁ + p₂ + p₃) := by
      have a₁ := tLeExp (t := w (g₁ - y₁)) hR hε
      have a₂ := tLeExp (t := w (g₂ - y₂)) hR hε
      have a₃ := tLeExp (t := w (g₁ + g₂ - y₃)) hR hε
      have b₁ := mul_le_mul_of_nonneg_left k₁ hNNRealEq_7
      have b₂ := mul_le_mul_of_nonneg_left k₂ hNNRealEq_7
      have b₃ := mul_le_mul_of_nonneg_left k₃ hNNRealEq_7
      linarith
    calc Real.log (w z) ≤ Real.log (3 * (ε / R) * Real.exp (p₁ + p₂ + p₃)) :=
          Real.log_le_log hwz hupAux
      _ = Real.log 3 + Real.log ε - 7 * D + (p₁ + p₂ + p₃) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
            Real.log_mul (by norm_num) (by positivity), Real.log_div hε.ne' hR.ne', hSmEqMaxSm,
            Real.log_exp]
          ring
  have hnorm : Real.log |(Algebra.norm ℚ z : ℝ)| =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) := by
    have hp : ∏ w : InfinitePlace F, w z ^ w.mult = |(Algebra.norm ℚ z : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm]
      push_cast
      rfl
    rw [← hp, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hz0Aux).ne')]
    simp only [Real.log_pow]
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) +
        ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ - y₁) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₂ - y₂) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log 3 + Real.log ε - 7 * D +
          (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
            Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmult]
  have inlInr : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (0 : ℝ) < Ideal.absNorm I := fun I hI =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
  have hLog9 : Real.log (Ideal.absNorm (idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃)) =
      Real.log (Ideal.absNorm (idealAux_23 y₁)) +
      Real.log (Ideal.absNorm (idealAux_23 y₂)) + Real.log (Ideal.absNorm (idealAux_23 y₃)) := by
    rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_pos (inlInr _ hI₁) (inlInr _ hI₂)).ne' (inlInr _ hI₃).ne',
      Real.log_mul (inlInr _ hI₁).ne' (inlInr _ hI₂).ne']
  have hDiscrDistinct : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hLogEqLogNonneg_3 : Real.log |(discr F : ℝ)| = (finrank ℚ F : ℝ) * logRootDiscr F := by
    unfold logRootDiscr
    field_simp
  have hz' : (0 : ℝ) < |(Algebra.norm ℚ z : ℝ)| := by
    apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hz0Aux)
  have hLogNonneg : 0 ≤ Real.log |(Algebra.norm ℚ z : ℝ)| +
      Real.log (Ideal.absNorm (idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃)) +
      Real.log |(discr F : ℝ)| := by
    rw [← Real.log_mul hz'.ne' (inlInr _ hJ0Aux).ne',
      ← Real.log_mul (mul_pos hz' (inlInr _ hJ0Aux)).ne' hDiscrDistinct.ne']
    exact Real.log_nonneg hlowAux
  have realAux_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hLogBound_69 : Real.log ε ≤ 0 := Real.log_nonpos hε.le hSubMemPow
  have hK : Real.log 3 + Real.log ε - 7 * D + 3 * D + logRootDiscr F < 0 := by linarith
  have hFinrankLeFactorial := mul_neg_of_pos_of_neg hd hK
  have hexpAux : (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D + 3 * D + logRootDiscr F) =
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) + 3 * ((finrank ℚ F : ℝ) * D) +
        (finrank ℚ F : ℝ) * logRootDiscr F := by ring
  linarith

/-- 分情况证明 P ^ n ⊓ Q ^ n ≤ (P ⊓ Q) ^ n。 -/
lemma powBoundAux_514 (P Q : Ideal (𝓞 F)) (n : ℕ) : P ^ n ⊓ Q ^ n ≤ (P ⊓ Q) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  -- 按条件 hG 是否成立分支。
  by_cases hG : P ⊔ Q = ⊥
  · have hP : P = ⊥ := le_bot_iff.mp (hG ▸ le_sup_left)
    exact (inf_le_left.trans ((Ideal.pow_le_self hn.ne').trans (le_of_eq hP))).trans bot_le
  have hG0Aux : P ⊔ Q ≠ 0 := by rwa [Ideal.zero_eq_bot]
  obtain ⟨P', hP'⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : P ≤ P ⊔ Q)
  obtain ⟨Q', hQ'⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : Q ≤ P ⊔ Q)
  have hcop : P' ⊔ Q' = ⊤ := by
    have h1 : (P ⊔ Q) * (P' ⊔ Q') = (P ⊔ Q) * ⊤ := by
      rw [Ideal.mul_sup, ← hP', ← hQ', Ideal.mul_top]
    exact mul_left_cancel₀ hG0Aux h1
  have hX : P ^ n ⊓ Q ^ n ≤ (P ⊔ Q) ^ n := inf_le_left.trans (Ideal.pow_right_mono le_sup_left n)
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hX
  have hPolyDvdG : (P ⊔ Q) ^ n ≠ 0 := pow_ne_zero _ hG0Aux
  have scaleAux_5 : C ≤ P' ^ n := by
    have h2 : (P ⊔ Q) ^ n * P' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hP']
      exact Ideal.dvd_iff_le.mpr inf_le_left
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolyDvdG).mp h2)
  have placeAux_29 : C ≤ Q' ^ n := by
    have h2 : (P ⊔ Q) ^ n * Q' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hQ']
      exact Ideal.dvd_iff_le.mpr inf_le_right
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolyDvdG).mp h2)
  have hPowEqBy_201 : C ≤ P' ^ n * Q' ^ n := by
    rw [Ideal.mul_eq_inf_of_isCoprime
      (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hcop))]
    exact le_inf scaleAux_5 placeAux_29
  have hle : (P ⊔ Q) * P' * Q' ≤ P ⊓ Q := by
    refine le_inf ?_ ?_
    · rw [← hP']
      exact Ideal.mul_le_left
    · rw [mul_right_comm, ← hQ']
      exact Ideal.mul_le_left
  calc P ^ n ⊓ Q ^ n = (P ⊔ Q) ^ n * C := hC
    _ ≤ (P ⊔ Q) ^ n * (P' ^ n * Q' ^ n) := Ideal.mul_mono_right hPowEqBy_201
    _ = ((P ⊔ Q) * P' * Q') ^ n := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (P ⊓ Q) ^ n := Ideal.pow_right_mono hle n

lemma prodBound_15 {R ι : Type} [CommSemiring R] (s : Finset ι) (f g : ι → Ideal R)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- 用归纳法证明基数的比较关系。 -/
lemma powersetLeInf (s : Finset F) (y : F → F) (b : F) :
    ∏ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ t, y g) ^ 2 ≤
      (s.inf fun g => idealAux_23 (y g)) ^ (2 ^ s.card) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_powerset_insert ha, Finset.inf_insert, Finset.card_insert_of_notMem ha]
    have hinsImpl : ∀ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ insert a t, y g) ^ 2 =
        idealAux_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.sum_insert hat, add_assoc]
    rw [Finset.prod_congr rfl hinsImpl]
    refine le_trans (le_inf ?_ ?_) (powBoundAux_514 _ _ _)
    · rw [← Finset.prod_mul_distrib]
      have pair27 : ∀ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ t, y g) ^ 2 *
          idealAux_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 ≤ idealAux_23 (y a) ^ 2 := by
        intro t _
        rw [← mul_pow]
        refine Ideal.pow_right_mono ?_ 2
        have h3 : (b + y a) + ∑ g ∈ t, y g = (b + ∑ g ∈ t, y g) + y a := by ring
        rw [h3]
        exact idealBound_20 _ _
      refine (prodBound_15 _ _ _ pair27).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_powerset, ← pow_mul, pow_succ']
    · rw [pow_succ, mul_two, pow_add]
      exact Ideal.mul_mono (ih b) (ih (b + y a))

omit [NumberField F] in
/-- 给出 2 ^ s.card * Real.posLog (c * w (ζ g) / 2) 的上界。 -/
lemma cardLePowerset (s : Finset F) (ζ : F → F) (b : F) (w : InfinitePlace F)
    {c : ℝ} (hc : 0 ≤ c) {g : F} (hg : g ∈ s) :
    2 ^ s.card * Real.posLog (c * w (ζ g) / 2) ≤
      2 * ∑ t ∈ s.powerset, Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) := by
  classical
  have hg0 : g ∉ s.erase g := Finset.notMem_erase g s
  have hs : s = insert g (s.erase g) := (Finset.insert_erase hg).symm
  rw [hs, Finset.sum_powerset_insert hg0, Finset.card_insert_of_notMem hg0,
    ← Finset.sum_add_distrib]
  have key : ∀ t ∈ (s.erase g).powerset, Real.posLog (c * w (ζ g) / 2) ≤
      Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) +
        Real.posLog (c * w (b + ∑ h ∈ insert g t, ζ h)) := by
    intro t ht
    have hgt : g ∉ t := fun h => hg0 (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hgt]
    set x := b + ∑ h ∈ t, ζ h with hx
    set x' := b + (ζ g + ∑ h ∈ t, ζ h) with hx'
    have heq : ζ g = x' + -x := by rw [hx, hx']; ring
    have htriAux : w (ζ g) ≤ w x' + w x := by
      have h1 := w.1.add_le x' (-x)
      rw [AbsoluteValue.map_neg] at h1
      rw [heq]
      exact h1
    have hw0 : 0 ≤ w (ζ g) := by positivity
    have hl : -1 ≤ c * w (ζ g) / 2 := by
      have : 0 ≤ c * w (ζ g) / 2 := by positivity
      linarith
    have hp0 := Real.posLog_nonneg (x := c * w x)
    have hConstantCoeffEqZero_3 := Real.posLog_nonneg (x := c * w x')
    rcases le_total (w (ζ g) / 2) (w x) with h | h
    · have : c * w (ζ g) / 2 ≤ c * w x := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
    · have h2 : w (ζ g) / 2 ≤ w x' := by linarith
      have : c * w (ζ g) / 2 ≤ c * w x' := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  rw [pow_succ]
  nlinarith [Real.posLog_nonneg (x := c * w (ζ g) / 2)]

omit [NumberField F] in
lemma infNeBot (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (t : Finset F) :
    t.inf I ≠ ⊥ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert g t _ ih =>
    rw [Finset.inf_insert]
    intro h
    have hle : I g * t.inf I ≤ I g ⊓ t.inf I := Ideal.mul_le_inf
    rw [h, le_bot_iff, Ideal.mul_eq_bot] at hle
    rcases hle with h' | h'
    · exact hI g h'
    · exact ih h'

lemma idealBound_22 {A B : Ideal (𝓞 F)} (hB : B ≠ ⊥) (hle : B ≤ A) (hNeA : B ≠ A) :
    2 * Ideal.absNorm A ≤ Ideal.absNorm B := by
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have hCtop : C ≠ ⊤ := by
    rintro rfl
    exact hNeA (by rw [hC, Ideal.mul_top])
  have hC0Aux : C ≠ ⊥ := by
    rintro rfl
    exact hB (by rw [hC, Ideal.mul_bot])
  have h1 : Ideal.absNorm C ≠ 1 := fun h => hCtop (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm C ≠ 0 := fun h => hC0Aux (Ideal.absNorm_eq_zero_iff.1 h)
  have h2 : 2 ≤ Ideal.absNorm C := by omega
  rw [hC, map_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

/-- 选取 t 使 (t : Set F) ⊆ S。 -/
lemma cardLeInf (S : Set F) (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (B : ℝ)
    (k : ℕ) (hk : B < 2 ^ k)
    (hbound : ∀ t : Finset F, (t : Set F) ⊆ S → t.card ≤ k → (Ideal.absNorm (t.inf I) : ℝ) ≤ B) :
    ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ k ∧ ∀ g ∈ S, t.inf I ≤ I g := by
  classical
  have step : ∀ j ≤ k, ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ j ∧
      (2 ^ j ≤ Ideal.absNorm (t.inf I) ∨ ∀ g ∈ S, t.inf I ≤ I g) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, by simp, by simp, Or.inl (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, htS, htc, ht⟩ := ih (by omega)
      by_cases hallAux : ∀ g ∈ S, t.inf I ≤ I g
      · exact ⟨t, htS, by omega, Or.inr hallAux⟩
      rcases ht with ht | ht
      · simp only [not_forall, exists_prop] at hallAux
        obtain ⟨g, hgSImpl, hg⟩ := hallAux
        refine ⟨insert g t, ?_, ?_, Or.inl ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset hgSImpl htS
        · exact (Finset.card_insert_le g t).trans (by omega)
        · rw [Finset.inf_insert]
          have hB : I g ⊓ t.inf I ≠ ⊥ := by
            have := infNeBot I hI (insert g t)
            rwa [Finset.inf_insert] at this
          have hNeA : I g ⊓ t.inf I ≠ t.inf I := by
            intro h
            exact hg (h ▸ inf_le_left)
          have := idealBound_22 hB inf_le_right hNeA
          rw [pow_succ]
          omega
      · exact absurd ht hallAux
  obtain ⟨t, htS, htc, ht⟩ := step k le_rfl
  refine ⟨t, htS, htc, ?_⟩
  rcases ht with ht | ht
  · have h1 := hbound t htS htc
    have h2 : ((2 : ℕ) ^ k : ℝ) ≤ (Ideal.absNorm (t.inf I) : ℝ) := by exact_mod_cast ht
    push_cast at h2
    linarith
  · exact ht

end Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLogTheory
end
end

/- P.M49718 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module LeDualIffMonotoneOnPosLogTheory

section Lemmas
variable {F : Type} [Field F] [NumberField F]

private lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := by
    have h0 := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at h0
    exact (norm_nonneg _).trans h0
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ψ => ?_
  rw [canonicalEmbedding.apply_at]
  have h1 := h (InfinitePlace.mk ψ)
  rwa [InfinitePlace.apply] at h1

private lemma xLeExp_4 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.mpr (le_max_right _ _)

/-- 选取 a 使 a ≠ 0。 -/
private lemma aNeInfinitePlace_2 {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε)
    (J : Ideal (𝓞 F)) (hJA : J ≠ ⊥) (Z : InfinitePlace F → ℝ) (hZImpl : ∀ w, 0 ≤ Z w)
    (hsum : Real.log (Ideal.absNorm J) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) ≤
        2 * finrank ℚ F * D) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D) ∧ w (a : F) * Z w ≤ ε := by
  obtain ⟨-, hLogEq_5, -, frameAux_9⟩ := finrankBound_10 hD
  have hμ : 0 < finrankExp F := by
    unfold finrankExp
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  obtain ⟨p, hp⟩ : ∃ p : InfinitePlace F → ℝ,
      p = fun w => Real.posLog (Real.exp (4 * D) * Z w / ε) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : InfinitePlace F → ℝ,
      N = fun w => Real.exp (4 * D - p w - Real.log (3 * finrankExp F)) := ⟨_, rfl⟩
  have hNpos : ∀ w, 0 < N w := fun w => by rw [hN]; exact Real.exp_pos _
  have hPowEqExp : ∀ w, 3 * finrankExp F * N w = Real.exp (4 * D - p w) := by
    intro w
    rw [hN]
    dsimp only
    rw [Real.exp_sub (4 * D - p w), Real.exp_log (by positivity)]
    field_simp
  have hp0 : ∀ w, 0 ≤ p w := fun w => by rw [hp]; exact Real.posLog_nonneg
  have hJ0Aux : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using hJA
  have hInfinitePlaceEqFinrank_3 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have frameAux_25 : 5 ≤ D := by linarith
  have h4 : 4 * Real.exp (4 * D) ≤ Real.exp (7 * D) := by
    have he : Real.exp (7 * D) = Real.exp (3 * D) * Real.exp (4 * D) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp (3 * D) := by
      have := Real.add_one_le_exp (3 * D); linarith
    rw [he]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hAevalEqPow : ∀ w, p w ≤ Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) := by
    intro w
    rw [hp]
    have hPointEq := hZImpl w
    apply Real.posLog_le_posLog
    · have : 0 ≤ Real.exp (4 * D) * Z w / ε := by positivity
      linarith
    · rw [div_le_div_iff₀ hε (by positivity)]
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hPointEq hε.le)
      nlinarith
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    have hNLeJ : (0 : ℝ) < Ideal.absNorm J := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hJA)
    have hprodA : ∏ w, N w ^ w.mult = Real.exp (∑ w : InfinitePlace F,
        (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExp F))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hN]
      dsimp only
      rw [← Real.exp_nat_mul]
    rw [hprodA]
    push_cast
    have hexpAux : ∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExp F)) =
        finrank ℚ F * (4 * D - Real.log (3 * finrankExp F)) - ∑ w : InfinitePlace F,
          (w.mult : ℝ) * p w := by
      rw [← hInfinitePlaceEqFinrank_3, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * p w ≤ ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hAevalEqPow w) (Nat.cast_nonneg _)
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have hkeyAux : 0 ≤ (finrank ℚ F : ℝ) * (2 * D - Real.log (3 * finrankExp F)) :=
      mul_nonneg hd0Aux (by linarith)
    calc (Ideal.absNorm J : ℝ) = Real.exp (Real.log (Ideal.absNorm J)) := (Real.exp_log hNLeJ).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [hexpAux]; nlinarith)
  obtain ⟨u, hu, hbal_2⟩ :=
    hnormValuePos F (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) N hJ0Aux hNpos hnorm
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D - p w) := fun w => by
    rw [← hPowEqExp]; exact (hbal_2 w).2
  refine ⟨a, ha, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro h0
    have finsuppStrictBd : InfinitePlace F := Classical.arbitrary _
    have h1 := (hbal_2 finsuppStrictBd).1
    rw [h0] at h1
    simp only [map_zero] at h1
    have := mul_pos hμ (hNpos finsuppStrictBd)
    linarith
  · exact (hwa w).trans (Real.exp_le_exp.mpr (by linarith [hp0 w]))
  · have hx' : p w = Real.posLog (Real.exp (4 * D) * Z w / ε) := by rw [hp]
    have h1 : w (a : F) * Z w ≤ Real.exp (4 * D - p w) * Z w :=
      mul_le_mul_of_nonneg_right (hwa w) (hZImpl w)
    have h2 : Real.exp (4 * D - p w) * Z w =
        (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have h3 : (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) ≤
        Real.exp (p w) * ε * Real.exp (- p w) := by
      rw [hx']
      gcongr
      exact xLeExp_4 _
    have h5 : Real.exp (p w) * ε * Real.exp (- p w) = ε := by
      rw [mul_comm (Real.exp (p w)), mul_assoc, ← Real.exp_add]; simp
    linarith

private lemma topEq_58 : idealAux_23 (0 : F) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [iffIdeal]
  intro i
  exact ⟨0, by simp⟩

/-- 给出 w (g - y) 的上界。 -/
private lemma subLeExp_4 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) {g y : F}
    (h : FlatH R ε D g y) (w : InfinitePlace F) :
    w (g - y) ≤ ε / R * Real.exp (finrank ℚ F * D) := by
  obtain ⟨-, hb⟩ := h
  have hN : 0 ≤ Real.log (Ideal.absNorm (idealAux_23 y)) := Real.log_natCast_nonneg _
  have htermA : (w.mult : ℝ) * Real.posLog (R * w (g - y) / ε) ≤
      ∑ v : InfinitePlace F, v.mult * Real.posLog (R * v (g - y) / ε) :=
    Finset.single_le_sum
      (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.posLog (R * v (g - y) / ε))
      (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w)
  have hplAux : Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
    have h1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h0 := Real.posLog_nonneg (x := R * w (g - y) / ε)
    nlinarith
  have hx0 : 0 ≤ w (g - y) := apply_nonneg w _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hq : 0 < R * w (g - y) / ε := by positivity
    have diffExp : Real.log (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
      rw [Real.posLog_apply] at hplAux
      exact le_trans (le_max_right _ _) hplAux
    have hexpAux : R * w (g - y) / ε ≤ Real.exp (finrank ℚ F * D) := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 diffExp
    rw [div_le_iff₀ hε] at hexpAux
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith

/-- 以 2 * finrank ℚ F * D 为上界。 -/
private lemma logLeFinrank_8 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : Finset F) (y : F → F)
    (ht : ∀ u ∈ t.powerset, FlatH R ε D (∑ g ∈ u, g) (∑ g ∈ u, y g))
    (V : InfinitePlace F → ℝ) (hV : ∀ w, V w = 0 ∨ ∃ g ∈ t, 0 ≤ V w ∧ V w ≤ w (g - y g)) :
    Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε)) ≤ 2 * finrank ℚ F * D := by
  have hN : (0 : ℝ) < 2 ^ t.card := by positivity
  have hideal_2 : (2 : ℝ) ^ t.card * Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) ≤
      2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) := by
    have hle := powersetLeInf t y 0
    simp only [zero_add] at hle
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    simp only [map_pow, map_prod] at hdvd
    have hprodA : (∏ u ∈ t.powerset, Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g)) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprodA hdvd)
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hprodA) hdvd
    have hIdealBound_2 : ((Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) ^ 2 ^ t.card : ℕ) : ℝ) ≤
        ((∏ u ∈ t.powerset, Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hle'
    have diffExp := Real.log_le_log (by exact_mod_cast hpos) hIdealBound_2
    push_cast at diffExp
    rw [Real.log_pow, Real.log_prod] at diffExp
    · simp only [Real.log_pow] at diffExp
      rw [Finset.mul_sum]
      push_cast at diffExp
      exact diffExp
    · intro u hu
      exact pow_ne_zero _ (by exact_mod_cast fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h))
  have hOverBd : ∀ w : InfinitePlace F, (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε)) ≤
      2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
    intro w
    rcases hV w with h0 | ⟨g, hg, hV0, hVg⟩
    · rw [h0]
      simp only [mul_zero, zero_div, Real.posLog_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ => Real.posLog_nonneg)
    · have hc : 0 ≤ R / ε := by positivity
      have key := cardLePowerset        t (fun h => h - y h) 0 w hc hg
      have h1 : Real.posLog (R * V w / (2 * ε)) ≤ Real.posLog (R / ε * w (g - y g) / 2) := by
        apply Real.posLog_le_posLog
        · have : 0 ≤ R * V w / (2 * ε) := by positivity
          linarith
        · rw [show R * V w / (2 * ε) = R / ε * V w / 2 by ring]
          gcongr
      have h2 : ∀ u ∈ t.powerset, Real.posLog (R / ε * w (0 + ∑ h ∈ u, (h - y h))) =
          Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
        intro u _
        rw [zero_add, Finset.sum_sub_distrib]
        ring_nf
      rw [Finset.sum_congr rfl h2] at key
      calc (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε))
          ≤ 2 ^ t.card * Real.posLog (R / ε * w (g - y g) / 2) := by gcongr
        _ ≤ _ := key
  have hSumMemPowerset : ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) ≤
      2 ^ t.card * (finrank ℚ F * D) := by
    calc _ ≤ ∑ u ∈ t.powerset, ((finrank ℚ F : ℝ) * D) :=
          Finset.sum_le_sum fun u hu => (ht u hu).2
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have hmainA : (2 : ℝ) ^ t.card * (Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε))) ≤
      2 ^ t.card * (2 * finrank ℚ F * D) := by
    rw [mul_add, Finset.mul_sum]
    calc _ ≤ 2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            (2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          refine add_le_add hideal_2 (Finset.sum_le_sum fun w _ => ?_)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hOverBd w) (by positivity)
      _ = 2 * ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 ^ t.card * (finrank ℚ F * D)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmainA hN

/-- 用归纳法证明指数函数的归属条件。 -/
private lemma expMemSum {S : Set F} {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε)
    (hSubMemPow : ε ≤ 1) (y : F → F) (hy : ∀ g ∈ S, FlatH (Real.exp (7 * D)) ε D g (y g))
    (hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, FlatH (Real.exp (7 * D)) ε D (∑ g ∈ t, g) z)
    (t : Finset F) (ht : (t : Set F) ⊆ S) (hc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1) :
    FlatH (Real.exp (7 * D)) ε D (∑ g ∈ t, g) (∑ g ∈ t, y g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h5 : (5 : ℝ) ≤ D := by obtain ⟨h1, -, h2, -⟩ := finrankBound_10 hD; linarith
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := by positivity
    obtain ⟨z, hz⟩ := hB ∅ (by simp) (by simp; nlinarith)
    have h0 : FlatH (Real.exp (7 * D)) ε D ((0 : F) + 0) z := by simpa using hz
    have := addEq_197 hD hε hSubMemPow hz hz h0
    have hz0Aux : z = 0 := by simpa using this
    simpa [hz0Aux] using hz
  | insert a t ha ih =>
    have htsAux : (t : Set F) ⊆ S := fun x hx => ht (by simp [hx])
    have hct : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
      refine le_trans ?_ hc
      exact_mod_cast Finset.card_le_card (Finset.subset_insert a t)
    obtain ⟨z, hz⟩ := hB (insert a t) ht hc
    rw [Finset.sum_insert ha] at hz ⊢
    have hz' := addEq_197 hD hε hSubMemPow (hy a (ht (by simp))) (ih htsAux hct) hz
    rw [Finset.sum_insert ha, ← hz']
    exact hz

end Lemmas

/-- 分情况证明条件 NumFieldLogCond_2。 -/
theorem mvPolyAux_128 : NumFieldLogCond_2 := by
  intro F _ _ S D ε hD hε hSubMemPow hS
  classical
  obtain ⟨hdisc, hcov, hD1, hD2Aux⟩ := finrankBound_10 hD
  set R := Real.exp (7 * D) with hSmEqMaxSm
  have hR : 0 < R := Real.exp_pos _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, FlatH R ε D (∑ g ∈ t, g) z := fun t ht hc => existsIdealIdeal (hS t ht hc)
  have hsingle : ∀ g ∈ S, ∃ z, FlatH R ε D g z := by
    intro g hg
    obtain ⟨z, hz⟩ := hB {g} (by simpa using hg) (by simp; nlinarith)
    exact ⟨z, by simpa using hz⟩
  set y : F → F := fun g => if h : g ∈ S then Classical.choose (hsingle g h) else 0 with hydef
  have hy : ∀ g ∈ S, FlatH R ε D g (y g) := by
    intro g hg
    simp only [hydef, hg, ↓reduceDIte]
    exact Classical.choose_spec (hsingle g hg)
  have hI : ∀ g, idealAux_23 (y g) ≠ ⊥ := by
    intro g
    by_cases hg : g ∈ S
    · exact (hy g hg).1
    · simp [hydef, hg, topEq_58]
  have hsum := expMemSum hD hε hSubMemPow y hy hB
  rcases S.eq_empty_or_nonempty with hSe | hNeA
  · refine ⟨1, one_ne_zero, houseLeR fun w => ?_, by simp [hSe]⟩
    simpa using Real.one_le_exp (by linarith)
  have hbdd : ∀ w : InfinitePlace F, BddAbove ((fun g => w (g - y g)) '' S) := by
    intro w
    refine ⟨ε / R * Real.exp (finrank ℚ F * D), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact subLeExp_4 hR hε (hy g hg) w
  set Z : InfinitePlace F → ℝ := fun w => sSup ((fun g => w (g - y g)) '' S) with space38
  have hSubEq_21 : ∀ w, ∀ g ∈ S, w (g - y g) ≤ Z w :=
    fun w g hg => le_csSup (hbdd w) ⟨g, hg, rfl⟩
  have hZ0 : ∀ w, 0 ≤ Z w := by
    intro w
    obtain ⟨g, hg⟩ := hNeA
    exact le_trans (by positivity) (hSubEq_21 w g hg)
  have hEvalEqZero : ∀ w : InfinitePlace F, ∃ g ∈ S, Z w / 2 ≤ w (g - y g) := by
    intro w
    rcases (hZ0 w).eq_or_lt with h0 | hpos
    · obtain ⟨g, hg⟩ := hNeA
      exact ⟨g, hg, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (hNeA.image _) (show Z w / 2 < Z w by linarith)
      exact ⟨g, hg, hlt.le⟩
  choose subA6 posLogAux_4 hEvalEqZero using hEvalEqZero
  set k₀ : ℕ := ⌈3 * finrank ℚ F * D⌉₊ with hk₀
  have hFinrankEq_29 : (k₀ : ℝ) ≤ 3 * finrank ℚ F * D + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have hCardLeFinrank : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) ≤ 2 * finrank ℚ F * D := by
    intro t ht hc
    have := logLeFinrank_8 hR hε t y
      (fun u hu => hsum u (fun x hx => ht (Finset.mem_powerset.1 hu hx))
        (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) hc))
      (fun _ => 0) (fun _ => Or.inl rfl)
    simpa using this
  obtain ⟨t₀, hIdeal_7, hToNNRealEqCoeToNNReal_6, ht₀⟩ := cardLeInf S (fun g => idealAux_23 (y g)) hI
    (Real.exp (2 * finrank ℚ F * D)) k₀ (by
      have hDBound : 0 < (finrank ℚ F : ℝ) * D := by nlinarith
      have hl : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hk : 3 * (finrank ℚ F : ℝ) * D ≤ k₀ := Nat.le_ceil _
      calc Real.exp (2 * finrank ℚ F * D) < Real.exp (Real.log 2 * k₀) :=
            Real.exp_lt_exp.2 (by nlinarith)
        _ = 2 ^ k₀ := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]) (by
      intro t ht hc
      have hpos : 0 < (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) : ℝ) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
          infNeBot _ hI _ (Ideal.absNorm_eq_zero_iff.1 h))
      have := hCardLeFinrank t ht (by
        have : (t.card : ℝ) ≤ k₀ := by exact_mod_cast hc
        nlinarith)
      calc (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) : ℝ)
          = Real.exp (Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (2 * finrank ℚ F * D) := Real.exp_le_exp.2 this)
  set t := t₀ ∪ Finset.univ.image subA6 with htdef
  have htS : (t : Set F) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hIdeal_7 h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      exact posLogAux_4 w
  have hCardEqBy_40 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  have htc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
    have h1 : t.card ≤ t₀.card + (Finset.univ.image subA6).card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image subA6).card ≤ Fintype.card (InfinitePlace F) :=
      Finset.card_image_le.trans (by simp)
    have : (t.card : ℝ) ≤ k₀ + finrank ℚ F := by
      exact_mod_cast h1.trans (add_le_add hToNNRealEqCoeToNNReal_6 (h2.trans hCardEqBy_40))
    nlinarith
  have spanUniv_33 := logLeFinrank_8 hR hε t y
    (fun u hu => hsum u (fun x hx => htS (Finset.mem_powerset.1 hu hx))
      (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) htc))
    (fun w => Z w / 2) (fun w => Or.inr ⟨subA6 w, by simp [htdef], by linarith [hZ0 w], hEvalEqZero w⟩)
  set J := t.inf fun g => idealAux_23 (y g) with hJdef
  have hJA : J ≠ ⊥ := infNeBot _ hI _
  have hIdealEqBy_2 : ∀ g ∈ S, J ≤ idealAux_23 (y g) := fun g hg =>
    le_trans (Finset.inf_mono Finset.subset_union_left) (ht₀ g hg)
  obtain ⟨a, haJ, ha0, ha⟩ := aNeInfinitePlace_2 hD hε J hJA Z hZ0 (by
    convert spanUniv_33 using 4 with w
    rw [hSmEqMaxSm]
    ring_nf)
  refine ⟨a, ha0, houseLeR fun w => (ha w).1, fun g hg => ?_⟩
  refine ⟨(a : F) * y g, (iffIdeal).1 (hIdealEqBy_2 g hg haJ), houseLeR fun w => ?_⟩
  have : (a : F) * g - (a : F) * y g = (a : F) * (g - y g) := by ring
  rw [this, map_mul]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc w (a : F) * w (g - y g) ≤ w (a : F) * Z w :=
        mul_le_mul_of_nonneg_left (hSubEq_21 w g hg) (by positivity)
    _ ≤ ε := (ha w).2

theorem mvPolyAux_241 : NumFieldLogCond_2 := mvPolyAux_128

end Arithmetic.AllDegreesForm
end
end

/- P.M36104 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory

/-- 用多项式估计证明 (2 : ℝ) ≤ indicator2 F 等条件。 -/
private theorem indicatorEqBound_2 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ indicator2 F ∧ 1 ≤ logAux_4 F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧
      finrankExp F ≤ Real.exp (logAux_4 F) ∧ (1 : ℝ) ≤
          ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ ∧
      2 * (⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ : ℝ) ≤ Real.exp (3 * logAux_4 F) := by
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hcongAux_3 : (indicator2 F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [indicator2]
  have logAux_162 : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hl2Aux : (2 : ℝ) ≤ indicator2 F := by rw [hcongAux_3]; linarith
                                             [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have realAux_36 : (indicator2 F : ℝ) ≤ 3 * finrank ℚ F := by rw [hcongAux_3]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have hByEq_16 : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : finrankExp F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) := rfl
  have hOneEq_13 : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hByEq_16
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hExpEq_17 : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscr F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * finrankExp F ≤ Real.exp (logAux_4 F) := by
    rw [hExpEq_17]; nlinarith
  have hX1 : 1 ≤ logAux_4 F := by
    unfold logAux_4
    have h6Aux : 1 ≤ Real.log (3 * finrankExp F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have cardAux_132 : (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) := by nlinarith
  set x : ℝ := 8 * indicator2 F * finrank ℚ F * finrankExp F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨hl2Aux, hX1, cardAux_132, by linarith, hg1, ?_⟩
  have toIntegerAux : (3 * finrankExp F) ^ 3 ≤ Real.exp (3 * logAux_4 F) := by
    rw [show 3 * logAux_4 F = (3 : ℕ) * logAux_4 F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * finrankExp F := by
    rw [hx]
    have hμ0 : 0 ≤ finrankExp F := by linarith
    have h1 : (indicator2 F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hFinrankExpEq : x ≤ 12 * finrankExp F ^ 2 := by nlinarith
  nlinarith

/-- 用多项式估计证明对数的比较关系。 -/
private theorem logBound_404 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Aux : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have hd0Aux : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have hLdNonneg : Real.log d ≤ X := (Real.log_le_iff_le_exp hd0Aux).2 hd
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hpowA : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hd0Aux.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hSumNeZero : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

/-- 利用单调性证明指数函数的比较关系。 -/
private theorem expBound_93 (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Aux : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hClBallMem : 0 < X := by linarith
  have hltAux : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have logAux_160 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have hCoeffEqConstantCoeff : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) hClBallMem.le]
  have toConeAux : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have hMapSubLeEq : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hd0Aux : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have hd2Impl : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ hd0Aux hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have isUnitAux_123 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast powLeExp_4 (l + 1)
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := powLeExp_4 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hd2Impl isUnitAux_123 (by positivity) (Real.exp_pos _).le) h8Aux (by norm_num)
      (by positivity)
  have housePhase : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have hExp_2 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [housePhase]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left hExp_2 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := powLeExp_4 (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul h8Aux hd2Impl (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have hExpEq_32 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hExpEq_32]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hprodA : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have hLogLeLx : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) hLogLeLx (by positivity)
          (by positivity)
      have honeA : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          isUnitAux_123.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul h8Aux hd hd0Aux (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private theorem addLeExp_5 {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

/-- 以 1 / 4 为上界。 -/
private theorem expAux_102 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Aux : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with hLdef
  have hL : (2 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have hL0Aux : (0 : ℝ) ≤ L := by linarith
  have hClBallMem : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have logAux_160 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg hL0Aux hClBallMem) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have hCoeffEqConstantCoeff : X ≤ Q / 4 := by
    have := mul_nonneg hClBallMem (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have toConeAux : L ≤ L * X := by nlinarith
  have hMapSubLeEq : 4 ≤ Q := by rw [hQ]; nlinarith
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have housePhase : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := powLeExp_4
  have hd2Impl : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine addLeExp_5 ?_ (by positivity)
    rw [housePhase]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hLtOfLeOfNeEq : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have hl1Aux : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have hExpEq_53 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have hinAux : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hvAux : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [housePhase]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have cardBaseChange : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have hQ2Aux : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have hExpEq_26 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [hQ2Aux, hExpEq_26, hExpEq_53]
  have cofNorm : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have hT2Impl : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have coefficientNormMvPolynomial : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  linarith

/-- 利用单调性证明条件 ArithAllDegreesFormCond_26。 -/
theorem indicatorEqFinrank : ArithAllDegreesFormCond_26 := by
  intro castAddEmbAux primeCond_23 hCD onePtD frobLim hKC F _ _
  classical
  obtain ⟨hl2Aux, hX1, cardAux_132, hSmulNeZeroDistinct, hg1, hg3⟩ := indicatorEqBound_2 F
  set l := indicator2 F with hl
  set X := logAux_4 F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ with hg
  obtain ⟨sc, c, hscAux, hfr, hwt⟩ := castAddEmbAux F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have hG1Aux : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hG0Aux : 0 < G := by linarith
  obtain ⟨tendsto16, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set expAux_163 : ℝ := Real.exp (-(Λ / 2)) with hValuePos_40
  set hFinSuccEquivCEq : ℝ := Real.exp (-(Λ / 4)) with poly120
  set hIntegralBoundEq : ℝ := hFinSuccEquivCEq / (5 * d * D + 1) with hAddBound_32
  have hD0 : 0 < D := by positivity
  have hLogEqBy_35 : 2 ≤ l := by exact_mod_cast hl2Aux
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨hLogBound_121, hActEq_2⟩ := logBound_404 l X d g hLogEqBy_35 hX1 hd1Aux cardAux_132 hg1 hg3
  obtain ⟨hExpBound_25, finsuppSingle_53, realAux_47, finrankAux_24, keyAux_7⟩ := expBound_93 l X d hLogEqBy_35 hX1 hd1Aux cardAux_132
  have hAddLePow := expAux_102 l X d g hLogEqBy_35 hX1 hd1Aux cardAux_132 hg1 hg3
  obtain ⟨s', hLogHeightEqBy_6, hs'⟩ := primeCond_23 F (fun i => valueAux sc (c i)) G D hFinSuccEquivCEq hG1Aux ⟨tendsto16, b', hb, hb'⟩ hLogBound_121
    (Real.exp_pos _) hExpBound_25
  let S : Set F := {h | TraceHouseCond (fun i => valueAux sc (c i)) h ∧
    HouseFinrankCond (fun i => valueAux sc (c i)) ((s' : F) * h) hIntegralBoundEq}
  have hCastAddEmb : 0 < hIntegralBoundEq := by positivity
  obtain ⟨a, ha0, integerAux_19, haS⟩ := hCD F S D hFinSuccEquivCEq
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := sumMemCard (s' : F) hIntegralBoundEq t fun x hx => ht hx
    refine hs' _ h1 (arithmeticAllDegreesForm_37 h2 ?_)
    rw [hAddBound_32, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have hHouseEqExpLeExp : house ((a : 𝓞 F) : F) ≤ Real.exp A := integerAux_19.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨aevalMemSubmod_2, htf, hCastAddEmb_2⟩ := onePtD F a A ha0 hHouseEqExpLeExp
  have modA : logAux_4 F + Real.log (2 * G) ≤ A := hActEq_2
  obtain ⟨tiA, hti, hValueHb⟩ := frobLim F (fun i => valueAux sc (c i)) G a A hG1Aux
      ⟨tendsto16, b', hb, hb'⟩ ha0 hHouseEqExpLeExp modA
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) aevalMemSubmod_2) tiA
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubmod_2 j := fun j => by simp [s, e₃]
  have chooseBasisIndex : ∀ j, s (e₄ j) = tiA j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set AffineHeightSubfieldCond : ℝ := Real.exp (200 * l * X) with independentAux_2
  have hOneLeExpEq : 1 ≤ AffineHeightSubfieldCond := Real.one_le_exp (by positivity)
  have hsh : ∀ i, house ((s i : 𝓞 F) : F) ≤ AffineHeightSubfieldCond := by
    have hSumNeZero : 0 ≤ (l : ℝ) * X := by positivity
    have hLogEqLogLeLog_10 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right hl2Aux (by linarith only [hX1])
    have singleIdentity : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [hl2Aux]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (hscAux i).1.trans (hg3.trans (Real.exp_le_exp.2 singleIdentity))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact hLogHeightEqBy_6.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [hSumNeZero]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc finrankExp F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right hSmulNeZeroDistinct (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ AffineHeightSubfieldCond := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hLogEqLogLeLog_10, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hSumNeZero]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set ThetaHeightBounds : ℝ := AffineHeightSubfieldCond ^ (l + 1 + 1 + 3 * l + (l + 1)) with housePhase
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, hsh, ?_⟩
  have hC0Aux : 0 ≤ C := by positivity
  refine ringOfIntegersBasis s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' expAux_163 C ThetaHeightBounds Λ (Real.exp_pos _) hC0Aux
    (houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh) ?_ finsuppSingle_53 hKC realAux_47 finrankAux_24
  intro Y ξ η hValueNonneg_21 hKBound_6 hξ
  obtain ⟨h, coneAux_47, hLogEqBy_16⟩ := valueLeFinrank s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' Y ξ η hValueNonneg_21 hξ
  have hnd := valueGt_2 s sc e₁ chooseBasisIndex_2 k₂ hk₂ c G hG0Aux hc b' hb hb' tendsto16 Y ξ η C hValueNonneg_21 hC0Aux hξ h hLogEqBy_16
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨coneAux_47, arithmeticAllDegreesForm_37 hnd (by
    refine le_trans ?_ keyAux_7
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul hKBound_6 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hC0Aux hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have hAevalIffEval : ∀ J, |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * ThetaHeightBounds) := by
    intro J
    have h1 := hLogEqBy_16 ((phaseAux s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh J
    calc _ ≤ |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((phaseAux s ∅ J : 𝓞 F) : F)| +
          |Y ((phaseAux s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * ThetaHeightBounds + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hValueNonneg_21 hC0Aux))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * ThetaHeightBounds) := by ring
  refine ⟨h, traceRoundMap h fun x => ?_, hLogEqBy_16⟩
  obtain ⟨m, hm⟩ := traceLeFinrank_2 s sc e₁ chooseBasisIndex_2 aevalMemSubmod_2 e₃ chooseBasisIndex_3 tiA e₄ chooseBasisIndex hdisj c G hG0Aux hc b'
    hb tendsto16 h coneAux_47 ξ (η * (1 + C * ThetaHeightBounds)) hAevalIffEval a hFinSuccEquivCEq hδ (2 ^ l * (Real.exp A + 2)) ThetaHeightBounds
    (Real.exp (10 * l * A)) hCastAddEmb_2 (fun J =>
        (houseLePow aevalMemSubmod_2 AffineHeightSubfieldCond hOneLeExpEq (fun j => chooseBasisIndex_3 j ▸ hsh (e₃ j)) J).trans
      (pow_le_pow_right₀ hOneLeExpEq (by omega)))
    hValueHb x
  refine ⟨m, hm.trans (le_trans ?_ hAddLePow)⟩
  have hAddEq_168 : η * (1 + C * ThetaHeightBounds) ≤ expAux_163 * (1 + C * ThetaHeightBounds) :=
    mul_le_mul_of_nonneg_right hKBound_6 (by positivity)
  have hA0Aux : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end Arithmetic.AllDegreesForm
end
end

/- P.M29504 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset

variable {F : Type} [Field F] [NumberField F]

private lemma houseLeB (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)),
      (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

omit [NumberField F] in
private lemma embeddingEqZero_2 {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]

private lemma genEqEval (τ : InfinitePlace F → ℂ) (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ finrankExp F := by
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [mul_one] at h
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real,
      norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h

private def equivFinInfinitePlace_2 (w : InfinitePlace F) (j : ℕ) : ℤ :=
  if ((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit j then -1 else 1

private lemma mulEqOne_84 (w : InfinitePlace F) (j : ℕ) :
    equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 w j = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num

private lemma normEqOne_18 (w : InfinitePlace F) (j : ℕ) : ‖((equivFinInfinitePlace_2 w j : ℤ) : ℂ)‖ = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> simp

private lemma cardLtIndicatorEq : Fintype.card (InfinitePlace F) < 2 ^ indicator2 F := by
  have h1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← sum_mult_eq]
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w _ => mult_pos
  have h2 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  calc _ ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h1.trans h2
    _ < 2 ^ indicator2 F := Nat.pow_lt_pow_right (by norm_num) (by unfold indicator2; omega)

/-- 用反证法证明与i有关的存在性结论。 -/
private lemma existsIndicatorEq {w v : InfinitePlace F} (h : w ≠ v) :
    ∃ i : Fin (indicator2 F), equivFinInfinitePlace_2 w i ≠ equivFinInfinitePlace_2 v i := by
  by_contra hNeA
  simp only [not_exists, not_not] at hNeA
  apply h
  apply (Fintype.equivFin (InfinitePlace F)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < indicator2 F
  · have := hNeA ⟨i, hi⟩
    simp only [equivFinInfinitePlace_2] at this
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit i)
      with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) v : ℕ).testBit i)
      with h2 | h2 <;> simp_all
  · have h2 : 2 ^ indicator2 F ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) w).2.trans cardLtIndicatorEq) h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) v).2.trans cardLtIndicatorEq) h2)]

private lemma sizeBound_8 {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hnt : n * t ≤ 1) :
    (1 + t) ^ n ≤ 1 + 2 * n * t := by
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h0 : (0 : ℝ) ≤ n * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := n * t) (by rw [abs_of_nonneg h0]; exact hnt)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (n * t) - 1)]

/-- 给出 ‖∏ j, z j - ∏ j, c j‖ 的上界。 -/
private lemma prodLeCard6 {n : ℕ} (z c : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j, ‖c j‖ ≤ 1) (hz : ∀ j, ‖z j - c j‖ ≤ a) :
    ‖∏ j, z j - ∏ j, c j‖ ≤ (1 + a) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun j => z j.succ) (fun j => c j.succ) (fun j => hc _) (fun j => hz _)
    have hc1 : ‖∏ j : Fin n, c j.succ‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc _)
    have h2 : ‖∏ j : Fin n, z j.succ‖ ≤ (1 + a) ^ n := by
      have := norm_sub_norm_le (∏ j : Fin n, z j.succ) (∏ j : Fin n, c j.succ)
      linarith
    have e : z 0 * ∏ j : Fin n, z j.succ - c 0 * ∏ j : Fin n, c j.succ =
        (z 0 - c 0) * ∏ j : Fin n, z j.succ +
          c 0 * (∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ) := by ring
    rw [e]
    calc _ ≤ ‖z 0 - c 0‖ * ‖∏ j : Fin n, z j.succ‖ +
          ‖c 0‖ * ‖∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ a * (1 + a) ^ n + 1 * ((1 + a) ^ n - 1) :=
          (add_le_add) (mul_le_mul (hz 0) h2 (norm_nonneg _) ha)
            (mul_le_mul (hc 0) h1 (norm_nonneg _) zero_le_one)
      _ = (1 + a) ^ (n + 1) - 1 := by ring

private lemma valueEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (a b : Fin r → ℤ) :
    valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) = ∏ j, ((a j : R) * s j + b j) := by
  unfold valueAux phaseAux
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty, Finset.compl_eq_univ_sdiff]
  push_cast
  rw [Finset.prod_mul_distrib]
  ring

open Classical in
private def arithmeticAllDegreesForm_44 (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0

/-- 分情况证明代数迹的比较关系。 -/
private lemma infinitePlaceLeTrace (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (hErrBd : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤
      ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with hSdef
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ :=
    fun k => (mult k.1 : ℝ) * (k.1.embedding x * arithmeticAllDegreesForm_44 k k.1).re with hMdefA
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v)).re with hSmEqMaxSm
  have htrAux : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [traceEqInfinitePlace]
    have hGLeMul : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * arithmeticAllDegreesForm_44 k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [hMdefA]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ hvAux; simp [arithmeticAllDegreesForm_44, hvAux]
      · simp
    rw [hGLeMul, hSmEqMaxSm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * arithmeticAllDegreesForm_44 k v) +
      v.embedding x * (v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v) by ring, Complex.add_re]
    ring
  have hmainA : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) *
        (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [hMdefA, arithmeticAllDegreesForm_44, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one,
        one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (embeddingEqZero_2 hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have hErrLePow : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (hErrBd v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [htrAux, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left hmainA hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

private lemma houseLeInfinitePlace (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  houseLeB x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)

/-- 用反证法证明 HouseFinrankCond_2 (fun i => b (κ i)) G。 -/
private lemma finrankToFunGt (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (logMax_18 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (hErrBd : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k : F) - G * arithmeticAllDegreesForm_44 k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) :
    HouseFinrankCond_2 (fun i => b (κ i)) G := by
  refine ⟨fun i => logMax_18 _, ?_⟩
  have hlowAux := infinitePlaceLeTrace (fun k => (b k : F)) hG hErrBd
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| =
      ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
    (Fintype.sum_equiv κ _ _ fun i => rfl).symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := hlowAux x
    rw [hsum, hx] at h0
    simp only [Pi.zero_apply, Rat.cast_zero, abs_zero, Finset.sum_const_zero] at h0
    have hS : ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ 0 := by
      by_contra hneg
      have : 0 < G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x := by
        have := not_le.1 hneg; positivity
      linarith
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hw : InfinitePlace.mk φ x ≤ 0 :=
      (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
        ((Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x) (fun w _ => by positivity)
          (Finset.mem_univ (InfinitePlace.mk φ))).trans hS)
    rw [InfinitePlace.apply] at hw
    exact (map_eq_zero φ).1 (norm_le_zero_iff.1 hw)
  have hdim : finrank ℚ F = finrank ℚ (Fin (finrank ℚ F) → ℚ) := by simp
  let e := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ y, Φ (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun i => e.symm (Pi.single i 1), fun i j => ?_, fun i => ?_⟩
  · have := congr_fun (he (Pi.single i 1)) j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  · have h := hlowAux (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤
        (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (houseLeInfinitePlace _) hG.le
      _ ≤ 4 := by nlinarith

private lemma mulEq_525 {w v : InfinitePlace F} {j : ℕ}
    (h : equivFinInfinitePlace_2 w j ≠ equivFinInfinitePlace_2 v j) : equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j = -1 := by
  unfold equivFinInfinitePlace_2 at *; split_ifs at * <;> simp_all

private lemma normLeOneAux_17 (w v : InfinitePlace F) (j : ℕ) :
    ‖(((equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j : ℤ) : ℂ) + 1) / 2‖ ≤ 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num

private def indicatorEq_17 (k : Σ w : InfinitePlace F, Fin (mult w)) : Fin (indicator2 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then 0 else 1) (fun j => equivFinInfinitePlace_2 k.1 j)

private def indicatorEq_15 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Fin (indicator2 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then (g : ℤ) else 0) (fun _ => (g : ℤ))

private def indicatorEq_24 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Finset (Fin (indicator2 F + 1)) → ℤ :=
  fun J => (∏ j ∈ J, indicatorEq_17 k j) * ∏ j ∈ Jᶜ, indicatorEq_15 g k j

open Classical in
private def lastCasesMotive_2 (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) : ℂ :=
  Fin.lastCases (motive := fun _ => ℂ) (if IsReal v then (g : ℂ) else g * Complex.I)
    (fun i => (equivFinInfinitePlace_2 v i : ℂ) * g) j

private lemma normEqG (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) :
    ‖lastCasesMotive_2 g j v‖ = g := by
  induction j using Fin.lastCases with
  | last => simp only [lastCasesMotive_2, Fin.lastCases_last]; split_ifs <;> simp
  | cast i =>
    have : |((equivFinInfinitePlace_2 v i : ℤ) : ℝ)| = 1 := by unfold equivFinInfinitePlace_2; split_ifs <;> simp
    simp [lastCasesMotive_2, this]

private lemma valueEqProd {r : ℕ} (s : Fin r → 𝓞 F) (a b : Fin r → ℤ) (φ : F →+* ℂ) :
    φ ((valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) : 𝓞 F) : F) =
      ∏ j, ((a j : ℂ) * φ (s j) + b j) := by
  rw [valueEqProd_2]; simp [map_prod]

/-- 用归纳法证明维数的比较关系。 -/
private lemma valuationEq_55 {g : ℕ} (hg : 0 < g) (s : Fin (indicator2 F + 1) → 𝓞 F)
    (hs : ∀ j v, ‖v.embedding (s j : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F)
    (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) :
    ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) -
        (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * arithmeticAllDegreesForm_44 k v‖ ≤
      ((2 * g) ^ indicator2 F * g : ℝ) * ((1 + finrankExp F / g) ^ (indicator2 F + 1) - 1) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hgcImpl : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hμ : 0 ≤ finrankExp F := (norm_nonneg _).trans (hs 0 v)
  let sc : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) (g : ℂ)
    (fun _ => 2 * (g : ℂ))
  have hscAux : ∀ j, sc j ≠ 0 := by
    intro j; induction j using Fin.lastCases with
    | last => simpa [sc] using hgcImpl
    | cast i => simpa [sc] using hgcImpl
  let Z : Fin (indicator2 F + 1) → ℂ := fun j =>
    ((indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j) / sc j
  let C : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ)
    (if (k.2 : ℕ) = 0 then 1 else lastCasesMotive_2 g (Fin.last _) v / g)
    (fun i => (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2)
  have hembAux : v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) =
      (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * ∏ j, Z j := by
    unfold indicatorEq_24
    rw [valueEqProd]
    have h1 : ∀ j, (indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j = sc j * Z j :=
      fun j => (mul_div_cancel₀ _ (hscAux j)).symm
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    simp [sc]
  have hT : arithmeticAllDegreesForm_44 k v = ∏ j, C j := by
    by_cases hvAux : v = k.1
    · rw [arithmeticAllDegreesForm_44, Fin.prod_univ_castSucc]
      simp only [hvAux, ↓reduceIte]
      have h1 : ∀ i : Fin (indicator2 F), C i.castSucc = 1 := by
        intro i
        simp only [C, Fin.lastCases_castSucc, hvAux, mulEqOne_84]
        norm_num
      simp only [h1, Finset.prod_const_one, one_mul, C, Fin.lastCases_last]
      split_ifs with ht
      · rfl
      · have hnr : ¬ IsReal v := by
          intro hr
          have hm : mult k.1 = 1 := mult_isReal ⟨k.1, hvAux ▸ hr⟩
          have := k.2.2
          omega
        simp only [lastCasesMotive_2, Fin.lastCases_last, hnr, ↓reduceIte]
        field_simp
    · obtain ⟨i, hi⟩ := existsIndicatorEq (Ne.symm hvAux)
      rw [arithmeticAllDegreesForm_44]
      simp only [hvAux, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
      have h' : ((equivFinInfinitePlace_2 k.1 i : ℂ) * equivFinInfinitePlace_2 v i) = -1 := by
        exact_mod_cast mulEq_525 hi
      simp only [C, Fin.lastCases_castSucc, Int.cast_mul, h']
      ring
  have hC : ∀ j, ‖C j‖ ≤ 1 := by
    intro j; induction j using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      split_ifs with ht
      · simp
      · rw [norm_div, normEqG, Complex.norm_natCast, div_self hg'.ne']
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact normLeOneAux_17 _ _ _
  have hZImpl : ∀ j, ‖Z j - C j‖ ≤ finrankExp F / g := by
    intro j; induction j using Fin.lastCases with
    | last =>
      have h := hs (Fin.last _) v
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_last]
      split_ifs with ht
      · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, div_self hgcImpl, sub_self,
          norm_zero]
        positivity
      · simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
        rw [← sub_div, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right h hg'.le
    | cast i =>
      have h := hs i.castSucc v
      simp only [lastCasesMotive_2, Fin.lastCases_castSucc] at h
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_castSucc]
      have e : ((equivFinInfinitePlace_2 k.1 i : ℂ) * v.embedding (s i.castSucc) + ((g : ℤ) : ℂ)) / (2 * g) -
          (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2 = (equivFinInfinitePlace_2 k.1 i : ℂ) *
            (v.embedding (s i.castSucc) - (equivFinInfinitePlace_2 v i : ℂ) * g) / (2 * g) := by
        field_simp; push_cast; ring
      rw [e, norm_div, norm_mul, normEqOne_18, one_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat]
      calc _ ≤ finrankExp F / (2 * g) := div_le_div_of_nonneg_right h (by positivity)
        _ ≤ finrankExp F / g := div_le_div_of_nonneg_left hμ hg' (by linarith)
  rw [hembAux, hT, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (prodLeCard6 Z C (by positivity) hC hZImpl)
    (by positivity)

private lemma indicatorEqLastCases (k : Σ w : InfinitePlace F, Fin (mult w)) (j : Fin (indicator2 F + 1)) :
    |(indicatorEq_17 k j : ℝ)| ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_17, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp only [indicatorEq_17, Fin.lastCases_castSucc]; unfold equivFinInfinitePlace_2; split_ifs <;> simp

private lemma indicatorEqLeG (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w))
    (j : Fin (indicator2 F + 1)) : |(indicatorEq_15 g k j : ℝ)| ≤ g := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_15, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp [indicatorEq_15]

/-- 用归纳法证明条件 NumFieldIndicatorEq_2。 -/
theorem finrankFinrankPos_11 : NumFieldIndicatorEq_2 := by
  intro F _ _ g hg
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := by unfold indicator2; omega
    exact_mod_cast this
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hCoeffLeN : 0 < g := by exact_mod_cast hg0
  have hDd : 2 ≤ (indicator2 F : ℝ) * finrank ℚ F := by nlinarith
  have hμg : 16 * finrankExp F ≤ g := by nlinarith [mul_le_mul_of_nonneg_right hDd hμ.le]
  set t := finrankExp F / g with ht
  have ht0Aux : 0 ≤ t := by positivity
  have eqnCutSubIff : 8 * indicator2 F * finrank ℚ F * t ≤ 1 := by
    have : 8 * (indicator2 F : ℝ) * finrank ℚ F * t =
        8 * indicator2 F * finrank ℚ F * finrankExp F / g := by
      rw [ht]; ring
    rw [this, div_le_one hg0]
    exact hg
  have hpowA : (1 + t) ^ (indicator2 F + 1) - 1 ≤ 3 / (8 * finrank ℚ F) := by
    have hdt : 0 ≤ (finrank ℚ F : ℝ) * t := by positivity
    have h1 := sizeBound_8 (indicator2 F + 1) ht0Aux (by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt, mul_nonneg (sub_nonneg.2 hd) ht0Aux])
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt]
  have hex : ∀ j, ∃ a : 𝓞 F, ∀ v : InfinitePlace F,
      ‖v.embedding (a : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F := by
    intro j
    apply genEqEval
    intro w hw
    induction j using Fin.lastCases with
    | last => simp [lastCasesMotive_2, hw]
    | cast i => simp [lastCasesMotive_2]
  choose s hs using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  have valuationAlgebraMap_5 := valuationEq_55 hCoeffLeN s hs
  set G : ℝ := (2 * g) ^ indicator2 F * g with hG
  have hG0Aux : 0 < G := by positivity
  have hX : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ 3 / 8 * G / finrank ℚ F := by
    rw [mul_comm, div_eq_mul_inv]
    calc ((1 + t) ^ (indicator2 F + 1) - 1) * G ≤ 3 / (8 * finrank ℚ F) * G :=
          mul_le_mul_of_nonneg_right hpowA hG0Aux.le
      _ = 3 / 8 * G * (finrank ℚ F : ℝ)⁻¹ := by field_simp
  have hX1 : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ G := by
    refine hX.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, fun i => indicatorEq_24 g (κ i), fun i => ⟨?_, fun w => ?_⟩, ?_, fun i J => ?_⟩
  · refine houseLeB _ (by positivity) fun w => ?_
    rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (w.embedding (s i : F)) (lastCasesMotive_2 g i w)
    rw [normEqG] at h1
    linarith [hs i w]
  · rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (lastCasesMotive_2 g i w) (w.embedding (s i : F))
    rw [norm_sub_rev, normEqG] at h1
    linarith [hs i w]
  · apply finrankToFunGt (fun k => valueAux s (indicatorEq_24 g k)) hG0Aux _ _ κ
    · intro k
      refine houseLeB _ (by positivity) fun v => ?_
      rw [← norm_embedding_eq]
      have h1 := valuationAlgebraMap_5 k v
      have h2 : ‖arithmeticAllDegreesForm_44 k v‖ ≤ 1 := by unfold arithmeticAllDegreesForm_44; split_ifs <;> simp
      have h3 := norm_sub_norm_le (v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F))
        ((G : ℂ) * arithmeticAllDegreesForm_44 k v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0Aux.le] at h3
      nlinarith
    · intro v
      calc ∑ k, ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) - (G : ℂ) * arithmeticAllDegreesForm_44 k v‖
          ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), G * ((1 + t) ^ (indicator2 F + 1) - 1) :=
            Finset.sum_le_sum fun k _ => valuationAlgebraMap_5 k v
        _ = finrank ℚ F * (G * ((1 + t) ^ (indicator2 F + 1) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ ≤ finrank ℚ F * (3 / 8 * G / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ ≤ 3 / 4 * G := by
            rw [mul_div_cancel₀ _ (by positivity)]
            linarith
  · have e1 : Real.exp (Real.log (2 * g) * J.card) = (2 * g) ^ J.card := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (2 * (g : ℝ)) ^ J.card = ∏ _j ∈ J, (2 * (g : ℝ)) := (Finset.prod_const _).symm
    rw [e1]
    simp only [indicatorEq_24]
    push_cast
    rw [e2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ j ∈ J, |(indicatorEq_17 (κ i) j : ℝ)|) * (∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)|) *
          ∏ _j ∈ J, (2 * (g : ℝ))
        = (∏ j ∈ J, (|(indicatorEq_17 (κ i) j : ℝ)| * (2 * g))) *
            ∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)| := by
          rw [Finset.prod_mul_distrib (s := J) (f := fun j => |(indicatorEq_17 (κ i) j : ℝ)|)
            (g := fun _ => 2 * (g : ℝ))]
          ring
      _ ≤ (∏ _j ∈ J, (2 * (g : ℝ))) * ∏ _j ∈ Jᶜ, (2 * (g : ℝ)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · nlinarith [indicatorEqLastCases (κ i) j]
          · linarith [indicatorEqLeG g (κ i) j]
      _ = 2 * ((2 * g) ^ indicator2 F * g) := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

end Arithmetic.AllDegreesForm
end
end

/- P.M54816 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}

private def DegreeCoeffCond_3 (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma absurdNotLtZero_3 (p : MvPolynomial (Fin r) R) : DegreeCoeffCond_3 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma DegreeCoeffCond_3.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : DegreeCoeffCond_3 a p)
    (hb : b ≤ a) : DegreeCoeffCond_3 b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma DegreeCoeffCond_3.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : DegreeCoeffCond_3 a p)
    (hq : DegreeCoeffCond_3 b q) : DegreeCoeffCond_3 (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdegAux : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma finsuppDegreeEqZeroIff_2 {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    DegreeCoeffCond_3 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma DegreeCoeffCond_3.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : DegreeCoeffCond_3 a p) (k : ℕ) :
    DegreeCoeffCond_3 (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact absurdNotLtZero_3 _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma sumMemProd_6 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, DegreeCoeffCond_3 (a i) (f i)) :
    DegreeCoeffCond_3 (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using absurdNotLtZero_3 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sumMembership_41 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, DegreeCoeffCond_3 n (f i)) : DegreeCoeffCond_3 n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma aevalAux_27 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCond_3 n p) : DegreeCoeffCond_3 n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine sumMembership_41 _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have hprodA : DegreeCoeffCond_3 d.degree (∏ i, Φ i ^ d i) := by
    have := sumMemProd_6 Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (finsuppDegreeEqZeroIff_2 (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (absurdNotLtZero_3 (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (hprodA.mono hn)

private lemma aevalAux_6 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : DegreeCoeffCond m η η') : DegreeCoeffCond m (aeval Φ η) (aeval Φ η') := by
  have hd : DegreeCoeffCond_3 m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := aevalAux_27 hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end ExpSr

section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma constantCoeffEqAeval (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (mvPolyAux_25 s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolyAux_25, map_mul] at hp ⊢; rw [hp]; simp

private lemma constantCoeffRingHomMem {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s)
    (h : DegreeCoeffCond m (mvPolyAux_25 s P') (mvPolyAux_25 s P)) : P' ∈ evalEqZero_4 s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (mvPolyAux_25 s P') = constantCoeff (mvPolyAux_25 s P) at h0
  rw [constantCoeffEqAeval, constantCoeffEqAeval] at h0
  simp only [evalEqZero_4, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma degreeLtM {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ addSubmonoidIffCoeff r m) :
    μ.degree < m := by
  simp only [addSubmonoidIffCoeff, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma degreeBoundAux (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma valueNonneg_11Local54816 : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma unfoldFinrankLeLocal54816 : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_11Local54816 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma logBound_131 : Real.log (finrankExp F) ≤ logAux_4 F := by
  unfold logAux_4
  have hc := unfoldFinrankLeLocal54816 F
  have := Real.log_le_log (by linarith) (by linarith : finrankExp F ≤ 3 * finrankExp F)
  linarith [valueNonneg_11Local54816 F]

variable (F) in
private lemma valueNonneg_71 : 0 ≤ logAux_4 F := by
  have := Real.log_nonneg (by linarith [unfoldFinrankLeLocal54816 F] : (1 : ℝ) ≤ finrankExp F)
  linarith [logBound_131 F]

variable (F) in
private lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma indicatorEqBound : (2 : ℝ) ≤ indicator2 F := by
  unfold indicator2
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma powLeExp_24 (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma expBd15 {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end PairComm

/-- 分情况证明条件 ArithAllDegreesFormCond_39。 -/
theorem hcondHlift : ArithAllDegreesFormCond_39 := by
  intro hcondImpl hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ hTotalDegreeLeS hMvPoly_4 hcondHlift_2
  obtain ⟨hValueNonneg_25, hMulBound_27, hSize_7⟩ := hs.size
  have hValueNonnegEq_8 := valueNonneg_71 F
  have hbl := logNonneg_12 F
  have torsionPoints := indicatorEqBound F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have hDegree : (r : ℝ) ≤ Λ := by linarith
  have hLogEq_181 : logAux_4 F ≤ Λ := by linarith
  have hByEq_30 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 hValueNonneg_25
    linarith
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have hL0Aux : 0 ≤ Λ + indicator2 F := by linarith
  have hH0 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) := mul_nonneg (by positivity) hL0Aux
  have hE0 : (0 : ℝ) ≤ m ^ 5 * logAux_4 F + 40 * m ^ 4 * (r + indicator2 F) * (r + 1) ^ m :=
    (add_nonneg) (mul_nonneg (by positivity) hValueNonnegEq_8) (by positivity)
  have honeA : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  -- 按条件 hm 是否成立分支。
  by_cases hm : m < 2
  · have hPowEqSubring : addSubmonoidIffCoeff r m = ∅ := by
      unfold addSubmonoidIffCoeff
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hPowEqSubring]
      simp
    · rw [honeA]
      exact Real.one_le_exp hH0
    · simp [hPowEqSubring]
    · simp [hPowEqSubring]
    · rw [hPowEqSubring, Finset.sum_empty]
      exact hE0
  have hm2Aux : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm2Aux
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (valueAux s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.matrixCard.lift x
    exact ⟨c, hc⟩
  have hValueNonneg_24 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have hHcondEq := hcondImpl F r m s δ hsurj hMvPoly_4
  have formHeightAux_12 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * logAux_4 F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (logAux_4 F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) hTotalDegreeLeS _
      _ = Real.exp (m ^ 3 * logAux_4 F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hMatrixEqLeTrans_4 := unfoldFinrankLeLocal54816 F
  have hLeadingCoeffEq_3 := logBound_131 F
  have hLogEqLogNonneg_99 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  obtain ⟨β, hAddEq_9⟩ : ∃ β : ℝ, β = Real.log (finrankExp F) + m ^ 3 * logAux_4 F := ⟨_, rfl⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have hPowEqMulNonneg_14 : 0 ≤ (m : ℝ) ^ 3 * logAux_4 F := mul_nonneg (by positivity) hValueNonnegEq_8
  have filter54 : 0 ≤ β := by rw [hAddEq_9]; linarith
  have hSubringMembership_2 : β ≤ A := by
    rw [hAEqAdd]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have hA0Aux : 0 ≤ A := by linarith
  have hMulMembership_2 : finrankExp F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [hAddEq_9, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left formHeightAux_12 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A hm2Aux h12 hValueNonneg_24 hHcondEq hcondHlift_2 hMulMembership_2 hSubringMembership_2
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.hTotalDegreeLtM i).1
  have hsh := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 hValueNonneg_25 filter54 hAEqAdd.ge hΦ hValueNonneg_24 hHcondEq hMulMembership_2
  obtain ⟨⟨rank, hInjectiveEq_26, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have mvPowerSeriesConstantCoeff_4 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + indicator2 F) ≤ (m : ℝ) ^ 5 * (Λ + indicator2 F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) hL0Aux
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + indicator2 F) := by
    have p1 : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left hLogEq_181 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left hDegree (by positivity)
    have primrecGtPair : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 hValueNonneg_23
    have primrecGt : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left hValueNonneg_23 (one_le_pow₀ hM1)
    have baseA : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have powBoundAux_23 : 0 ≤ (m : ℝ) ^ 3 * indicator2 F := by positivity
    rw [hAEqAdd, hAddEq_9]
    linarith
  have hPowEqPowLePowRight_18 : 500 * (m : ℝ) ^ 5 * (Λ + indicator2 F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) hL0Aux
  have hIndicatorEqEqBy_3 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + indicator2 F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have hAevalDistinct : (m : ℝ) ^ 3 * (r + indicator2 F) ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + indicator2 F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, hInjectiveEq_26, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨hValueNonneg_24, formHeightAux_12.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [honeA]; exact Real.one_le_exp hH0⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degreeLtM hμ).le
    have ha1Aux : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundAux μ i₁
    have ha2Aux : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundAux μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ≤
          (m : ℝ) ^ 3 * logAux_4 F := by
      split_ifs
      · exact ⟨hPowEqMulNonneg_14, le_rfl⟩
      · exact ⟨le_rfl, hPowEqMulNonneg_14⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul hByEq_30 hD (Nat.cast_nonneg _) hValueNonneg_23
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
    have e3A : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha2Aux.trans hD) hA0Aux
    have e4 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Aux
    have e5 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha1Aux.trans hD) hA0Aux
    have e6 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Aux
    have e7A : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + indicator2 F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have e8 : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have intermediateFieldIndepConditionMap : (m : ℝ) * 2 ≤ m * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have subNeZero : Λ * m ≤ m * (Λ + indicator2 F) := by
      have : 0 ≤ (m : ℝ) * indicator2 F := by positivity
      linarith
    have e11 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + indicator2 F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have hdegAux := degreeLtM hμ
    obtain ⟨P, hMvPolyEq_21, hCoeffEq_15, hAevalAevalEq_3, hPle⟩ := hsh μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) := by
      split_ifs
      · exact formHeightAux_12
      · simp
    obtain ⟨P', hFoldrCoeffEq, hValEqBy_10⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P hPle
    refine ⟨P', constantCoeffRingHomMem (by omega) hMvPolyEq_21 hFoldrCoeffEq, ?_, ?_, ?_⟩
    · rw [aevalAux_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffEq μ hdegAux]
      exact hCoeffEq_15
    · intro ν hν hlt
      rw [aevalAux_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffEq ν (degreeLtM hν)]
      refine hAevalAevalEq_3 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨hValEqBy_10.1, fun ν => (hValEqBy_10.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + indicator2 F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + indicator2 F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (powLeExp_24 m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hOneBd24 : 30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + indicator2 F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have hOneBound_31 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + indicator2 F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + indicator2 F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + indicator2 F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F)) :=
          (add_le_add) (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (expBd15 hOneBd24 hOneBound_31)
  · have htermA : ∀ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl htermA, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) ≤
        ∑ μ ∈ addSubmonoidIffCoeff r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ≤
        ∑ μ ∈ (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * logAux_4 F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) hPowEqMulNonneg_14
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hUnivEqHcard : ((addSubmonoidIffCoeff r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have hFilterEqBy_6 : (((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + indicator2 F := by linarith
    have k1A := mul_le_mul_of_nonneg_right hUnivEqHcard
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m))
    have k2A : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) ≤
        40 * m ^ 4 * (r + indicator2 F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + indicator2 F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have f3A : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2A (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have k4 := mul_le_mul_of_nonneg_right hFilterEqBy_6
      (mul_nonneg (by positivity) hPowEqMulNonneg_14 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * logAux_4 F))
    linarith

end Arithmetic.AllDegreesForm
end
end
