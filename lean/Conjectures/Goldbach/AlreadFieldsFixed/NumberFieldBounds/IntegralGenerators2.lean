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

/- P.M13919 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem houseEq_3 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem houseBound_4 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← houseEq_3 z]
  exact house_add_le x (-z)

private theorem arithmeticAllDegreesFormMap : TraceHouseCond (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem addMulMapAddMap {x z : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem subMulMapSubMap {x z : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem arithmeticAllDegreesFormMap_2 {x : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    TraceHouseCond (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def idealAux_31 (y : F) : Ideal (𝓞 F) :=
  { carrier := {t | TraceHouseCond (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  , add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      push_cast
      rw [add_mul]
      exact addMulMapAddMap ha hb
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      push_cast
      rw [zero_mul]
      exact arithmeticAllDegreesFormMap
    smul_mem' := by
      intro c t ht
      simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
      push_cast
      rw [mul_assoc]
      exact arithmeticAllDegreesFormMap_2 ht c }

/-- 用反证法证明条件 ArithAllDegreesFormCond_75。 -/
theorem houseAux : ArithAllDegreesFormCond_75 := by
  intro hlowAux F _ _ g R ε hR hε hValueNonneg_84
  -- 按条件 hex 是否成立分支。
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ specCommRingCat_9, TraceHouseCond (id : 𝓞 F → 𝓞 F) specCommRingCat_9 ∧ house ((s₀ : F) * g - specCommRingCat_9) ≤ ε
  · obtain ⟨s₀, hs₀, hHouse_17, specCommRingCat_9, hValueNonneg_4, hHouse_26⟩ := hex
    have hHouse_5 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨specCommRingCat_9 / s₀, idealAux_31 (specCommRingCat_9 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ idealAux_31 (specCommRingCat_9 / (s₀ : F)) := by
        change TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (specCommRingCat_9 / s₀))
        rwa [mul_div_cancel₀ _ hHouse_5]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s hSMemR ⟨η, hη, hAddLeOne⟩
      have hkeyAux : (s : F) * specCommRingCat_9 = (s₀ : F) * η := by
        by_contra hNeA
        have hd : TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * specCommRingCat_9 - (s₀ : F) * η) :=
          subMulMapSubMap (arithmeticAllDegreesFormMap_2 hValueNonneg_4 s) (arithmeticAllDegreesFormMap_2 hη s₀)
        have hrw : (s : F) * specCommRingCat_9 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - specCommRingCat_9) := by ring
        have finsuppSingle_53 : house ((s : F) * specCommRingCat_9 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - specCommRingCat_9)) := houseBound_4 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - specCommRingCat_9) :=
                (add_le_add) (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                (add_le_add) (mul_le_mul hHouse_17 hAddLeOne (house_nonneg _) hR)
                  (mul_le_mul hSMemR hHouse_26 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have hbig := hlowAux F _ hd (sub_ne_zero.mpr hNeA)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (specCommRingCat_9 / s₀) = η := by
        rw [mul_div_assoc', hkeyAux, mul_div_cancel_left₀ _ hHouse_5]
      refine ⟨?_, ?_⟩
      · change TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * (specCommRingCat_9 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact hAddLeOne
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact arithmeticAllDegreesFormMap
    · rintro s hSMemR ⟨η, hη, hAddLeOne⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, hSMemR, η, hη, hAddLeOne⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module nonZeroDivisors

private lemma xMemFractionalIdeal_2 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := FractionalIdeal.mem_one_iff _ |>.mp ha
  obtain ⟨m, hm⟩ := hx b
  exact ⟨m, by simpa [Algebra.traceForm_apply] using hm.symm⟩

/-- 利用单调性证明判别式的比较关系。 -/
private lemma oneLeNorm_10 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) (hx0 : x ≠ 0) :
    1 ≤ |Algebra.norm ℚ x| * ((discr F).natAbs : ℚ) := by
  set 𝔡 := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have hFractionalIdealDistinct_2 : 𝔡 ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hD : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 𝔡⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x *
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [hD, ← mul_inv_cancel₀ hFractionalIdealDistinct_2]
    gcongr
    exact FractionalIdeal.spanSingleton_le_iff_mem.mpr (xMemFractionalIdeal_2 hx)
  obtain ⟨J, hJA⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hJ0Aux : J ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, eq_comm, mul_eq_zero,
      FractionalIdeal.spanSingleton_eq_zero_iff, FractionalIdeal.coeIdeal_eq_zero] at hJA
    exact hJA.elim hx0 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  have hnorm := congrArg FractionalIdeal.absNorm hJA
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)] at hnorm
  rw [← hnorm]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0Aux⟩)

private lemma normHouse {F : Type} [Field F] [NumberField F] (x : F) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have h := norm_norm_le_norm_mul_house_pow x σ
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  calc ‖Algebra.norm ℚ x‖ ≤ ‖σ x‖ * house x ^ (finrank ℚ F - 1) := h
    _ ≤ house x * house x ^ (finrank ℚ F - 1) := by
        gcongr
        · exact pow_nonneg (house_nonneg x) _
        · exact norm_embedding_le_house x σ
    _ = house x ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

/-- 逐步推得条件 NumFieldExpCond_7。 -/
theorem finrankFinrankPos_8 : NumFieldExpCond_7 := by
  intro F _ _ x hx hx0
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| * |(discr F : ℝ)| := by
    have := oneLeNorm_10 hx hx0
    rw [Nat.cast_natAbs] at this
    exact_mod_cast this
  have hpowA : |(discr F : ℝ)|⁻¹ ≤ house x ^ finrank ℚ F :=
    ((inv_le_iff_one_le_mul₀ hD).mpr h1).trans (normHouse x)
  have hh : 0 < house x := by
    rcases (house_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow finrank_pos.ne'] at hpowA
      exact absurd hpowA (not_le.mpr (inv_pos.mpr hD))
  have diffExp := Real.log_le_log (inv_pos.mpr hD) hpowA
  rw [Real.log_inv, Real.log_pow] at diffExp
  rw [← Real.exp_log hh, Real.exp_le_exp, logRootDiscr, ← neg_div, div_le_iff₀ hd]
  linarith

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm

open Matrix Submodule
open scoped InnerProductSpace

private lemma withLpEqSum {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]

private lemma withLpMemSpan {N n : ℕ} (b : Fin n → Fin N → ℤ) (k : Fin N → ℤ)
    (hk : k ∈ span ℤ (Set.range b)) :
    WithLp.toLp 2 (fun j => (k j : ℝ)) ∈
      span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hk
  have h : WithLp.toLp 2 (fun j => (((∑ i, c i • b i) j : ℤ) : ℝ)) =
      ∑ i, c i • WithLp.toLp 2 (fun j => (b i j : ℝ)) := by
    ext j
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

/-- 逐步推得 y = 0。 -/
private lemma yEqZero_15 (hD : MatrixMulVecCond_2) (hR : MatrixCond_28)
    {d N n : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) (b : Fin n → Fin N → ℤ)
    (hbMAux : ∀ i, M.mulVec (b i) = 0)
    (hKMemSpan : ∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ span ℤ (Set.range b))
    (finiteIndexAux_16 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      x ∈ span ℝ (Set.range fun i j => (b i j : ℝ)))
    (ε : ℝ)
    (H : ∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) →
      ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0)
    (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ span ℝ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))))
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ)))) y)
    (finsuppSingle_53 : ‖y‖ < ε) : y = 0 := by
  have hint : ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m := by
    intro k hk
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (withLpMemSpan b k (hKMemSpan k hk))
    exact ⟨m, by rw [← hm, withLpEqSum]⟩
  obtain ⟨ξ, hξ⟩ := hD d N M (fun j => y j) hint
  have hb : ∀ i, ∑ j, ((ξ j : ℝ) - y j) * (b i j : ℝ) = 0 := by
    intro i
    have h := hξ (b i) (hbMAux i)
    simp only [sub_mul, Finset.sum_sub_distrib, h]
    push_cast
    ring
  have hYEq_2 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      ∑ j, ((ξ j : ℝ) - y j) * x j = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (finiteIndexAux_16 x hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (t i * ·) (hb i)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c, hc⟩ := hR d N M _ hYEq_2
  have hValueNeZero_17 := H ξ c fun j => by
    rw [← hc j, sub_sub_cancel]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j)).trans finsuppSingle_53.le
  have hyb : ∀ i, ⟪y, WithLp.toLp 2 (fun j => (b i j : ℝ))⟫_ℝ = 0 := by
    intro i
    rw [withLpEqSum, hξ (b i) (hbMAux i)]
    have h := hValueNeZero_17 (b i) (hbMAux i)
    simp only [dotProduct] at h
    exact_mod_cast h
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have hyyAux : ⟪y, y⟫_ℝ = 0 := by
    nth_rewrite 2 [← hs]
    simp [inner_sum, inner_smul_right, hyb]
  exact inner_self_eq_zero.1 hyyAux

/-- 用反证法证明条件 MatrixCondCond_10。 -/
theorem euclideanSpaceWithLp : MatrixCondCond_10 := by
  intro hB hD hR d N M ε hε H x hx
  obtain ⟨n, b, hli, hbMAux, hKMemSpan, finiteIndexAux_16⟩ := hB d N M
  set cardFactorial_2 : Fin n → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))
    with hEMembership
  have hLinearIndependentEq_7 : LinearIndependent ℝ cardFactorial_2 :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have hρ : ∀ y ∈ span ℝ (Set.range cardFactorial_2), y ≠ 0 →
      ArithAllDegreesFormCond_5 (span ℤ (Set.range cardFactorial_2)) y → 1 ≤ (1 / ε) * ‖y‖ := by
    intro y hy hy0 hSpanGtWithLp
    rw [one_div, inv_mul_eq_div, one_le_div hε]
    by_contra hlt
    exact hy0 (yEqZero_15 hD hR M b hbMAux hKMemSpan finiteIndexAux_16 ε H y hy hSpanGtWithLp (not_le.1 hlt))
  have hmem : WithLp.toLp 2 x ∈ span ℝ (Set.range cardFactorial_2) := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℝ).1 (finiteIndexAux_16 x hx)
    refine (mem_span_range_iff_exists_fun ℝ).2 ⟨t, ?_⟩
    rw [← ht]
    ext j
    simp [hEMembership, Finset.sum_apply]
  obtain ⟨u, hu, hxu⟩ := spanLeMul cardFactorial_2 hLinearIndependentEq_7 (1 / ε) hρ _ hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu
  have hnN : n ≤ N := by simpa using hLinearIndependentEq_7.fintype_card_le_finrank
  refine ⟨∑ i, c i • b i, ?_, fun j => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, hbMAux i, smul_zero]
  · have hj : x j - (((∑ i, c i • b i) j : ℤ) : ℝ) = (WithLp.toLp 2 x - u) j := by
      rw [← hc]
      simp [hEMembership, Finset.sum_apply]
    have hsq : √(n : ℝ) ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.pow_le_pow_left hnN 2 |>.trans' (Nat.le_self_pow two_ne_zero n)
    have hWithLp : (n : ℝ) ≤ N := by exact_mod_cast hnN
    rw [hj]
    calc |(WithLp.toLp 2 x - u) j| = ‖(WithLp.toLp 2 x - u) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp 2 x - u‖ := PiLp.norm_apply_le _ j
      _ ≤ n * √n * (1 / ε) / 2 := hxu
      _ ≤ N * N * (1 / ε) / 2 := by gcongr
      _ ≤ (N : ℝ) ^ 2 / ε := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / ε := by positivity
        rw [show (N : ℝ) * N * (1 / ε) / 2 = (N : ℝ) ^ 2 / ε / 2 by ring]
        linarith

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm

open Matrix

/-- 构造满足和式条件的 r。 -/
theorem sumEq_89 {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) :
    ∃ (r : ℕ) (w : Fin r → Fin N → ℤ) (ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)),
      LinearIndependent ℝ (fun l i => ((M.mulVec (w l)) i : ℝ)) ∧
      (∀ z, M.mulVec (ρ z) = 0) ∧ (∀ k, M.mulVec k = 0 → ρ k = k) ∧
      ∀ z, ∃ a : Fin r → ℤ, z = ρ z + ∑ l, a l • w l := by
  classical
  let f : (Fin N → ℤ) →ₗ[ℤ] (Fin d → ℤ) := M.mulVecLin
  obtain ⟨r, U⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) (LinearMap.range f)
  choose w hw using fun l => LinearMap.mem_range.1 (U l).2
  let ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ) := LinearMap.id -
    Fintype.linearCombination ℤ w ∘ₗ U.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hρ : ∀ z, ρ z = z - ∑ l, U.equivFun (f.rangeRestrict z) l • w l := by
    intro z
    simp only [ρ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Fintype.linearCombination_apply]
  refine ⟨r, w, ρ, ?_, fun z => ?_, fun k hk => ?_, fun z => ⟨_, (sub_add_cancel z _).symm.trans
    (congrArg (· + _) (hρ z).symm)⟩⟩
  · have hU : LinearIndependent ℤ (fun l => ((U l : LinearMap.range f) : Fin d → ℤ)) :=
      U.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hU
    convert h using 1
    funext l i
    simp [← hw l, f]
  · have h := U.sum_equivFun (f.rangeRestrict z)
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    change f (ρ z) = 0
    rw [hρ, map_sub, map_sum]
    simp only [map_zsmul, hw]
    rw [h']
    exact sub_self _
  · have h0 : f.rangeRestrict k = 0 := Subtype.ext hk
    rw [hρ, h0]
    simp

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm

open Matrix

/-- 逐点验证条件 MatrixLinearIndependentCond_5。 -/
theorem submodLinearMap : MatrixLinearIndependentCond_5 := by
  classical
  intro d N M
  obtain ⟨r, w, ρ, hwi, hasCompactSupportAux_7, -, hdec⟩ := sumEq_89 M
  let K : Submodule ℤ (Fin N → ℤ) := LinearMap.ker M.mulVecLin
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin N)) K
  set bv : Fin n → Fin N → ℤ := fun i => (B i : Fin N → ℤ) with hbv
  have hBK : ∀ i, M.mulVec (bv i) = 0 := fun i => LinearMap.mem_ker.1 (B i).2
  have hMulVecEq : ∀ k : Fin N → ℤ, M.mulVec k = 0 →
      ∃ c : Fin n → ℤ, ∑ i, c i • bv i = k := by
    intro k hk
    refine ⟨B.equivFun ⟨k, LinearMap.mem_ker.2 hk⟩, ?_⟩
    have h := congrArg Subtype.val (B.sum_equivFun ⟨k, LinearMap.mem_ker.2 hk⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  refine ⟨n, bv, ?_, hBK, fun k hk => ?_, fun x hx => ?_⟩
  · have hB : LinearIndependent ℤ bv :=
      B.linearIndependent.map' K.subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hB
    convert h using 1
    funext i j
    simp
  · obtain ⟨c, hc⟩ := hMulVecEq k hk
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, hc⟩
  · have hunit : ∀ j, ∃ (c : Fin n → ℤ) (a : Fin r → ℤ), ∀ m,
        (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) =
          ∑ i, (c i : ℝ) * (bv i m : ℝ) + ∑ l, (a l : ℝ) * (w l m : ℝ) := by
      intro j
      obtain ⟨a, ha⟩ := hdec (Pi.single j 1)
      obtain ⟨c, hc⟩ := hMulVecEq _ (hasCompactSupportAux_7 (Pi.single j 1))
      refine ⟨c, a, fun m => ?_⟩
      have h := congrFun ha m
      rw [← hc] at h
      rw [h]
      simp [Finset.sum_apply]
    choose c a hca using hunit
    set α : Fin n → ℝ := fun i => ∑ j, x j * c j i with hα
    set β : Fin r → ℝ := fun l => ∑ j, x j * a j l with hAddEq_9
    have hx' : ∀ m, x m = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
      intro m
      calc x m = ∑ j, x j * (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) := by
            simp [Pi.single_apply]
        _ = ∑ j, x j * (∑ i, (c j i : ℝ) * (bv i m : ℝ) + ∑ l, (a j l : ℝ) * (w l m : ℝ)) := by
            simp_rw [hca]
        _ = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
            simp only [hα, hAddEq_9, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> rw [Finset.sum_comm] <;>
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hβ : β = 0 := by
      have h0 : ∑ l, β l • (fun p => ((M.mulVec (w l)) p : ℝ)) = 0 := by
        funext p
        have hBLtP : ∀ i, ∑ m, (M p m : ℝ) * (bv i m : ℝ) = 0 := by
          intro i
          have h := congrFun (hBK i) p
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
          exact_mod_cast h
        have hxp := hx p
        simp_rw [hx', mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hxp
        rw [Finset.sum_comm] at hxp
        have h1 : ∑ i, ∑ m, (M p m : ℝ) * (α i * (bv i m : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← mul_zero (α i), ← hBLtP i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, zero_add, Finset.sum_comm] at hxp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
          dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        rw [← hxp]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      exact funext (Fintype.linearIndependent_iff.1 hwi β h0)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨α, ?_⟩
    funext m
    rw [hx' m, hβ]
    simp [Finset.sum_apply]

end Arithmetic.AllDegreesForm
end

/- P.M57072 -/
section
namespace Arithmetic.AllDegreesForm

/-- 将 code、inlDerivative 等组织成一组数据。 -/
structure CodeDenominatorFiniteCodeData : Prop where
  code : NumFieldIndicatorEq_2
  inlDerivative : NumFieldFinrankCond_59
  denominator : NumFieldLogCond_2
  finite : NumFieldHouseCond_2
  infinite : NumFieldFinrankCond_50
  kernel : MatrixMulVecCond
  matrixCard : ArithAllDegreesFormCond_26
  dualAux_3 : NumFieldHouseCond
  extend : NumFieldExpCond_4
  value : NumFieldValueCond
  generators : ArithAllDegreesFormCond_25
  mvPolyNorm : ArithAllDegreesFormCond_32
  conductor : NumFieldSurjectiveCond
  maximal : IdealMvPolyCond_19
  codeAux : ArithAllDegreesFormCond_22
  power : ArithAllDegreesFormCond_27
  symbol : ArithAllDegreesFormCond_31
  codeAux_2 : ArithAllDegreesFormCond_30
  suppIdeal : ArithAllDegreesFormCond_23
  code3 : NumFieldHouseCond_3
  normal : NumFieldMvPolyCond_44
  inverse : MvPolyMvPolyCond_2
  parameter : NumFieldMvPolyCond_38
  small : ArithAllDegreesFormCond_50
  monomial : MvPolyDegreeCond
  shift : ArithAllDegreesFormCond_47
  order : RankInjOnCond
  flag : ArithAllDegreesFormCond_39
  hkConstantCoeff : NumFieldFinProdFinEquivCond
  presentation : ArithAllDegreesFormCond_24
  data : ArithAllDegreesFormCond_20

theorem dualValue_2 (h : CodeDenominatorFiniteCodeData) : NumFieldIndicatorEq :=
  have mvPolyNorm := h.mvPolyNorm h.dualAux_3 h.value
  h.data (h.presentation (h.matrixCard h.code h.inlDerivative h.denominator h.finite h.infinite h.kernel)
      h.code h.extend) h.value
    mvPolyNorm h.code3
    (h.flag h.conductor
      (h.suppIdeal h.dualAux_3 (h.symbol h.dualAux_3 h.value (h.generators h.dualAux_3 h.value) mvPolyNorm
        (h.power (h.codeAux h.maximal))) (h.codeAux_2 h.dualAux_3))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.hkConstantCoeff

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

variable {F : Type} [Field F] [NumberField F]

private lemma valuePos_124 : 0 < finrankExp F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp
  exact mul_pos (mul_pos two_pos (pow_pos hd 2)) (Real.exp_pos _)

private lemma houseLeR_2 {x : F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w x ≤ R) : house x ≤ R := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hR).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma houseBound_30 (R : ℝ) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  refine ((Embeddings.finite_of_norm_le F ℂ R).preimage
    (RingOfIntegers.coe_injective.injOn)).subset fun x hx => ?_
  exact ⟨RingOfIntegers.isIntegral_coe x, fun φ => (norm_embedding_le_house _ φ).trans hx⟩

omit [NumberField F] in
private lemma normAtPlaceBound_2 (w : InfinitePlace F) (x y : mixedSpace F) :
    normAtPlace w y ≤ normAtPlace w x + normAtPlace w (x - y) := by
  rcases isReal_or_isComplex w with hw | hw
  · simp only [normAtPlace_apply_of_isReal hw, Prod.fst_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.1 ⟨w, hw⟩) (x.1 ⟨w, hw⟩ - y.1 ⟨w, hw⟩)
  · simp only [normAtPlace_apply_of_isComplex hw, Prod.snd_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.2 ⟨w, hw⟩) (x.2 ⟨w, hw⟩ - y.2 ⟨w, hw⟩)

omit [NumberField F] in
private lemma normAtPlaceStrictBound {ρ : ℝ≥0} {x : mixedSpace F}
    (hx : x ∈ convexBodyLT F fun _ => ρ) (w : InfinitePlace F) : normAtPlace w x < ρ := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    simpa using Set.mem_univ_pi.1 hx.1 ⟨w, hw⟩
  · rw [normAtPlace_apply_of_isComplex hw]
    simpa using Set.mem_univ_pi.1 hx.2 ⟨w, hw⟩

omit [NumberField F] in
private lemma convexBodyLTGt {ρ : ℝ≥0} {x : mixedSpace F}
    (h : ∀ w : InfinitePlace F, normAtPlace w x < ρ) : x ∈ convexBodyLT F fun _ => ρ := by
  refine ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.2]
    exact h w.1
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.2]
    exact h w.1

open scoped Classical in
private lemma volumeEqConvexBodyLTFactor_2 (ρ : ℝ≥0) :
    volume (convexBodyLT F fun _ => ρ) = convexBodyLTFactor F * (ρ : ℝ≥0∞) ^ finrank ℚ F := by
  rw [convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow]

/-- 给出 (R - finrankExp F) ^ finrank ℚ F 的上界。 -/
private lemma finrankLeHouse {R : ℝ} (hR : 2 * finrankExp F ≤ R) :
    (R - finrankExp F) ^ finrank ℚ F ≤
      ({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℝ) * (2 * finrankExp F) ^ finrank ℚ F := by
  classical
  have hμ : 0 < finrankExp F := valuePos_124
  have hfin := houseBound_30 (F := F) R
  set T := hfin.toFinset
  set a : ℝ≥0 := ⟨R - finrankExp F, by linarith⟩
  set b : ℝ≥0 := ⟨2 * finrankExp F, by linarith⟩
  have hcover : (convexBodyLT F fun _ => a) ⊆ ⋃ u ∈ T,
      (· + -mixedEmbedding F (u : F)) ⁻¹' convexBodyLT F fun _ => b := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
      (by simp) x
    obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
    simp only [mul_one] at hxu
    refine Set.mem_biUnion (x := v) ?_ ?_
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change house (v : F) ≤ R
      refine houseLeR_2 (by linarith) fun w => ?_
      have h1 := normAtPlaceBound_2 w x (mixedEmbedding F (algebraMap (𝓞 F) F v))
      have h2 : normAtPlace w x < R - finrankExp F := normAtPlaceStrictBound hx w
      rw [normAtPlace_apply] at h1
      have h3 := hxu w
      rw [RingOfIntegers.coe_eq_algebraMap]
      linarith
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine convexBodyLTGt fun w => ?_
      change normAtPlace w _ < 2 * finrankExp F
      rw [← RingOfIntegers.coe_eq_algebraMap] at hxu
      linarith [hxu w]
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_biUnion_finset_le T _)
  simp only [measure_preimage_add_right, volumeEqConvexBodyLTFactor_2, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [mul_left_comm] at hvol
  have hnn : convexBodyLTFactor F * a ^ finrank ℚ F ≤
      convexBodyLTFactor F * ((T.card : ℝ≥0) * b ^ finrank ℚ F) := by
    exact_mod_cast hvol
  have hc0 : 0 < convexBodyLTFactor F := pos_iff_ne_zero.2 (convexBodyLTFactor_ne_zero (K := F))
  have hle' := le_of_mul_le_mul_left hnn hc0
  have ha : (a : ℝ) = R - finrankExp F := rfl
  have hb : (b : ℝ) = 2 * finrankExp F := rfl
  rw [Set.ncard_eq_toFinset_card _ hfin, ← ha, ← hb]
  exact_mod_cast hle'

/-- 分情况证明条件 NumFieldFinrankExpCond。 -/
theorem valuePosKey : NumFieldFinrankExpCond := by
  intro F _ _ R hR
  have hμ : 0 < finrankExp F := valuePos_124
  by_cases h2 : 2 * finrankExp F ≤ R
  · have key := finrankLeHouse h2
    calc (R / (4 * finrankExp F)) ^ finrank ℚ F
        ≤ ((R - finrankExp F) / (2 * finrankExp F)) ^ finrank ℚ F := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (R - finrankExp F) ^ finrank ℚ F / (2 * finrankExp F) ^ finrank ℚ F := div_pow _ _ _
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          exact key
  · have h0 : (0 : 𝓞 F) ∈ {x : 𝓞 F | house (x : F) ≤ R} := by
      simpa [house] using hR
    have hn : 0 < {x : 𝓞 F | house (x : F) ≤ R}.ncard :=
      Set.ncard_pos (houseBound_30 R) |>.2 ⟨0, h0⟩
    calc (R / (4 * finrankExp F)) ^ finrank ℚ F ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ _ := by exact_mod_cast hn

theorem arithmeticAllDegreesForm_25 : NumFieldFinrankExpCond := valuePosKey

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module InfinitePlace

private def embeddingAux_4 {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : ℝ :=
  if (j : ℕ) = 0 then (w.embedding x).re else (w.embedding x).im

private lemma embeddingEq_4 {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x y : F) : embeddingAux_4 w j (x - y) = embeddingAux_4 w j x - embeddingAux_4 w j y := by
  unfold embeddingAux_4
  split_ifs <;> simp [map_sub]

private lemma embeddingBound {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : |embeddingAux_4 w j x| ≤ w x := by
  rw [← norm_embedding_eq]
  unfold embeddingAux_4
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private lemma mulStrictBound_8 {F : Type} [Field F]
    (w : InfinitePlace F) (x : F) (r : ℝ) (hr : 0 < r) (h : ∀ j, |embeddingAux_4 w j x| < r) :
    w x < 2 * r := by
  have hreImpl : |(w.embedding x).re| < r := by
    simpa [embeddingAux_4] using h ⟨0, mult_pos⟩
  have himAux : |(w.embedding x).im| < r := by
    by_cases hw : w.IsReal
    · rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, abs_zero]
      exact hr
    · have h1 : 1 < w.mult := by simp [mult, hw]
      simpa [embeddingAux_4] using h ⟨1, h1⟩
  rw [← norm_embedding_eq]
  linarith [Complex.norm_le_abs_re_add_abs_im (w.embedding x)]

private lemma fractionalIdealLeInfinitePlace {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    {x : 𝓞 F} (hx : x ∈ I) (h0 : x ≠ 0) :
    (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hx
  have hNeA : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact h0
  have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hNeA) (Ideal.absNorm_dvd_absNorm_of_le hle)
  rw [Ideal.absNorm_span_singleton] at hle'
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
  calc (Ideal.absNorm I : ℝ) ≤ ((Algebra.norm ℤ x).natAbs : ℝ) := by exact_mod_cast hle'
    _ = _ := by rw [Nat.cast_natAbs]; push_cast; rfl

private lemma subLtOne_3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

/-- 用反证法证明条件 NumFieldIdealCond_7。 -/
theorem infinitePlaceMult_9 : NumFieldIdealCond_7 := by
  intro F _ _ I ρ hI hρ
  classical
  set S := {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} with hS
  set P := ∏ w, ρ w ^ w.mult with hPdef
  set N : ℝ := (Ideal.absNorm I : ℝ) with hXEq_2
  have hd : 0 < finrank ℚ F := finrank_pos
  -- 按条件 h0 是否成立分支。
  by_cases h0 : ∃ w, ρ w = 0
  · obtain ⟨finsuppStrictBd, hw0⟩ := h0
    have hsub : S ⊆ {0} := by
      intro s hs
      have h1 := hs.2 finsuppStrictBd
      rw [hw0] at h1
      by_contra hNeA
      have hne' : (s : F) ≠ 0 := by exact_mod_cast hNeA
      exact absurd (pos_iff.2 hne') (not_lt.2 h1)
    have h1 : S.ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (Set.ncard_singleton 0).le
    calc (S.ncard : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := by
        have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ => pow_nonneg (hρ w) _
        exact one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg hP0 (Nat.cast_nonneg _)) _)))
  push Not at h0
  have hDominantModulusEqLtOfLeOfNe : ∀ w, 0 < ρ w := fun w => lt_of_le_of_ne (hρ w) (h0 w).symm
  have hP : 0 < P := Finset.prod_pos fun w _ => pow_pos (hDominantModulusEqLtOfLeOfNe w) _
  have hN : 0 < N :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
  set μ := (N / P) ^ ((finrank ℚ F : ℝ)⁻¹) with fractionalIdeal_5
  have hμ : 0 < μ := Real.rpow_pos_of_pos (div_pos hN hP) _
  have hFinrankEqRpowInvNatCastPow : μ ^ finrank ℚ F = N / P := Real.rpow_inv_natCast_pow (div_pos hN hP).le hd.ne'
  set t := μ / 2 with htdef
  have ht : 0 < t := by positivity
  set K := ⌊2 / t⌋₊ with hLog4
  let idx : 𝓞 F → (w : InfinitePlace F) → Fin w.mult → Fin (K + 1) := fun s w j =>
    ⟨min ⌊(embeddingAux_4 w j (s : F) + ρ w) / (t * ρ w)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hnn : ∀ s ∈ S, ∀ w j, 0 ≤ (embeddingAux_4 w j (s : F) + ρ w) / (t * ρ w) := by
    intro s hs w j
    have h1 := (embeddingBound w j (s : F)).trans (hs.2 w)
    have h2 := neg_abs_le (embeddingAux_4 w j (s : F))
    have := mul_pos ht (hDominantModulusEqLtOfLeOfNe w)
    apply div_nonneg _ this.le
    linarith
  have hidx : ∀ s ∈ S, ∀ w j, ⌊(embeddingAux_4 w j (s : F) + ρ w) / (t * ρ w)⌋₊ ≤ K := by
    intro s hs w j
    apply Nat.floor_le_floor
    have h1 := (le_abs_self _).trans ((embeddingBound w j (s : F)).trans (hs.2 w))
    have h2 := hDominantModulusEqLtOfLeOfNe w
    rw [div_le_div_iff₀ (mul_pos ht h2) ht]
    nlinarith
  have hinj : Set.InjOn idx S := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hNeA
    have hx : s₁ - s₂ ≠ 0 := sub_ne_zero.2 hNeA
    have hmem : s₁ - s₂ ∈ I := I.sub_mem hs₁.1 hs₂.1
    have aevalAux_80 : ∀ w, w ((s₁ - s₂ : 𝓞 F) : F) < μ * ρ w := by
      intro w
      have hr : 0 < t * ρ w := mul_pos ht (hDominantModulusEqLtOfLeOfNe w)
      have := mulStrictBound_8 w ((s₁ - s₂ : 𝓞 F) : F) (t * ρ w) hr (fun j => by
        have hj := congrArg Fin.val (congrFun (congrFun heq w) j)
        simp only [idx, min_eq_left (hidx s₁ hs₁ w j), min_eq_left (hidx s₂ hs₂ w j)] at hj
        have h1 := subLtOne_3 (hnn s₁ hs₁ w j) (hnn s₂ hs₂ w j) hj
        rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hr,
          div_lt_one hr] at h1
        push_cast
        rwa [embeddingEq_4])
      have h2 : 2 * (t * ρ w) = μ * ρ w := by rw [htdef]; ring
      linarith
    have hlt : ∏ w : InfinitePlace F, w ((s₁ - s₂ : 𝓞 F) : F) ^ w.mult <
        ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult :=
      Finset.prod_lt_prod_of_nonempty₀
        (fun w _ => pow_pos (pos_iff.2 (by exact_mod_cast hx)) _)
        (fun w _ => pow_lt_pow_left₀ (aevalAux_80 w) (apply_nonneg _ _) mult_ne_zero)
        Finset.univ_nonempty
    have hInfinitePlaceEq_9 : ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult = N := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hFinrankEqRpowInvNatCastPow, ← hPdef]
      field_simp
    linarith [fractionalIdealLeInfinitePlace hmem hx]
  have hcard : S.ncard ≤ (K + 1) ^ finrank ℚ F := by
    calc S.ncard ≤ (Set.univ : Set ((w : InfinitePlace F) → Fin w.mult → Fin (K + 1))).ncard :=
          Set.ncard_le_ncard_of_injOn idx (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
      _ = (K + 1) ^ finrank ℚ F := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hK : (K : ℝ) ≤ 4 * (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) := by
    have h1 : (K : ℝ) ≤ 2 / t := Nat.floor_le (by positivity)
    have h2 : (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) = μ⁻¹ := by
      rw [← inv_div, Real.inv_rpow (div_pos hN hP).le]
    rw [h2]
    calc (K : ℝ) ≤ 2 / t := h1
      _ = 4 * μ⁻¹ := by rw [htdef]; field_simp; ring
  calc (S.ncard : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ finrank ℚ F := by exact_mod_cast hcard
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith

theorem arithmeticAllDegreesForm_20 : NumFieldIdealCond_7 := infinitePlaceMult_9

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem houseBound_26 (B : ℝ) : {s : 𝓞 F | house (s : F) ≤ B}.Finite := by
  refine ((NumberField.Embeddings.finite_of_norm_le F ℂ B).preimage
    (fun _ _ _ _ h => RingOfIntegers.coe_injective h)).subset fun s hs => ?_
  exact ⟨s.isIntegral_coe, fun φ => (norm_embedding_le_house _ φ).trans hs⟩

private theorem numberFieldBound (x y : F) : house (x - y) ≤ house x + house y := by
  rw [sub_eq_add_neg]
  refine (house_add_le _ _).trans (le_of_eq ?_)
  simp only [house, map_neg, norm_neg]

private theorem subMulMapSubMapLocal57072 {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

/-- 分情况证明条件 NumFieldHouseCond_4。 -/
theorem houseKey : NumFieldHouseCond_4 := by
  intro F _ _ ι b T g R ε hT
  classical
  set L := {s : 𝓞 F | house (s : F) ≤ R ∧ HouseFinrankCond b ((s : F) * g) ε} with hL
  set M := {s : 𝓞 F | house (s : F) ≤ 2 * R ∧
    ∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε} with hM
  have key : ∀ s : 𝓞 F, ∃ p : F × F, s ∈ L → TraceHouseCond b p.1 ∧ house ((s : F) * g - p.1) ≤ ε ∧
      p.2 ∈ T ∧ TraceHouseCond (id : 𝓞 F → 𝓞 F) (p.1 - p.2) := by
    intro s
    by_cases hs : s ∈ L
    · obtain ⟨l, hl, hle⟩ := hs.2
      obtain ⟨t, ht, hlt⟩ := hT l hl
      exact ⟨(l, t), fun _ => ⟨hl, hle, ht, hlt⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hs⟩
  choose P hP using key
  let rep : F → 𝓞 F := fun t => Classical.epsilon fun s => s ∈ L ∧ (P s).2 = t
  have hrep : ∀ s ∈ L, rep (P s).2 ∈ L ∧ (P (rep (P s).2)).2 = (P s).2 := fun s hs =>
    Classical.epsilon_spec (p := fun s' => s' ∈ L ∧ (P s').2 = (P s).2) ⟨s, hs, rfl⟩
  have hmaps : ∀ s ∈ L, ((P s).2, s - rep (P s).2) ∈ (T : Set F) ×ˢ M := by
    intro s hs
    obtain ⟨h0, h0t⟩ := hrep s hs
    obtain ⟨hl, hle, ht, hlt⟩ := hP s hs
    obtain ⟨hAlgNeZero, hle0, ht0Aux, hlt0⟩ := hP _ h0
    refine ⟨ht, ?_, (P s).1 - (P (rep (P s).2)).1, ?_, ?_⟩
    · have h1 := hs.1
      have h2 := h0.1
      push_cast
      exact (numberFieldBound _ _).trans (by linarith)
    · convert subMulMapSubMapLocal57072 hlt hlt0 using 1
      rw [h0t]
      ring
    · have e : ((s - rep (P s).2 : 𝓞 F) : F) * g - ((P s).1 - (P (rep (P s).2)).1) =
          ((s : F) * g - (P s).1) - ((rep (P s).2 : F) * g - (P (rep (P s).2)).1) := by
        push_cast
        ring
      rw [e]
      exact (numberFieldBound _ _).trans (by linarith)
  have hinj : Set.InjOn (fun s => ((P s).2, s - rep (P s).2)) L := by
    intro s _ s' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact sub_left_injective h2
  have hfin : ((T : Set F) ×ˢ M).Finite :=
    T.finite_toSet.prod ((houseBound_26 (2 * R)).subset fun s hs => hs.1)
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin
  rw [Set.ncard_prod, Set.ncard_coe_finset] at hle
  exact_mod_cast hle

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm

open Matrix

/-- 分情况证明条件 MatrixMulVecCond_2。 -/
theorem singleHk : MatrixMulVecCond_2 := by
  classical
  intro d N M y hy
  obtain ⟨r, w, ρ, -, hasCompactSupportAux_7, hSumEq_91, -⟩ := sumEq_89 M
  let e : Fin N → Fin N → ℤ := fun j => ρ (Pi.single j 1)
  have hint : ∀ j, ∃ m : ℤ, ∑ i, y i * (e j i : ℝ) = m := fun j => hy _ (hasCompactSupportAux_7 _)
  choose m hm using hint
  refine ⟨m, fun k hk => ?_⟩
  have hk' : k = ∑ j, k j • e j := by
    have h : ρ k = ∑ j, k j • e j := by
      conv_lhs => rw [← Finset.univ_sum_single k]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Pi.single j (k j) = k j • (Pi.single j 1 : Fin N → ℤ) by
        ext i; by_cases h : i = j <;> simp [h], map_zsmul]
    exact (hSumEq_91 k hk).symm.trans h
  have hki : ∀ i, (k i : ℝ) = ∑ j, (k j : ℝ) * (e j i : ℝ) := by
    intro i
    have h := congrFun hk' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact_mod_cast h
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ i, y i * (k i : ℝ) = ∑ i, y i * ∑ j, (k j : ℝ) * (e j i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [← hki i]
    _ = ∑ j, (k j : ℝ) * ∑ i, y i * (e j i : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, ((m j * k j : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hm j]
        push_cast
        ring

end Arithmetic.AllDegreesForm
end

/- P.M15500 -/
section
namespace Arithmetic.AllDegreesForm

open Matrix

/-- 利用外延性证明条件 MatrixCond_28。 -/
theorem matrixCast_9 : MatrixCond_28 := by
  classical
  intro d N M z hz
  let A : Matrix (Fin d) (Fin N) ℝ := M.map (Int.cast)
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) := A.mulVecLin
  let φ : Module.Dual ℝ (Fin N → ℝ) := ∑ j, z j • LinearMap.proj j
  have sumSubtypeAddSumSubtype_2 : ∀ x, φ x = ∑ j, z j * x j := by
    intro x
    simp [φ]
  have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [sumSubtypeAddSumSubtype_2]
    refine hz x fun i => ?_
    have h := congrFun (LinearMap.mem_ker.1 hx) i
    simpa [f, A, Matrix.mulVec, dotProduct] using h
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun i => ψ (Pi.single i 1), fun j => ?_⟩
  have h := LinearMap.congr_fun hψ (Pi.single j 1)
  have h1 : φ (Pi.single j 1) = z j := by
    rw [sumSubtypeAddSumSubtype_2]
    simp [Pi.single_apply]
  have h2 : f (Pi.single j 1) = ∑ i, (M i j : ℝ) • (Pi.single i 1 : Fin d → ℝ) := by
    ext i
    simp [f, A, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [← h1, ← h, LinearMap.dualMap_apply, h2, map_sum]
  simp [mul_comm]

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm

theorem singleHkMatrixCast : MatrixMulVecCond :=
  euclideanSpaceWithLp submodLinearMap singleHk
    matrixCast_9

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma aevalEq_88 {r : ℕ} (s : Fin r → 𝓞 F) (a b : Finset (Fin r) → ℤ) :
    valueAux s (a - b) = valueAux s a - valueAux s b := by
  simp only [valueAux, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma phaseEqProd {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]

private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private def polynomialMvPoly_43 {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (c : Finset (Fin r) → ℤ) :
    Finset (Fin r') → ℤ :=
  fun L => ∑ J, ∑ K ∈ J.powerset, if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0

omit [NumberField F] in
/-- 求出 valueAux s' (polynomialMvPoly_43 e v c) 的等价表达式。 -/
private lemma valueEq_22 {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (hs : ∀ i, s' (e i) = s i + v i) (c : Finset (Fin r) → ℤ) :
    valueAux s' (polynomialMvPoly_43 e v c) = valueAux s c := by
  have key : ∀ J : Finset (Fin r), ∏ i ∈ J, s i =
      ∑ K ∈ J.powerset, (∏ i ∈ K, s' (e i)) * ∏ i ∈ J \ K, ((-v i : ℤ) : 𝓞 F) := by
    intro J
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs]
    push_cast
    ring
  simp only [valueAux, phaseEqProd, polynomialMvPoly_43, key, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [apply_ite (Int.cast : ℤ → 𝓞 F), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.prod_map]
  push_cast
  ring

/-- 给出 |(polynomialMvPoly_43 e v c L : ℝ)| 的上界。 -/
private lemma expAbsNonneg {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ)
    (c : Finset (Fin r) → ℤ) (ℓ M : ℝ) (hℓ : 0 ≤ ℓ) (hvAux : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ)
    (hc : ∀ J, |(c J : ℝ)| ≤ M) (L : Finset (Fin r')) :
    |(polynomialMvPoly_43 e v c L : ℝ)| ≤ 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc ∅)
  have htermA : ∀ J K, |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      M * Real.exp (ℓ * r) := by
    intro J K
    split_ifs
    · push_cast
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (hc J) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
      calc ∏ i ∈ J \ K, |-(v i : ℝ)| ≤ ∏ _i ∈ J \ K, Real.exp ℓ :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_neg]; exact hvAux i
        _ = Real.exp ℓ ^ (J \ K).card := Finset.prod_const _
        _ ≤ Real.exp ℓ ^ r := by
            refine pow_le_pow_right₀ (Real.one_le_exp hℓ) ?_
            simpa using Finset.card_le_univ (J \ K)
        _ = Real.exp (ℓ * r) := by rw [← Real.exp_nat_mul, mul_comm]
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hinner : ∀ J : Finset (Fin r), ∑ K ∈ J.powerset,
      |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      2 ^ r * (M * Real.exp (ℓ * r)) := by
    intro J
    refine (Finset.sum_le_card_nsmul _ _ _ fun K _ => htermA J K).trans ?_
    rw [Finset.card_powerset, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (Real.exp_pos _).le)
    exact pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
  unfold polynomialMvPoly_43
  push_cast
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ J, |∑ K ∈ J.powerset,
        ((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| := by
        push_cast
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Finset (Fin r), 2 ^ r * (M * Real.exp (ℓ * r)) :=
        Finset.sum_le_sum fun J _ => (Finset.abs_sum_le_sum_abs _ _).trans (hinner J)
    _ = 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- 选取 c 使 valueAux s' c = x。 -/
private lemma valEqExp {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (Λ ℓ : ℝ) (hEval6 : NumFieldLiftValueHouseData s Λ) (hs : ∀ i, s' (e i) = s i + v i)
    (hℓ : 1 ≤ ℓ) (hΛ : ℓ * r' ≤ Λ) (hvAux : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) (x : 𝓞 F) :
    ∃ c, valueAux s' c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := by
  obtain ⟨c, hcx, hc⟩ := hEval6.lift x
  refine ⟨polynomialMvPoly_43 e v c, by rw [valueEq_22 s s' e v hs, hcx], fun L => ?_⟩
  have hrrAux : (r : ℝ) ≤ r' := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hMulBound_27 : ℓ * r ≤ ℓ * r' := mul_le_mul_of_nonneg_left hrrAux (by linarith)
  have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
  refine (expAbsNonneg e v c ℓ _ (by linarith) hvAux hc L).trans ?_
  have h2 := powLeExp_4 r
  have hE : Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) ≤ Real.exp (4 * Λ) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ r * (2 ^ r * (Real.exp Λ * (1 + house (x : F)) * Real.exp (ℓ * r)))
      = 2 ^ r * (2 ^ r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by ring
    _ ≤ Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by
        gcongr
    _ ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := mul_le_mul_of_nonneg_right hE hx

/-- 逐步推得条件 NumFieldExpCond_4。 -/
theorem hsHr : NumFieldExpCond_4 := by
  intro F _ _ r r' s s' e v Λ ℓ hEval6 hs hℓ hΛ hvAux hs'
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hValueNonneg_23 : 0 ≤ Λ := by linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have hlift := valEqExp s s' e v Λ ℓ hEval6 hs hℓ hΛ hvAux
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hcx, hc⟩ := hlift x
    refine ⟨c, hcx, fun J => (hc J).trans ?_⟩
    have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx
  · set n : Finset (Fin r') → ℤ := fun J => round (x J)
    have weierstrassCurve_31 : ∀ J, |x J - n J| ≤ 1 / 2 := fun J => abs_sub_round (x J)
    have hy : house ((valueAux s' n : 𝓞 F) : F) ≤ Real.exp (2 * Λ) := by
      rw [house, canonicalEmbedding.norm_le_iff]
      intro φ
      have hvalAux : φ ((valueAux s' n : 𝓞 F) : F) =
          ∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F) := by
        have h0 := hx φ
        simp only [phaseEqProd] at h0
        simp only [valueAux, phaseEqProd, map_sum, map_mul, map_intCast, map_prod,
          RingOfIntegers.coe_eq_algebraMap] at *
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
      rw [hvalAux]
      calc ‖∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖
          ≤ ∑ J : Finset (Fin r'), ‖(((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _J : Finset (Fin r'), Real.exp (ℓ * r') := by
            refine Finset.sum_le_sum fun J _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            have h1 : |(n J : ℝ) - x J| ≤ 1 := by
              rw [abs_sub_comm]; linarith [weierstrassCurve_31 J]
            have h2 : ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ Real.exp (ℓ * r') := by
              calc ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ ∏ _i ∈ J, Real.exp ℓ :=
                    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      fun i _ => (norm_embedding_le_house _ φ).trans (hs' i)
                _ = Real.exp ℓ ^ J.card := Finset.prod_const _
                _ ≤ Real.exp ℓ ^ r' := by
                    refine pow_le_pow_right₀ (Real.one_le_exp (by linarith)) ?_
                    simpa using Finset.card_le_univ J
                _ = Real.exp (ℓ * r') := by rw [← Real.exp_nat_mul, mul_comm]
            calc |(n J : ℝ) - x J| * ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ 1 * Real.exp (ℓ * r') :=
                  mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = Real.exp (ℓ * r') := one_mul _
        _ = 2 ^ r' * Real.exp (ℓ * r') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
        _ ≤ Real.exp r' * Real.exp (ℓ * r') :=
            mul_le_mul_of_nonneg_right (powLeExp_4 r') (Real.exp_pos _).le
        _ ≤ Real.exp (2 * Λ) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨c', hHcHlift, hc'⟩ := hlift (valueAux s' n)
    refine ⟨n - c', by rw [aevalEq_88, hHcHlift, sub_self], fun J => ?_⟩
    have hb := hc' J
    have hh : 1 + house ((valueAux s' n : 𝓞 F) : F) ≤ 1 + Real.exp (2 * Λ) := by linarith
    have h4 : Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) ≤ 2 * Real.exp (6 * Λ) := by
      rw [mul_add, mul_one, ← Real.exp_add, show 4 * Λ + 2 * Λ = 6 * Λ by ring]
      have : Real.exp (4 * Λ) ≤ Real.exp (6 * Λ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h6Aux : 1 ≤ Real.exp (6 * Λ) := Real.one_le_exp (by linarith)
    have h10Aux : 3 * Real.exp (6 * Λ) ≤ Real.exp (10 * Λ + 5) := by
      have : Real.exp (10 * Λ + 5) = Real.exp (6 * Λ) * Real.exp (4 * Λ + 5) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le |>.trans_eq' (mul_comm _ _)
      linarith [Real.add_one_le_exp (4 * Λ + 5)]
    have hmul : |(c' J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) :=
      hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    calc |x J - ((n - c') J : ℤ)| = |(x J - n J) + c' J| := by
          congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
      _ ≤ |x J - n J| + |(c' J : ℝ)| := abs_add_le _ _
      _ ≤ Real.exp (10 * Λ + 5) := by linarith [weierstrassCurve_31 J]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private lemma traceFinrank (β : F) :
    |((Algebra.trace ℚ F β : ℚ) : ℝ)| ≤ finrank ℚ F * house β := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := β)
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ β‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ β‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house β :=
        Finset.sum_le_sum fun σ _ ↦ norm_embedding_le_house β σ.toRingHom
    _ = finrank ℚ F * house β := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

/-- 改写后证明代数迹的等式。 -/
private lemma xEqTrace {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : ι → F)
    (hcard : Fintype.card ι = finrank ℚ F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (x : F) :
    x = ∑ i, (Algebra.trace ℚ F (b' i * x) : F) * b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun y ↦ Algebra.trace ℚ F (b' i * y)) hg
    simp only [Finset.mul_sum, map_sum, mul_zero, map_zero, mul_smul_comm, map_smul, hSpanGtWithLp,
      smul_eq_mul, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos)
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = b i := fun i ↦ by
    simp [B]
  have hcoord : ∀ k, Algebra.trace ℚ F (b' k * x) = B.repr x k := by
    intro k
    conv_lhs => rw [← B.sum_repr x]
    simp only [hB, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, hSpanGtWithLp, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord, hB, Rat.smul_def]

omit [NumberField F] in
private lemma emptyEq {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    phaseAux (fun i ↦ φ (s i : F)) ∅ J = φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [phaseAux, map_prod]

private lemma valueEqEval_2 {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    φ ((valueAux s c : 𝓞 F) : F) = ∑ J, (c J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [valueAux, map_sum, map_mul, map_intCast]

/-- 利用单调性证明条件 NumFieldValueCond。 -/
theorem hbFrame : NumFieldValueCond := by
  intro F _ _ r s ℓ Λ hP x
  obtain ⟨c, G, hG, ⟨hb, b', hSpanGtWithLp, hb'⟩, hw⟩ := hP.frame
  obtain ⟨hℓ, hMulBound_27, -⟩ := hP.size
  let q : Fin (finrank ℚ F) → ℚ := fun i ↦ Algebra.trace ℚ F (b' i * (x : F))
  let X : Finset (Fin r) → ℝ := fun J ↦ ∑ i, (q i : ℝ) * (c i J : ℝ)
  have hx : (x : F) = ∑ i, (q i : F) * ((valueAux s (c i) : 𝓞 F) : F) :=
    xEqTrace (fun i ↦ ((valueAux s (c i) : 𝓞 F) : F)) b' (Fintype.card_fin _) hSpanGtWithLp x
  obtain ⟨c0, hc0, -⟩ := hP.matrixCard.lift x
  have hrel : ∀ φ : F →+* ℂ, ∑ J, (((X J - c0 J : ℝ)) : ℂ) * phaseAux (fun i ↦ φ (s i : F)) ∅ J
      = 0 := by
    intro φ
    have h0 : φ (x : F) = ∑ J, (c0 J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
      rw [← hc0, valueEqEval_2]
    have h1 : φ (x : F) =
        ∑ J, (∑ i, (q i : ℂ) * (c i J : ℂ)) * φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_mul, map_ratCast, valueEqEval_2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [emptyEq, X, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_ratCast, Complex.ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
    rw [← h0, ← h1, sub_self]
  obtain ⟨c1, hc1, valuationAlgebraMap_5⟩ := hP.matrixCard.opTgt (fun J ↦ X J - c0 J) hrel
  refine ⟨c0 + c1, ?_, ?_⟩
  · have : valueAux s (c0 + c1) = valueAux s c0 + valueAux s c1 := by
      simp only [valueAux, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [this, hc0, hc1, add_zero]
  have hq : ∀ i, |(q i : ℝ)| * (2 * G) ≤ 8 * finrank ℚ F * house (x : F) := by
    intro i
    have h1 : |(q i : ℝ)| ≤ finrank ℚ F * (house (b' i) * house (x : F)) :=
      (traceFinrank _).trans
        (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hxh := house_nonneg (x : F)
    calc |(q i : ℝ)| * (2 * G) ≤ (finrank ℚ F * (house (b' i) * house (x : F))) * (2 * G) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * finrank ℚ F * house (x : F) * (house (b' i) * G) := by ring
      _ ≤ 2 * finrank ℚ F * house (x : F) * 4 := mul_le_mul_of_nonneg_left (hb' i) (by positivity)
      _ = 8 * finrank ℚ F * house (x : F) := by ring
  have hX : ∀ J : Finset (Fin r),
      |X J| * Real.exp (ℓ * J.card) ≤ 8 * finrank ℚ F ^ 2 * house (x : F) := by
    intro J
    have he := (Real.exp_pos (ℓ * J.card)).le
    calc |X J| * Real.exp (ℓ * J.card)
        ≤ (∑ i, |(q i : ℝ)| * |(c i J : ℝ)|) * Real.exp (ℓ * J.card) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ = ∑ i, |(q i : ℝ)| * (|(c i J : ℝ)| * Real.exp (ℓ * J.card)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, |(q i : ℝ)| * (2 * G) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i J) (abs_nonneg _)
      _ ≤ ∑ _i : Fin (finrank ℚ F), 8 * finrank ℚ F * house (x : F) :=
          Finset.sum_le_sum fun i _ ↦ hq i
      _ = 8 * finrank ℚ F ^ 2 * house (x : F) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  intro J
  have hJA : (J.card : ℝ) ≤ r := by
    exact_mod_cast (Finset.card_le_univ J).trans (Fintype.card_fin r).le
  have hexpAux : Real.exp Λ * Real.exp (ℓ * J.card) ≤ Real.exp (2 * Λ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hJA hℓ])
  have hdiff : |(((c0 + c1) J : ℤ) : ℝ) - X J| ≤ Real.exp Λ := by
    have := valuationAlgebraMap_5 J
    rw [← abs_neg]
    convert this using 2
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have he := (Real.exp_pos (ℓ * J.card)).le
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |(((c0 + c1) J : ℤ) : ℝ)| * Real.exp (ℓ * J.card)
      ≤ (|X J| + Real.exp Λ) * Real.exp (ℓ * J.card) := by
        gcongr
        calc |(((c0 + c1) J : ℤ) : ℝ)| = |X J + ((((c0 + c1) J : ℤ) : ℝ) - X J)| := by ring_nf
          _ ≤ |X J| + |(((c0 + c1) J : ℤ) : ℝ) - X J| := abs_add_le _ _
          _ ≤ |X J| + Real.exp Λ := by gcongr
    _ = |X J| * Real.exp (ℓ * J.card) + Real.exp Λ * Real.exp (ℓ * J.card) := by ring
    _ ≤ 8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ) := add_le_add (hX J) hexpAux

end Arithmetic.AllDegreesForm

end
end

/- P.M51419 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.GenerationCharNeOneTheory
open NumberField Module

def oneLeVal {R : Type} [CommRing R] {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) : R :=
  (∏ i ∈ g, u i) * ∏ i ∈ gᶜ, (1 - u i)

private def PolyAevalCond_3 {F : Type} [Field F] (θ : 𝓞 F) (I : Ideal (𝓞 F)) : Prop :=
  ∀ x : 𝓞 F, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ I

section Generation
variable {F : Type} [Field F] [NumberField F]

theorem finrankLeIndicatorEq : finrank ℚ F ≤ 2 ^ indicator2 F := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
  calc finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h
    _ ≤ 2 ^ indicator2 F := Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega)

/-- 求出 ℤ, Polynomial.aeval θ Q 的等价表达式。 -/
private lemma polynomialEqRange (θ : 𝓞 F) (Q : Polynomial ℤ) :
    ∃ P : ℕ → ℤ, Polynomial.aeval θ Q = ∑ k ∈ Finset.range (finrank ℚ F), (P k : 𝓞 F) * θ ^ k := by
  classical
  set p := LinearMap.charpoly (Algebra.lmul ℤ (𝓞 F) θ) with hp
  have hmonAux : p.Monic := LinearMap.charpoly_monic _
  have hdegAux : p.natDegree = finrank ℚ F := by
    rw [hp, LinearMap.charpoly_natDegree, RingOfIntegers.rank]
  have h0 : Polynomial.aeval θ p = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (Algebra.lmul ℤ (𝓞 F) θ)
    rw [← hp, Polynomial.aeval_algHom_apply] at h1
    have h3 := congrArg (fun g : Module.End ℤ (𝓞 F) => g 1) h1
    simpa using h3
  have hpos : 0 < finrank ℚ F := Module.finrank_pos
  have hNeA : p ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdegAux
    omega
  refine ⟨fun k => (Polynomial.modByMonic Q p).coeff k, ?_⟩
  have hmodAux : Polynomial.aeval θ Q = Polynomial.aeval θ (Polynomial.modByMonic Q p) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div Q p]
    simp [h0]
  rw [hmodAux, Polynomial.aeval_eq_sum_range' (hdegAux ▸ Polynomial.natDegree_modByMonic_lt Q hmonAux hNeA)]
  simp [zsmul_eq_mul]

omit [NumberField F] in
private lemma PolyAevalCond_3.congr {θ θ' : 𝓞 F} {I : Ideal (𝓞 F)} (h : θ - θ' ∈ I)
    (hθ : PolyAevalCond_3 θ I) : PolyAevalCond_3 θ' I := by
  intro x
  obtain ⟨Q, hQ⟩ := hθ x
  refine ⟨Q, ?_⟩
  have e : Ideal.Quotient.mk I θ = Ideal.Quotient.mk I θ' := Ideal.Quotient.eq.mpr h
  have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ Q
  have h2 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ' Q
  simp only [Ideal.Quotient.mkₐ_eq_mk] at h1 h2
  have h3 : Polynomial.aeval θ Q - Polynomial.aeval θ' Q ∈ I := by
    rw [← Ideal.Quotient.eq, ← h1, ← h2, e]
  have := I.add_mem hQ h3
  simpa using this

omit [NumberField F] in
private lemma PolyAevalCond_3.degLeN {θ : 𝓞 F} {I J : Ideal (𝓞 F)} (hI : PolyAevalCond_3 θ I)
    (hJA : PolyAevalCond_3 θ J) (m : ℤ) (hm : (m : 𝓞 F) ∈ I) (hm' : (1 - m : 𝓞 F) ∈ J) :
    PolyAevalCond_3 θ (I ⊓ J) := by
  intro x
  obtain ⟨P, hP⟩ := hI x
  obtain ⟨Q, hQ⟩ := hJA x
  refine ⟨(1 - Polynomial.C m) * P + Polynomial.C m * Q, ?_⟩
  have e : x - Polynomial.aeval θ ((1 - Polynomial.C m) * P + Polynomial.C m * Q) =
      (1 - m) * (x - Polynomial.aeval θ P) + m * (x - Polynomial.aeval θ Q) := by
    simp only [map_add, map_mul, map_sub, map_one, eq_intCast, map_intCast]
    ring
  rw [e, Ideal.mem_inf]
  exact ⟨I.add_mem (I.mul_mem_left _ hP) (I.mul_mem_right _ hm),
    J.add_mem (J.mul_mem_right _ hm') (J.mul_mem_left _ hQ)⟩

private lemma ringCharMemP (P : Ideal (𝓞 F)) (hP : P.IsMaximal ∧ P ≠ ⊥) :
    (ringChar (𝓞 F ⧸ P)).Prime ∧ ((ringChar (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
  have := hP.1
  have hNeA : ringChar (𝓞 F ⧸ P) ≠ 0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P) _
  refine ⟨CharP.char_prime_of_ne_zero (𝓞 F ⧸ P) hNeA, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

/-- 用归纳法证明乘方的等式。 -/
private lemma PolyAevalCond_3.infGtPow (T : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ)
    (θ : 𝓞 F) (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥)
    (hchar : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T)
    (hgen : ∀ P ∈ T, PolyAevalCond_3 θ (P ^ n P)) :
    PolyAevalCond_3 θ (T.inf fun P => P ^ n P) := by
  classical
  -- 对 T 作归纳，分别处理初始情形与归纳步骤。
  induction T using Finset.induction_on with
  | empty => intro x; exact ⟨0, by simp⟩
  | insert P T hPdimT ih =>
    rw [Finset.inf_insert]
    have hT' : ∀ Q ∈ T, Q.IsMaximal ∧ Q ≠ ⊥ := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hInjOnEq : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T :=
      hchar.mono (by simp [Finset.coe_insert])
    have hrestA := ih hT' hInjOnEq (fun Q hQ => hgen Q (Finset.mem_insert_of_mem hQ))
    obtain ⟨hp, hpP⟩ := ringCharMemP P (hT P (Finset.mem_insert_self P T))
    set N : ℕ := ∏ Q ∈ T, ringChar (𝓞 F ⧸ Q) ^ n Q with hN
    have hcop : Nat.Coprime (ringChar (𝓞 F ⧸ P) ^ n P) N := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun Q hQ => Nat.Coprime.pow_right _ ?_)
      have hq := (ringCharMemP Q (hT' Q hQ)).1
      refine (Nat.coprime_primes hp hq).mpr fun h => hPdimT ?_
      have := hchar (by simp) (by simp [hQ]) h
      exact this ▸ hQ
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    refine PolyAevalCond_3.degLeN (hgen P (Finset.mem_insert_self P T)) hrestA
      (α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ)) ?_ ?_
    · push_cast
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hpP _)
    · have e : (1 - ((α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ) : ℤ) : 𝓞 F)) =
          ((β : ℤ) : 𝓞 F) * ((N : ℕ) : 𝓞 F) := by
        have := congrArg (fun z : ℤ => (z : 𝓞 F)) hαβ
        push_cast at this ⊢
        linear_combination -this
      rw [e]
      refine Ideal.mul_mem_left _ _ (Submodule.mem_finsetInf.mpr fun Q hQ => ?_)
      rw [hN, Nat.cast_prod, ← Finset.mul_prod_erase T _ hQ]
      refine Ideal.mul_mem_right _ _ ?_
      push_cast
      exact Ideal.pow_mem_pow (ringCharMemP Q (hT' Q hQ)).2 _

private lemma powNotMem {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (hAsIdealNotMem : π ∉ P ^ 2) (j : ℕ) :
    π ^ j ∉ P ^ (j + 1) := by
  intro h
  have hprime : Prime P := Ideal.prime_of_isPrime hP inferInstance
  obtain ⟨J, hJA⟩ : P ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  have hJP : ¬ P ∣ J := by
    rintro ⟨K, rfl⟩
    apply hAsIdealNotMem
    rw [← Ideal.span_singleton_le_iff_mem, hJA, pow_two, ← mul_assoc]
    exact Ideal.mul_le_left
  apply hJP
  have h1 : P ^ (j + 1) ∣ Ideal.span {π} ^ j := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact h
  rw [hJA, mul_pow, pow_succ] at h1
  exact hprime.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero j hP)).mp h1)

private lemma powLeIdeal {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (hAsIdealNotMem : π ∉ P ^ 2) (j : ℕ) :
    P ^ j ≤ Ideal.span {π ^ j} ⊔ P ^ (j + 1) := by
  have hle : Ideal.span {π ^ j} ⊔ P ^ (j + 1) ≤ P ^ j :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hπ j))
      (Ideal.pow_le_pow_right (Nat.le_succ j))
  have hlt : P ^ (j + 1) < Ideal.span {π ^ j} ⊔ P ^ (j + 1) :=
    lt_of_le_of_ne le_sup_right fun h => powNotMem hP hπ hAsIdealNotMem j (by
      rw [h]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  exact (Ideal.eq_prime_pow_of_succ_lt_of_le hP hlt hle).ge

/-- 选取 θ 使 PolyAevalCond_3 θ (P ^ n)。 -/
private lemma existsIdealQuotient_3 (P : Ideal (𝓞 F)) [P.IsMaximal] (hP : P ≠ ⊥) (n : ℕ) :
    ∃ θ, PolyAevalCond_3 θ (P ^ n) := by
  classical
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (𝓞 F ⧸ P)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 F ⧸ P)ˣ)
  obtain ⟨ζ, hζ⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 F ⧸ P)
  have hpowA : ∀ y : 𝓞 F, y ^ Fintype.card (𝓞 F ⧸ P) - y ∈ P := fun y => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hq : (Fintype.card (𝓞 F ⧸ P) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  obtain ⟨hAlgebraMapNeZero_2, hValueNeZero, hAlgebraMapNeRoot_4⟩ : ∃ x ∈ P, x ∉ P ^ 2 := by
    by_contra h
    have hle : P ≤ P ^ 2 := fun x hx => by_contra fun h' => h ⟨x, hx, h'⟩
    have h2 : P * P = P * 1 := by
      rw [mul_one, ← pow_two]
      exact le_antisymm (Ideal.pow_le_self two_ne_zero) hle
    have h1 : P = 1 := mul_left_cancel₀ hP h2
    exact (‹P.IsMaximal›).ne_top (by rw [h1, Ideal.one_eq_top])
  set q := Fintype.card (𝓞 F ⧸ P) with rangePoly_2
  obtain ⟨θ, hRingChar_2, hIsNonarchimedeanBound⟩ : ∃ θ : 𝓞 F, θ - ζ ∈ P ∧ θ ^ q - θ ∉ P ^ 2 := by
    by_cases h : ζ ^ q - ζ ∈ P ^ 2
    · refine ⟨ζ + hAlgebraMapNeZero_2, by simpa using hValueNeZero, fun h' => hAlgebraMapNeRoot_4 ?_⟩
      obtain ⟨k, hk⟩ := Polynomial.binomExpansion
        (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F)) ζ hAlgebraMapNeZero_2
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one] at hk
      have e : hAlgebraMapNeZero_2 = (ζ ^ q - ζ) + (q : 𝓞 F) * ζ ^ (q - 1) * hAlgebraMapNeZero_2 + k * hAlgebraMapNeZero_2 ^ 2 -
          ((ζ + hAlgebraMapNeZero_2) ^ q - (ζ + hAlgebraMapNeZero_2)) := by
        rw [hk]; ring
      rw [e]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ h ?_) ?_) h'
      · rw [pow_two]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ P hq) hValueNeZero
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hValueNeZero 2)
    · exact ⟨ζ, by simp, h⟩
  have hres : ∀ z : 𝓞 F, ∃ Q : Polynomial ℤ, z - Polynomial.aeval θ Q ∈ P := by
    intro z
    by_cases hz : Ideal.Quotient.mk P z = 0
    · exact ⟨0, by simpa [Ideal.Quotient.eq_zero_iff_mem] using hz⟩
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hz))
      refine ⟨Polynomial.X ^ k, ?_⟩
      have hθ : Ideal.Quotient.mk P θ = Ideal.Quotient.mk P ζ := Ideal.Quotient.eq.mpr hRingChar_2
      have hk' := congrArg Units.val hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hk'
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Polynomial.aeval_X, map_pow, hθ, hζ,
        hk', sub_self]
  refine ⟨θ, fun x => ?_⟩
  have hPMembership : θ ^ q - θ ∈ P := hpowA θ
  have key : ∀ j, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ P ^ j := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (powLeIdeal hP hPMembership hIsNonarchimedeanBound j hQ)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨R, hR⟩ := hres r
      refine ⟨Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j, ?_⟩
      have e : x - Polynomial.aeval θ (Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j) =
          (θ ^ q - θ) ^ j * (r - Polynomial.aeval θ R) + w := by
        simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X]
        linear_combination (-1 : 𝓞 F) * hzw
      rw [e, pow_succ]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hPMembership j) hR) hw
  exact key n

/-- 逐步推得 T.card ≤ finrank ℚ F。 -/
private lemma cardLeFinrank_16 (p : ℕ) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥ ∧ ringChar (𝓞 F ⧸ P) = p) :
    T.card ≤ finrank ℚ F := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  have hfin : ∀ P ∈ T, Finite (𝓞 F ⧸ P) := by
    intro P hP
    apply Nat.finite_of_card_ne_zero
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => (hT P hP).2.1 (Ideal.absNorm_eq_zero_iff.mp h)
  have hchar : ∀ P ∈ T, CharP (𝓞 F ⧸ P) p := fun P hP => (hT P hP).2.2 ▸ ringChar.charP _
  have hmem : ∀ P ∈ T, ((p : ℕ) : 𝓞 F) ∈ P := by
    intro P hP
    have := hchar P hP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hcard : ∀ P ∈ T, p ≤ Ideal.absNorm P := by
    intro P hP
    have := hchar P hP
    have := hfin P hP
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h := Nat.card_le_card_of_injective _ (ZMod.castHom_injective (R := 𝓞 F ⧸ P) (n := p))
    simpa [Nat.card_zmod] using h
  have hp2 : 1 < p := by
    have := hchar P₀ hP₀
    have := hfin P₀ hP₀
    have : P₀.IsMaximal := (hT P₀ hP₀).1
    have h0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P₀) p
    have h1 := CharP.char_ne_one (𝓞 F ⧸ P₀) p
    omega
  have hle : Ideal.span {((p : ℕ) : 𝓞 F)} ≤ ∏ P ∈ T, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [le_iInf_iff]
      intro P hP
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hmem P hP
    · intro P hP Q hQ hPQ
      have := (hT P hP).1
      have := (hT Q hQ).1
      exact Ideal.isCoprime_of_isMaximal hPQ
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_singleton] at hdvd
  have hnorm : (Algebra.norm ℤ ((p : ℕ) : 𝓞 F)).natAbs = p ^ finrank ℚ F := by
    have : ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hnorm] at hdvd
  have hpos : 0 < p ^ finrank ℚ F := pow_pos (by omega) _
  have h1 : p ^ T.card ≤ ∏ P ∈ T, Ideal.absNorm P := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun P hP => hcard P hP
  exact (Nat.pow_le_pow_iff_right hp2).mp (h1.trans (Nat.le_of_dvd hpos hdvd))

/-- 逐步推得 P = Q。 -/
private lemma dLeLam (S : Finset (Ideal (𝓞 F))) (hS : ∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) :
    ∃ ℓ : Ideal (𝓞 F) → Finset (Fin (indicator2 F)), ∀ P ∈ S, ∀ Q ∈ S, ℓ P = ℓ Q →
      ringChar (𝓞 F ⧸ P) = ringChar (𝓞 F ⧸ Q) → P = Q := by
  classical
  have hSLeUniv : ∀ p : ℕ, ∃ φ : Ideal (𝓞 F) → Finset (Fin (indicator2 F)),
      Set.InjOn φ (S.filter fun P => ringChar (𝓞 F ⧸ P) = p) := by
    intro p
    set T := S.filter fun P => ringChar (𝓞 F ⧸ P) = p
    have hT : T.card ≤ finrank ℚ F := cardLeFinrank_16 p T fun P hP => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
      exact ⟨(hS P h1).1, (hS P h1).2, h2⟩
    have hc : Fintype.card T ≤ Fintype.card (Finset (Fin (indicator2 F))) := by
      rw [Fintype.card_coe, Fintype.card_finset, Fintype.card_fin]
      exact hT.trans finrankLeIndicatorEq
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun P => if h : P ∈ T then e ⟨P, h⟩ else ∅, ?_⟩
    intro P hP Q hQ hPQ
    have hP' : P ∈ T := Finset.mem_coe.mp hP
    have hQ' : Q ∈ T := Finset.mem_coe.mp hQ
    simp only [hP', hQ', ↓reduceDIte] at hPQ
    exact congrArg Subtype.val (e.injective hPQ)
  choose φ hφ using hSLeUniv
  refine ⟨fun P => φ (ringChar (𝓞 F ⧸ P)) P, ?_⟩
  intro P hP Q hQ hPQ hc
  simp only at hPQ
  rw [← hc] at hPQ
  exact hφ _ (Finset.mem_filter.mpr ⟨hP, rfl⟩) (Finset.mem_filter.mpr ⟨hQ, hc.symm⟩) hPQ

private lemma normLeHouse_5 {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  exact_mod_cast Finset.le_sup' (fun φ : F →+* ℂ ↦ ‖φ x‖₊) (Finset.mem_univ φ)

private lemma houseLeB {F : Type} [Field F] [NumberField F] (x : F) (B : ℝ)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ]
  exact h φ

private lemma houseBound {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact normLeHouse_5 _ x

private lemma isMaximalLeIdeal (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (S : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ), (∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) ∧
      (S.inf fun P => P ^ n P) ≤ Ideal.span {a} := by
  classical
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  set N := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})
  have hprime : ∀ P ∈ N.toFinset, Prime P := fun P hP =>
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  refine ⟨N.toFinset, fun P => N.count P, fun P hP => ?_, ?_⟩
  · have hP0 : P ≠ ⊥ := (hprime P hP).ne_zero
    exact ⟨Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (hprime P hP)) hP0, hP0⟩
  · have h := IsDedekindDomain.inf_pow_eq_prod_of_prime N.toFinset (fun P => P)
      (fun P => N.count P) hprime (fun P _ Q _ h => h)
    rw [h, ← Finset.prod_multiset_count,
      Ideal.prod_normalizedFactors_eq_self hI]

theorem houseBound_9 (a y : 𝓞 F) (ha : a ≠ 0) :
    ∃ z : 𝓞 F, a ∣ y - z ∧ house (z : F) ≤ finrankExp F * house (a : F) := by
  obtain ⟨c, hc⟩ := huFractionalIdeal F y a ha
  refine ⟨y - c * a, ⟨c, by ring⟩, houseLeB _ _ fun φ => ?_⟩
  have h := hc (InfinitePlace.mk φ)
  rw [InfinitePlace.apply, InfinitePlace.apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left (normLeHouse_5 φ _) ?_)
  unfold finrankExp
  positivity

theorem housePos (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ a ∣ (M : 𝓞 F) ∧ (M : ℝ) ≤ house (a : F) ^ finrank ℚ F := by
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨Ideal.absNorm (Ideal.span {a}),
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]),
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _), ?_⟩
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : ((Algebra.norm ℤ a : ℤ) : ℝ) = ((Algebra.norm ℚ (a : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; norm_cast
  rw [h1, ← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity)
    (fun w _ => pow_le_pow_left₀ (by positivity) (houseBound w _) _)

private lemma mapMulMapProdGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {D : ℕ}
    (u : Fin D → R) (g : Finset (Fin D)) : f (oneLeVal u g) = oneLeVal (fun i => f (u i)) g := by
  simp [oneLeVal, map_mul, map_prod, map_sub, map_one]

/-- 用反证法证明oneLeVal的归属条件。 -/
private lemma unfoldProdEqOneMem {R : Type} [CommRing R] {D : ℕ} (g h : Finset (Fin D)) :
    oneLeVal (fun i => if i ∈ h then (1 : R) else 0) g = if g = h then 1 else 0 := by
  classical
  unfold oneLeVal
  by_cases hgh : g = h
  · subst hgh
    have h1 : ∏ i ∈ g, (fun i => if i ∈ g then (1 : R) else 0) i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hi]
    have h2 : ∏ i ∈ gᶜ, (1 - (fun i => if i ∈ g then (1 : R) else 0) i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [Finset.mem_compl.mp hi]
    rw [h1, h2]
    simp
  · simp only [hgh, ↓reduceIte]
    by_cases hsub : g ⊆ h
    · obtain ⟨i, hihImpl, hig⟩ : ∃ i ∈ h, i ∉ g := by
        by_contra hNeA
        exact hgh (Finset.Subset.antisymm hsub fun i hi => by
          by_contra hig
          exact hNeA ⟨i, hi, hig⟩)
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_compl.mpr hig) (by simp [hihImpl]),
        mul_zero]
    · obtain ⟨i, hig, hihImpl⟩ := Finset.not_subset.mp hsub
      rw [Finset.prod_eq_zero (i := i) hig (by simp [hihImpl]), zero_mul]

/-- 构造满足维数条件的 u。 -/
theorem sumMemRange (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (u : Fin (indicator2 F) → 𝓞 F) (θ : 𝓞 F), ∀ x : 𝓞 F,
      ∃ P : Finset (Fin (indicator2 F)) → ℕ → ℤ,
        x - ∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k ∈
          Ideal.span {a} := by
  classical
  obtain ⟨S, n, hS, hle⟩ := isMaximalLeIdeal a ha
  obtain ⟨ℓ, hℓ⟩ := dLeLam S hS
  have hprime : ∀ P ∈ S, Prime (id P : Ideal (𝓞 F)) := fun P hP =>
    Ideal.prime_of_isPrime (hS P hP).2 (hS P hP).1.isPrime
  have hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → (id P : Ideal (𝓞 F)) ≠ id Q := fun _ _ _ _ h => h
  have hu : ∀ i : Fin (indicator2 F), ∃ y : 𝓞 F, ∀ (P) (hP : P ∈ S),
      y - (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0) ⟨P, hP⟩ ∈ id P ^ n P :=
    fun i => IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
      (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0)
  choose u hu using hu
  have hPMem2 : ∀ P ∈ S, ∃ θ : 𝓞 F, PolyAevalCond_3 θ (P ^ n P) := fun P hP => by
    have := (hS P hP).1
    exact existsIdealQuotient_3 P (hS P hP).2 (n P)
  choose ringCharAux hPMem2 using hPMem2
  obtain ⟨θ, hθ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
    (fun Q : S => ringCharAux Q.1 Q.2)
  have hPowEq_114 : ∀ P (hP : P ∈ S), PolyAevalCond_3 θ (P ^ n P) := fun P hP =>
    (hPMem2 P hP).congr (by rw [← neg_sub]; exact neg_mem (hθ P hP))
  have hgen : ∀ g : Finset (Fin (indicator2 F)),
      PolyAevalCond_3 θ ((S.filter fun P => ℓ P = g).inf fun P => P ^ n P) := fun g =>
    PolyAevalCond_3.infGtPow _ n θ (fun P hP => hS P (Finset.mem_filter.mp hP).1)
      (fun P hP Q hQ hPQ => hℓ P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1
        ((Finset.mem_filter.mp hP).2.trans (Finset.mem_filter.mp hQ).2.symm) hPQ)
      (fun P hP => hPowEq_114 P (Finset.mem_filter.mp hP).1)
  refine ⟨u, θ, fun x => ?_⟩
  choose Q hQ using fun g => hgen g x
  choose P hP using fun g => polynomialEqRange θ (Q g)
  refine ⟨P, ?_⟩
  have hsum : (∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) =
      ∑ g, oneLeVal u g * Polynomial.aeval θ (Q g) :=
    Finset.sum_congr rfl fun g _ => by rw [hP g]
  rw [hsum]
  refine hle (Submodule.mem_finsetInf.mpr fun R hR => ?_)
  have hcell : ∀ g, Ideal.Quotient.mk (R ^ n R) (oneLeVal u g) = if g = ℓ R then 1 else 0 := by
    intro g
    rw [mapMulMapProdGt]
    have hfunAux : (fun i => Ideal.Quotient.mk (R ^ n R) (u i)) =
        fun i => if i ∈ ℓ R then 1 else 0 := by
      funext i
      have h := hu i R hR
      simp only [id] at h
      rw [Ideal.Quotient.eq.mpr h]
      split_ifs <;> simp
    rw [hfunAux, unfoldProdEqOneMem]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
  simp only [map_mul, hcell, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have hR' : ((S.filter fun P => ℓ P = ℓ R).inf fun P => P ^ n P) ≤ R ^ n R :=
    Finset.inf_le (f := fun P => P ^ n P) (Finset.mem_filter.mpr ⟨hR, rfl⟩)
  exact hR' (hQ (ℓ R))

end Generation

end Arithmetic.AllDegreesForm.GenerationCharNeOneTheory
end
end

/- P.M90945 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module GenerationCharNeOneTheory

private def detGtBlocks {R : Type} {D : ℕ} (s : Fin 3 → Fin D → R) : Fin (3 * D) → R :=
  fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

section Combinatorics
variable {R : Type} [CommRing R]

/-- 选取 e 使 (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)。 -/
private lemma sumEq_309 (D : ℕ) :
    ∃ e : Finset (Fin D) ≃ Fin (2 ^ D), ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ) := by
  let ind : Finset (Fin D) ≃ (Fin D → Fin 2) :=
    { toFun := fun B i => if i ∈ B then 1 else 0
      invFun := fun f => Finset.univ.filter fun i => f i = 1
      left_inv := fun B => by ext i; by_cases h : i ∈ B <;> simp [h]
      right_inv := fun f => by
        funext i
        by_cases h : f i = 1
        · simp [h]
        · have h0 : f i = 0 := by omega
          simp [h0] }
  refine ⟨ind.trans finFunctionFinEquiv, fun B => ?_⟩
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  simp only [ind, Equiv.coe_fn_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp [hi.2]

/-- 逐点验证 ℤ, (∀ J, ∃ f, c J = C f) 等条件。 -/
private lemma valueEqSum_3 {D : ℕ} (s : Fin 3 → Fin D → R)
    (C : (Fin 3 → Finset (Fin D)) → ℤ) :
    ∃ c : Finset (Fin (3 * D)) → ℤ, (∀ J, ∃ f, c J = C f) ∧
      valueAux (detGtBlocks s) c = ∑ f, (C f : R) * ∏ b, ∏ j ∈ f b, s b j := by
  let ψ : (Fin 3 → Finset (Fin D)) ≃ Finset (Fin (3 * D)) :=
    { toFun := fun f => Finset.univ.filter fun i =>
        (finProdFinEquiv.symm i).2 ∈ f (finProdFinEquiv.symm i).1
      invFun := fun J b => Finset.univ.filter fun j => finProdFinEquiv (b, j) ∈ J
      left_inv := fun f => by
        funext b; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      right_inv := fun J => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Prod.mk.eta, Equiv.apply_symm_apply] }
  refine ⟨fun J => C (ψ.symm J), fun J => ⟨_, rfl⟩, ?_⟩
  unfold valueAux
  rw [← ψ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp only [phaseAux, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∏ x ∈ ψ f, detGtBlocks s x = ∏ x, if x ∈ ψ f then detGtBlocks s x else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ p : Fin 3 × Fin D, if p.2 ∈ f p.1 then s p.1 p.2 else 1 :=
        (Fintype.prod_equiv finProdFinEquiv _ _ fun p => by
          simp only [ψ, detGtBlocks, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]).symm
    _ = ∏ b, ∏ j, if j ∈ f b then s b j else 1 := Fintype.prod_prod_type _
    _ = ∏ b, ∏ j ∈ f b, s b j := by
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]

private def toFunInvFun_15 (α : Type) : α × α × α ≃ (Fin 3 → α) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- 求出 oneLeVal u g 的等价表达式。 -/
private lemma univEq_54 {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) :
    oneLeVal u g = ∑ L ∈ Finset.univ.filter (g ⊆ ·), (-1 : R) ^ (L \ g).card * ∏ i ∈ L, u i := by
  have h1 : ∏ i ∈ gᶜ, (1 - u i) = ∑ t ∈ gᶜ.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, u i := by
    have := Finset.prod_add (fun i => -u i) (fun _ => (1 : R)) gᶜ
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show (∏ i ∈ gᶜ, (1 - u i)) = ∏ i ∈ gᶜ, (-u i + 1) from
      Finset.prod_congr rfl fun i _ => by ring, this]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_neg]
  rw [oneLeVal, h1, Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => g ∪ t) (fun L => L \ g) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro L _
    simp [Finset.subset_compl_iff_disjoint_right, Finset.sdiff_disjoint]
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    exact Finset.union_sdiff_cancel_left hd
  · intro L hL
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring

/-- 改写后证明基数的归属条件。 -/
private lemma powersetEqSum_2 {D : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (u : Fin D → R) (θ h : R) (N : Finset (Fin D) → Fin (2 ^ D) → Fin (2 ^ D) → ℤ)
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) :
    ∑ f : Fin 3 → Finset (Fin D),
      ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card * N g (e (f 1)) (e (f 2)) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, h ^ 2 ^ (j : ℕ)) =
      ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D),
        (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) := by
  have hpowA : ∀ (x : R) (B : Finset (Fin D)), ∏ j ∈ B, x ^ 2 ^ (j : ℕ) = x ^ (e B : ℕ) := by
    intro x B
    rw [Finset.prod_pow_eq_pow_sum, he]
  have hS : ∀ g, ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D), (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) =
      ∑ B, ∑ C, (N g (e B) (e C) : R) * θ ^ (e B : ℕ) * h ^ (e C : ℕ) := by
    intro g
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun B _ => (e.sum_comp _).symm
  simp_rw [hS, univEq_54, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun L => L.powerset) (fun g L => by simp)]
  rw [← (toFunInvFun_15 (Finset (Fin D))).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [hpowA]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun g _ => ?_
  have h0 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 0 = A := rfl
  have h1 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 1 = B := rfl
  have h2 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 2 = C := rfl
  rw [h0, h1, h2]
  ring

private lemma sumEqN_2 (H K n : ℕ) (hn : n < H ^ K) :
    ∑ l : Fin K, n / H ^ (l : ℕ) % H * H ^ (l : ℕ) = n := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin (H ^ K)))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- 改写后证明基数的归属条件。 -/
private lemma powersetEqSum {R : Type} [CommRing R] {D H : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) (u : Fin D → R) (θ : R)
    (P' : Finset (Fin D) → ℕ → ℕ) (hlt : ∀ g k, P' g k < H ^ 2 ^ D) :
    ∑ f : Fin 3 → Finset (Fin D), ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
        ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, (H : R) ^ 2 ^ (j : ℕ)) =
      ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), (P' g k : R) * θ ^ (k : ℕ) := by
  rw [powersetEqSum_2 e u θ (H : R) (fun g k l => ((P' g k / H ^ (l : ℕ) % H : ℕ) : ℤ)) he]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h' : ((∑ l : Fin (2 ^ D), P' g k / H ^ (l : ℕ) % H * H ^ (l : ℕ) : ℕ) : R) =
      (P' g k : R) := by
    rw [sumEqN_2 H (2 ^ D) _ (hlt g k)]
  rw [← h', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring

end Combinatorics

/-- 逐步推得条件 NumFieldHouseCond_2。 -/
theorem housePosSumEq : NumFieldHouseCond_2 := by
  intro F _ _ a A ha hA
  obtain ⟨u, θ, hgen⟩ := sumMemRange a ha
  obtain ⟨M, hM0Aux, haM, hMle⟩ := housePos a ha
  obtain ⟨e, he⟩ := sumEq_309 (indicator2 F)
  set H : ℕ := ⌊Real.exp A⌋₊ + 1 with hH
  have zeroRe_2 : Real.exp A < H := by rw [hH]; push_cast; exact Nat.lt_floor_add_one _
  have realAux_55 : (H : ℝ) - 1 ≤ Real.exp A := by
    rw [hH]; push_cast; simpa using Nat.floor_le (Real.exp_pos A).le
  have hd2Impl : (finrank ℚ F) ≤ 2 ^ (indicator2 F) := finrankLeIndicatorEq
  have hd0Aux : (finrank ℚ F) ≠ 0 := (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have infinitePlaceAux_45 : M < H ^ 2 ^ (indicator2 F) := by
    have h1 : (M : ℝ) < (H : ℝ) ^ (finrank ℚ F) := by
      refine hMle.trans_lt ?_
      have h0 : 0 ≤ house (a : F) := house_nonneg _
      exact (pow_le_pow_left₀ h0 hA (finrank ℚ F)).trans_lt
        (pow_lt_pow_left₀ zeroRe_2 (Real.exp_pos A).le hd0Aux)
    have h2 : (H : ℝ) ^ (finrank ℚ F) ≤ (H : ℝ) ^ 2 ^ (indicator2 F) :=
      pow_le_pow_right₀
        (by rw [hH]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp A⌋₊]) hd2Impl
    exact_mod_cast h1.trans_le h2
  let s' : Fin 3 → Fin (indicator2 F) → 𝓞 F :=
    ![u, fun j => θ ^ 2 ^ (j : ℕ), fun j => (H : 𝓞 F) ^ 2 ^ (j : ℕ)]
  have finsuppSingle_53 : ∀ b j, ∃ z : 𝓞 F, a ∣ s' b j - z ∧
      house (z : F) ≤ finrankExp F * house (a : F) :=
    fun b j => houseBound_9 a (s' b j) ha
  choose s powersetAux_2 powersetAux using finsuppSingle_53
  have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  refine ⟨detGtBlocks s, fun i => (powersetAux _ _).trans (mul_le_mul_of_nonneg_left hA hμ), ?_⟩
  intro x
  obtain ⟨P, hP⟩ := hgen x
  let MatrixRootCond : Finset (Fin (indicator2 F)) → ℕ → ℤ := fun g k => if k < (finrank ℚ F) then P g k else 0
  let P' : Finset (Fin (indicator2 F)) → ℕ → ℕ := fun g k => (MatrixRootCond g k % (M : ℤ)).toNat
  have hIndicatorEqEqBy_4 : ∀ g k, P' g k < H ^ 2 ^ (indicator2 F) := by
    intro g k
    have h1 : MatrixRootCond g k % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM0Aux)
    have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
    refine lt_trans ?_ infinitePlaceAux_45
    simp only [P']
    omega
  let C : (Fin 3 → Finset (Fin (indicator2 F))) → ℤ := fun f =>
    ∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
      ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ)
  obtain ⟨c, hcCImpl, hvalAux⟩ := valueEqSum_3 s C
  refine ⟨c, ?_, ?_⟩
  · have hq : ∀ y z : 𝓞 F, a ∣ y - z ↔
        Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk (Ideal.span {a}) z := by
      intro y z; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hP' : ∀ g k, Ideal.Quotient.mk (Ideal.span {a}) (P' g k : 𝓞 F) =
        Ideal.Quotient.mk (Ideal.span {a}) (MatrixRootCond g k : 𝓞 F) := by
      intro g k
      rw [← hq]
      have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
      have h3 : ((P' g k : ℕ) : ℤ) = MatrixRootCond g k % (M : ℤ) := Int.toNat_of_nonneg h2
      have h5 : ((P' g k : ℕ) : 𝓞 F) = ((MatrixRootCond g k % (M : ℤ) : ℤ) : 𝓞 F) := by
        rw [← h3]; push_cast; rfl
      have h4 : (P' g k : 𝓞 F) - (MatrixRootCond g k : 𝓞 F) =
          (M : 𝓞 F) * ((-(MatrixRootCond g k / (M : ℤ)) : ℤ) : 𝓞 F) := by
        rw [h5, Int.emod_def]; push_cast; ring
      rw [h4]; exact Dvd.dvd.mul_right haM _
    have hs' : ∀ b j, Ideal.Quotient.mk (Ideal.span {a}) (s b j) =
        Ideal.Quotient.mk (Ideal.span {a}) (s' b j) :=
      fun b j => ((hq _ _).mp (powersetAux_2 b j)).symm
    have h2 : ∀ f : Fin 3 → Finset (Fin (indicator2 F)), ∏ b, ∏ j ∈ f b, s' b j =
        (∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) *
          ∏ j ∈ f 2, (H : 𝓞 F) ^ 2 ^ (j : ℕ) := by
      intro f; rw [Fin.prod_univ_three]; rfl
    have h4 : ∀ g, ∑ k : Fin (2 ^ (indicator2 F)), (MatrixRootCond g k : 𝓞 F) * θ ^ (k : ℕ) =
        ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k := by
      intro g
      rw [Fin.sum_univ_eq_sum_range (fun k => (MatrixRootCond g k : 𝓞 F) * θ ^ k) (2 ^ (indicator2 F))]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hd2Impl)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp [MatrixRootCond, Finset.mem_range.mp hk]
      · intro k _ hk
        have : ¬ k < (finrank ℚ F) := fun h => hk (Finset.mem_range.mpr h)
        simp [MatrixRootCond, this]
    have hsum := powersetEqSum e he u θ P' hIndicatorEqEqBy_4
    have h6Aux : Ideal.Quotient.mk (Ideal.span {a})
        (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
        Ideal.Quotient.mk (Ideal.span {a})
          (∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) := by
      have h7 : Ideal.Quotient.mk (Ideal.span {a})
          (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
          Ideal.Quotient.mk (Ideal.span {a})
            (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s' b j) := by
        simp only [map_sum, map_mul, map_prod, hs']
      rw [h7]
      simp only [h2]
      rw [hsum]
      simp only [← h4]
      simp only [map_sum, map_mul, map_pow, hP']
    rw [hq, hvalAux, h6Aux]
    exact (Ideal.Quotient.eq.mpr hP)
  · intro J
    obtain ⟨f, hf⟩ := hcCImpl J
    rw [hf]
    have hH0 : 0 < H := by rw [hH]; omega
    have htermA : ∀ g ∈ (f 0).powerset,
        |(((-1) ^ (f 0 \ g).card * ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ Real.exp A := by
      intro g _
      have hlt : P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H + 1 ≤ H := Nat.mod_lt _ hH0
      have h' : ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℝ) + 1 ≤ H := by
        exact_mod_cast hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, Int.cast_natCast, Nat.abs_cast]
      linarith
    have hsum : |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := by
      simp only [C]; push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun g hg => by
        have := htermA g hg; push_cast at this; exact this)).trans ?_
      rw [Finset.card_powerset, nsmul_eq_mul]; push_cast
      have hc : (f 0).card ≤ (indicator2 F) := (Finset.card_le_univ _).trans (by simp)
      have : (2 : ℝ) ^ (f 0).card ≤ 2 ^ (indicator2 F) := pow_le_pow_right₀ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos A).le
    have h2 : (0 : ℝ) ≤ 2 ^ (indicator2 F) := by positivity
    calc |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := hsum
      _ ≤ 2 ^ (indicator2 F) * (Real.exp A + 2) := by nlinarith

theorem arithmeticAllDegreesForm_24 : NumFieldHouseCond_2 := housePosSumEq

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors ComplexConjugate

section Dual
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))

private def basisFinrank_6 : Basis (Fin (finrank ℚ F)) ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def basisFinrank : Basis (Fin (finrank ℚ F)) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (basisFinrank_6 ω)

private theorem basisFinrankEq (j : Fin (finrank ℚ F)) : basisFinrank_6 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem traceEq_29 (k j : Fin (finrank ℚ F)) :
    Algebra.trace ℚ F (basisFinrank ω k * basisFinrank_6 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem traceEqBasisFinrank (k : Fin (finrank ℚ F)) (z : F) :
    Algebra.trace ℚ F (basisFinrank ω k * z) = (basisFinrank_6 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (basisFinrank ω k) = (basisFinrank_6 ω).coord k := by
    refine (basisFinrank_6 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, traceEq_29, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem traceEqRepr_2 (k : Fin (finrank ℚ F)) (a : 𝓞 F) :
    Algebra.trace ℚ F (basisFinrank ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [traceEqBasisFinrank]
  simp [basisFinrank_6]

private theorem yEqTrace (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * basisFinrank_6 ω j) • basisFinrank ω j := by
  conv_lhs => rw [← (basisFinrank ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem basisFinrankEqOne : ∑ j, ((ω j : 𝓞 F) : F) * basisFinrank ω j = 1 := by
  classical
  rw [(basisFinrank ω).ext_elem_iff]
  intro i
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (basisFinrank_6 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← traceEqBasisFinrank]
  simp only [basisFinrankEq, basisFinrank]
  congr 1
  ring

private theorem basisFinrankEqRepr (x : 𝓞 F) (k : Fin (finrank ℚ F)) :
    (x : F) * basisFinrank ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j := by
  conv_lhs => rw [yEqTrace ω ((x : F) * basisFinrank ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * basisFinrank ω k * basisFinrank_6 ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← traceEqRepr_2, basisFinrankEq]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem basisFinrankMemFractionalIdeal (k : Fin (finrank ℚ F)) :
    basisFinrank ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := traceEqRepr_2 ω k a
  simpa using h.symm

private theorem basisFinrankEq_2 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F))
    (k : Fin (finrank ℚ F)) : ∃ z : 𝓞 F, (z : F) = (δ : F) * basisFinrank ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (basisFinrankMemFractionalIdeal ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

end Dual

section House
variable {F : Type} [Field F] [NumberField F]

private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x)
      fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

private theorem houseLeB (y : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w y ≤ B) : house y ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

/-- 分情况证明 house y ≤ 2 * S。 -/
private theorem houseLeMul_2 (y : F) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ a : 𝓞 F, |((Algebra.trace ℚ F (y * a) : ℚ) : ℝ)| ≤ S * house (a : F)) :
    house y ≤ 2 * S := by
  classical
  obtain ⟨w₀, -, hw₀⟩ :=
    Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w y) Finset.univ_nonempty
  set g := w₀ y with hg
  have hg0 : 0 ≤ g := apply_nonneg _ _
  have hy : house y ≤ g := houseLeB y g hg0 fun w => hw₀ w (Finset.mem_univ _)
  rcases hg0.eq_or_lt with hDivNeZeroDistinct | hGPos
  · linarith
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hd1Aux : 1 ≤ d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  set μ := finrankExp F with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, finrankExp]; positivity
  set R : ℝ := 3 * d * μ with hR
  set e : ℂ := w₀.embedding y with he
  have hNeA : ‖e‖ = g := InfinitePlace.norm_embedding_eq w₀ y
  set t : InfinitePlace F → ℂ := fun w => if w = w₀ then ((R / g : ℝ) : ℂ) * conj e else 0
    with ht
  have htle : ∀ w, ‖t w‖ ≤ R := by
    intro w
    simp only [ht]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Complex.norm_conj, hNeA, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hGPos.ne']
    · rw [norm_zero]; positivity
  set x : mixedSpace F := (fun w => (t w.1).re, fun w => t w.1) with hx
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) x
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have valuationAlgebraMap_5 : ∀ w : InfinitePlace F, ‖w.embedding (a : F) - t w‖ ≤ μ := by
    intro w
    have hc := aevalAux_80 w
    rw [mul_one] at hc
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw] at hc
      have hr : ∀ z : F, w.embedding z = ((InfinitePlace.embedding_of_isReal hw z : ℝ) : ℂ) :=
        fun z => (InfinitePlace.embedding_of_isReal_apply hw z).symm
      have htwAux : t w = (((t w).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [ht, Complex.ofReal_im]
          split_ifs with h0
          · subst h0
            rw [he, hr y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp
      conv_lhs => rw [hr (a : F), htwAux]
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isReal] using hc
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw'] at hc
      rw [norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isComplex] using hc
  have ha : house ((a : 𝓞 F) : F) ≤ R + μ := by
    refine houseLeB _ _ (by positivity) fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a : F)‖ = ‖t w + (w.embedding (a : F) - t w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖t w‖ + ‖w.embedding (a : F) - t w‖ := norm_add_le _ _
      _ ≤ R + μ := add_le_add (htle w) (valuationAlgebraMap_5 w)
  have pair27 : ∀ w, (w.embedding y * t w).re = if w = w₀ then R * g else 0 := by
    intro w
    simp only [ht]
    split_ifs with h0
    · rw [h0, ← he, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, hNeA, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hGPos.ne']
    · simp
  have hlowAux : ∀ w : InfinitePlace F,
      (w.embedding y * t w).re - g * μ ≤ (w.embedding (y * a)).re := by
    intro w
    have h1 : w.embedding (y * a) =
        w.embedding y * t w + w.embedding y * (w.embedding (a : F) - t w) := by
      rw [map_mul]; ring
    have h2 : ‖w.embedding y * (w.embedding (a : F) - t w)‖ ≤ g * μ := by
      rw [norm_mul, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul (hw₀ w (Finset.mem_univ _)) (valuationAlgebraMap_5 w) (norm_nonneg _) hg0
    have h3 := Complex.abs_re_le_norm (w.embedding y * (w.embedding (a : F) - t w))
    rw [h1, Complex.add_re]
    linarith [neg_abs_le (w.embedding y * (w.embedding (a : F) - t w)).re]
  have htrAux : R * g - d * (g * μ) ≤ ((Algebra.trace ℚ F (y * a) : ℚ) : ℝ) := by
    rw [traceEqInfinitePlace]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((w.embedding y * t w).re - g * μ) =
        (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, pair27, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, hd, ← InfinitePlace.sum_mult_eq]
      push_cast
      ring
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have hRLeG : 0 ≤ R * g := by positivity
    calc R * g - d * (g * μ) ≤ (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by nlinarith
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hlowAux w) (by positivity)
  have hupAux := (le_abs_self _).trans (h a)
  have hS' : S * house ((a : 𝓞 F) : F) ≤ S * (R + μ) := mul_le_mul_of_nonneg_left ha hS
  have key : 2 * d * μ * g ≤ 2 * d * μ * (2 * S) := by
    rw [hR] at htrAux hS'
    have h1 : S * μ * 1 ≤ S * μ * d := mul_le_mul_of_nonneg_left hd1Aux (mul_nonneg hS hμ0.le)
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

end House

theorem basisFinrankTraceEq : NumFieldBasisCond_4 := by
  intro F _ _ ω hω
  refine ⟨fun k => basisFinrank ω k, fun j k => ?_, basisFinrankEqOne ω, basisFinrankEqRepr ω, fun k => ?_,
    fun δ hδ k => basisFinrankEq_2 ω δ hδ k⟩
  · rw [← basisFinrankEq]
    exact traceEq_29 ω k j
  · refine houseLeMul_2 _ _ (Real.exp_pos _).le fun a => ?_
    rw [traceEqRepr_2]
    have h := hω.hReprLeExpLog a k
    push_cast
    exact h

end Arithmetic.AllDegreesForm

end
end
