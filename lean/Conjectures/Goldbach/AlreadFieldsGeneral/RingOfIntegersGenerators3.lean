import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeWeightedDegrees

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M13919 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明共轭绝对值恒等式。 -/
private theorem houseEq_3 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound_4 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← houseEq_3 z]
  exact house_add_le x (-z)
/-- 化简后证明TraceHouseCond。 -/
private theorem arithAllDegreesFormMap : TraceHouseCond (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩
/-- 整理多项式得TraceHouseCond。 -/
private theorem addMulMapAddMap {x z : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
/-- 整理多项式得TraceHouseCond。 -/
private theorem subMulMapSubMap {x z : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 整理多项式得TraceHouseCond。 -/
private theorem arithAllDegreesFormMap_2 {x : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    TraceHouseCond (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring
/-- 由TraceHouseCond构造idealAux_31。 -/
private def idealAux_31 (y : F) : Ideal (𝓞 F) :=
  { carrier := {t | TraceHouseCond (id : 𝓞 F → 𝓞 F) ((t : F) * y)}, add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      push_cast
      rw [add_mul]
      exact addMulMapAddMap ha hb
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      push_cast
      rw [zero_mul]
      exact arithAllDegreesFormMap
    smul_mem' := by
      intro c t ht
      simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
      push_cast
      rw [mul_assoc]
      exact arithAllDegreesFormMap_2 ht c }
/-- 用反证法证明该结论。 -/
theorem houseAux : ArithAllDegreesFormCond_75 := by
  intro hlowAux F _ _ g R ε hR hε hValueNonneg_84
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
          subMulMapSubMap (arithAllDegreesFormMap_2 hValueNonneg_4 s) (arithAllDegreesFormMap_2 hη s₀)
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
      exact arithAllDegreesFormMap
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
/-- 改写后证明属于FractionalIdeal.dual。 -/
private lemma xMemFractionalIdeal_2 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := FractionalIdeal.mem_one_iff _ |>.mp ha
  obtain ⟨m, hm⟩ := hx b
  exact ⟨m, by simpa [Algebra.traceForm_apply] using hm.symm⟩
/-- 借助单调性证明判别式至少为一。 -/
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
/-- 借助单调性证明Algebra.norm的上界。 -/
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
/-- 由线性关系推出NumberFieldExpCond_7。 -/
theorem finrankFinrankPos_8 : NumberFieldExpCond_7 := by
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
  rw [← Real.exp_log hh, Real.exp_le_exp, logRootDiscriminant, ← neg_div, div_le_iff₀ hd]
  linarith
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open Matrix Submodule
open scoped InnerProductSpace
/-- 化简后证明WithLp.toLp恒等式。 -/
private lemma withLpEqSum {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]
/-- 用外延性验证属于span。 -/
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
/-- 整理多项式得两项为零。 -/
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
/-- 用反证法证明MatrixCondCond_10。 -/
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
/-- 逐点验证所需的r存在。 -/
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
/-- 逐点验证该结论。 -/
theorem submLinearMap : MatrixLinearIndependentCond_5 := by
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
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
namespace Arithmetic.AllDegreesForm
/-- 汇集code、inlDerivative等数据。 -/
structure CodeDenominatorFiniteCodeData : Prop where
  code : NumberFieldIndicatorEq_2
  inlDerivative : NumberFieldFinrankCond_59
  denominator : NumberFieldLogCond_2
  finite : NumberFieldHouseCond_2
  infinite : NumberFieldFinrankCond_50
  kernel : MatrixMulVecCond
  matrixCard : ArithAllDegreesFormCond_26
  dualAux_3 : NumberFieldHouseCond
  extend : NumberFieldExpCond_4
  value : NumberFieldValueCond
  generators : ArithAllDegreesFormCond_25
  mvPolyNorm : ArithAllDegreesFormCond_32
  conductor : NumberFieldSurjectiveCond
  maximal : IdealMvPolyCond_19
  codeAux : ArithAllDegreesFormCond_22
  power : ArithAllDegreesFormCond_27
  symbol : ArithAllDegreesFormCond_31
  codeAux_2 : ArithAllDegreesFormCond_30
  suppIdeal : ArithAllDegreesFormCond_23
  codeAux_3 : NumberFieldHouseCond_3
  normal : NumberFieldMvPolyCond_44
  inverse : MvPolyMvPolyCond_2
  parameter : NumberFieldMvPolyCond_38
  small : ArithAllDegreesFormCond_50
  monomial : MvPolyDegreeCond
  shift : ArithAllDegreesFormCond_47
  order : RankInjOnCond
  flag : ArithAllDegreesFormCond_39
  hkConstantCoeff : NumberFieldFinProdFinEquivCond
  presentation : ArithAllDegreesFormCond_24
  data : ArithAllDegreesFormCond_20
/-- 由mvPolyNorm推出该结论。 -/
theorem dualValue_2 (h : CodeDenominatorFiniteCodeData) : NumberFieldIndicatorEq :=
  have mvPolyNorm := h.mvPolyNorm h.dualAux_3 h.value
  h.data (h.presentation (h.matrixCard h.code h.inlDerivative h.denominator h.finite h.infinite h.kernel)
      h.code h.extend) h.value
    mvPolyNorm h.codeAux_3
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
/-- 由hd推出维数为正。 -/
private lemma valuePos_124 : 0 < finrankExp F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp
  exact mul_pos (mul_pos two_pos (pow_pos hd 2)) (Real.exp_pos _)
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeR_2 {x : F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w x ≤ R) : house x ≤ R := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hR).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)
/-- 由preimage推出house。 -/
private lemma houseBound_30 (R : ℝ) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  refine ((Embeddings.finite_of_norm_le F ℂ R).preimage
    (RingOfIntegers.coe_injective.injOn)).subset fun x hx => ?_
  exact ⟨RingOfIntegers.isIntegral_coe x, fun φ => (norm_embedding_le_house _ φ).trans hx⟩
omit [NumberField F] in
/-- 化简后证明normAtPlace的上界。 -/
private lemma normAtPlaceBound_2 (w : InfinitePlace F) (x y : mixedSpace F) :
    normAtPlace w y ≤ normAtPlace w x + normAtPlace w (x - y) := by
  rcases isReal_or_isComplex w with hw | hw
  · simp only [normAtPlace_apply_of_isReal hw, Prod.fst_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.1 ⟨w, hw⟩) (x.1 ⟨w, hw⟩ - y.1 ⟨w, hw⟩)
  · simp only [normAtPlace_apply_of_isComplex hw, Prod.snd_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.2 ⟨w, hw⟩) (x.2 ⟨w, hw⟩ - y.2 ⟨w, hw⟩)
omit [NumberField F] in
/-- 改写后证明normAtPlace的上界。 -/
private lemma normAtPlaceStrictBound {ρ : ℝ≥0} {x : mixedSpace F}
    (hx : x ∈ convexBodyLT F fun _ => ρ) (w : InfinitePlace F) : normAtPlace w x < ρ := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    simpa using Set.mem_univ_pi.1 hx.1 ⟨w, hw⟩
  · rw [normAtPlace_apply_of_isComplex hw]
    simpa using Set.mem_univ_pi.1 hx.2 ⟨w, hw⟩
omit [NumberField F] in
/-- 改写后证明属于convexBodyLT。 -/
private lemma convexBodyLTGt {ρ : ℝ≥0} {x : mixedSpace F}
    (h : ∀ w : InfinitePlace F, normAtPlace w x < ρ) : x ∈ convexBodyLT F fun _ => ρ := by
  refine ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.2]
    exact h w.1
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.2]
    exact h w.1
open scoped Classical in
/-- 改写后证明volume恒等式。 -/
private lemma volumeEqConvexBodyLTFactor_2 (ρ : ℝ≥0) :
    volume (convexBodyLT F fun _ => ρ) = convexBodyLTFactor F * (ρ : ℝ≥0∞) ^ finrank ℚ F := by
  rw [convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow]
/-- 由线性关系推出维数的上界。 -/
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
/-- 分情形证明该结论。 -/
theorem valuePosKey : NumberFieldFinrankExpCond := by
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
/-- 由valuePosKey推出该结论。 -/
theorem arithAllDegreesForm_25 : NumberFieldFinrankExpCond := valuePosKey
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module InfinitePlace
/-- 按条件分段定义embeddingAux_4。 -/
private def embeddingAux_4 {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : ℝ :=
  if (j : ℕ) = 0 then (w.embedding x).re else (w.embedding x).im
/-- 化简后证明差恒等式。 -/
private lemma embeddingEq_4 {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x y : F) : embeddingAux_4 w j (x - y) = embeddingAux_4 w j x - embeddingAux_4 w j y := by
  unfold embeddingAux_4
  split_ifs <;> simp [map_sub]
/-- 改写后证明embeddingAux_4的上界。 -/
private lemma embeddingBound {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : |embeddingAux_4 w j x| ≤ w x := by
  rw [← norm_embedding_eq]
  unfold embeddingAux_4
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _
/-- 分情形证明乘积的上界。 -/
private lemma mulStrictBound_8 {F : Type} [Field F]
    (w : InfinitePlace F) (x : F) (r : ℝ) (hr : 0 < r) (h : ∀ j, |embeddingAux_4 w j x| < r) :
    w x < 2 * r := by
  have hreCore : |(w.embedding x).re| < r := by
    simpa [embeddingAux_4] using h ⟨0, mult_pos⟩
  have himAux : |(w.embedding x).im| < r := by
    by_cases hw : w.IsReal
    · rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, abs_zero]
      exact hr
    · have h1 : 1 < w.mult := by simp [mult, hw]
      simpa [embeddingAux_4] using h ⟨1, h1⟩
  rw [← norm_embedding_eq]
  linarith [Complex.norm_le_abs_re_add_abs_im (w.embedding x)]
/-- 逐步推得绝对范数的上界。 -/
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
/-- 由线性关系推出差小于一。 -/
private lemma subLtOne_3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith
/-- 用反证法证明该结论。 -/
theorem infinitePlaceMult_9 : NumberFieldIdealCond_7 := by
  intro F _ _ I ρ hI hρ
  classical
  set S := {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} with hS
  set P := ∏ w, ρ w ^ w.mult with hPdef
  set N : ℝ := (Ideal.absNorm I : ℝ) with hXEq_2
  have hd : 0 < finrank ℚ F := finrank_pos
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
  set K := ⌊2 / t⌋₊ with hLogEq_4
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
/-- 验证该结论。 -/
theorem arithAllDegreesForm_20 : NumberFieldIdealCond_7 := infinitePlaceMult_9
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 由preimage推出house。 -/
private theorem houseBound_26 (B : ℝ) : {s : 𝓞 F | house (s : F) ≤ B}.Finite := by
  refine ((NumberField.Embeddings.finite_of_norm_le F ℂ B).preimage
    (fun _ _ _ _ h => RingOfIntegers.coe_injective h)).subset fun s hs => ?_
  exact ⟨s.isIntegral_coe, fun φ => (norm_embedding_le_house _ φ).trans hs⟩
/-- 改写后证明共轭绝对值的上界。 -/
private theorem numberFieldBound (x y : F) : house (x - y) ≤ house x + house y := by
  rw [sub_eq_add_neg]
  refine (house_add_le _ _).trans (le_of_eq ?_)
  simp only [house, map_neg, norm_neg]
/-- 整理多项式得TraceHouseCond。 -/
private theorem differenceTraceClosed {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 分情形证明该结论。 -/
theorem houseKey : NumberFieldHouseCond_4 := by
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
    · convert differenceTraceClosed hlt hlt0 using 1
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
/-- 分情形证明MatrixMulVecCond_2。 -/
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
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
namespace Arithmetic.AllDegreesForm
open Matrix
/-- 用外延性验证MatrixCond_28。 -/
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
/-- 由submLinearMap推出MatrixMulVecCond。 -/
theorem singleHkMatrixCast : MatrixMulVecCond :=
  euclideanSpaceWithLp submLinearMap singleHk
    matrixCast_9
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F] in
/-- 化简后证明差恒等式。 -/
private lemma aevalEq_88 {r : ℕ} (s : Fin r → 𝓞 F) (a b : Finset (Fin r) → ℤ) :
    valueAux s (a - b) = valueAux s a - valueAux s b := by
  simp only [valueAux, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
/-- 化简后证明phaseAux恒等式。 -/
private lemma phaseEqProd {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 按条件分段定义polynomialMvPoly_43。 -/
private def polynomialMvPoly_43 {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (c : Finset (Fin r) → ℤ) :
    Finset (Fin r') → ℤ :=
  fun L => ∑ J, ∑ K ∈ J.powerset, if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0
omit [NumberField F] in
/-- 整理多项式得valueAux恒等式。 -/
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
/-- 整理多项式得polynomialMvPoly_43的上界。 -/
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
/-- 由线性关系推出所需的c存在。 -/
private lemma valEqExp {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (Λ ℓ : ℝ) (hEval6 : NumberFieldLiftValueHouseData s Λ) (hs : ∀ i, s' (e i) = s i + v i)
    (hℓ : 1 ≤ ℓ) (hΛ : ℓ * r' ≤ Λ) (hvAux : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) (x : 𝓞 F) :
    ∃ c, valueAux s' c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := by
  obtain ⟨c, hcx, hc⟩ := hEval6.lift x
  refine ⟨polynomialMvPoly_43 e v c, by rw [valueEq_22 s s' e v hs, hcx], fun L => ?_⟩
  have hrrCore : (r : ℝ) ≤ r' := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hMulBound_27 : ℓ * r ≤ ℓ * r' := mul_le_mul_of_nonneg_left hrrCore (by linarith)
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
/-- 由线性关系推出NumberFieldExpCond_4。 -/
theorem hsHr : NumberFieldExpCond_4 := by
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
/-- 逐步推得Algebra.trace的上界。 -/
private lemma traceFinrank (β : F) :
    |((Algebra.trace ℚ F β : ℚ) : ℝ)| ≤ finrank ℚ F * house β := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := β)
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ β‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ β‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house β :=
        Finset.sum_le_sum fun σ _ ↦ norm_embedding_le_house β σ.toRingHom
    _ = finrank ℚ F * house β := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
/-- 改写后证明和式恒等式。 -/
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
/-- 化简后证明phaseAux恒等式。 -/
private lemma emptyEq {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    phaseAux (fun i ↦ φ (s i : F)) ∅ J = φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [phaseAux, map_prod]
/-- 化简后证明valueAux恒等式。 -/
private lemma valueEqEval_2 {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    φ ((valueAux s c : 𝓞 F) : F) = ∑ J, (c J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [valueAux, map_sum, map_mul, map_intCast]
/-- 由多项式不等式推出NumberFieldValueCond。 -/
theorem hbFrame : NumberFieldValueCond := by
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

/- P.M96562 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquiv
open NumberField Module MvPolynomial
section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 逐点定义univImage_2。 -/
def univImage_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
/-- 用外延性验证属于univImage_2。 -/
lemma univImageMembership {k : ℕ} {μ : Fin r →₀ ℕ} (h : ∀ i, μ i ≤ k) : μ ∈ univImage_2 r k := by
  refine Finset.mem_image.2 ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp
/-- 化简后证明基数的上界。 -/
lemma univImageLePow (k : ℕ) : (univImage_2 r k).card ≤ (k + 1) ^ r := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]
/-- 改写后证明μ.degree恒等式。 -/
lemma finsuppEqSum_3 (μ : Fin r →₀ ℕ) : μ.degree = ∑ i, μ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
/-- 化简后证明共轭绝对值为零。 -/
private lemma houseEqZero_5 : house (0 : F) = 0 := by simp [house]
/-- 化简后证明共轭绝对值为一。 -/
private lemma houseEqOne_4 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
/-- 改写后证明supportHouse_3恒等式。 -/
private lemma houseEq_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F} {S : Finset (Fin r →₀ ℕ)}
    (h : η.support ⊆ S) :
    supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset h (fun μ _ hμ => ?_)
  rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
/-- 由sum_nonneg推出supportHouse_3非负。 -/
lemma valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 分情形证明指数的上界。 -/
lemma houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (μ : Fin r →₀ ℕ) :
    house (η.coeff μ) * Real.exp (ℓ * μ.degree) ≤ supportHouse_3 ℓ η := by
  by_cases hμ : μ ∈ η.support
  · exact Finset.single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hμ
  · rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
    exact valueNonneg_41 ℓ η
/-- 改写后证明和式的上界。 -/
lemma addBound_36 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η + η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  classical
  rw [houseEq_4 ℓ (support_add (p := η) (q := η')),
    houseEq_4 ℓ (Finset.subset_union_left (s₁ := η.support) (s₂ := η'.support)),
    houseEq_4 ℓ (Finset.subset_union_right (s₁ := η.support) (s₂ := η'.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 改写后证明supportHouse_3恒等式。 -/
lemma unfoldSupportNegEq (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  unfold supportHouse_3
  rw [support_neg]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_neg]
  congr 1
  simp [house]
/-- 改写后证明差的上界。 -/
lemma subLeAdd_2 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η - η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ η']
  exact addBound_36 ℓ η (-η')
/-- 化简后证明supportHouse_3为零。 -/
private lemma supportHouseEqZero (ℓ : ℝ) : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]
/-- 用归纳法证明和式的上界。 -/
lemma sumBound_13 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportHouseEqZero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 改写后证明supportHouse_3的上界。 -/
lemma monomialLeHouse (ℓ : ℝ) (μ : Fin r →₀ ℕ) (x : F) :
    supportHouse_3 ℓ (monomial μ x) ≤ house x * Real.exp (ℓ * μ.degree) := by
  classical
  rw [houseEq_4 ℓ (support_monomial_subset (s := μ) (a := x)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
/-- 改写后证明supportHouse_3的上界。 -/
lemma mvPolyLeHouse (ℓ : ℝ) (x : F) : supportHouse_3 ℓ (C x : MvPolynomial (Fin r) F) ≤ house x := by
  rw [C_apply]
  refine (monomialLeHouse ℓ 0 x).trans ?_
  simp
/-- 改写后证明supportHouse_3至多为一。 -/
lemma mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have := mvPolyLeHouse (r := r) ℓ (1 : F)
  rw [houseEqOne_4] at this
  simpa using this
/-- 改写后证明supportHouse_3的上界。 -/
lemma supportHouseLeExp_2 (ℓ : ℝ) (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
  have := monomialLeHouse (r := r) ℓ (Finsupp.single i 1) (1 : F)
  rw [houseEqOne_4, one_mul] at this
  simpa [X, Finsupp.degree_single] using this
/-- 整理多项式得乘积的上界。 -/
lemma mulBoundAux_10 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η * η') ≤ supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by
  classical
  have h : η * η' = ∑ a ∈ η.support, ∑ b ∈ η'.support, monomial (a + b) (η.coeff a * η'.coeff b)
      := by
    conv_lhs => rw [as_sum η, as_sum η']
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [h]
  refine (sumBound_13 ℓ _ _).trans ?_
  unfold supportHouse_3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (monomialLeHouse ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  have h1 := house_mul_le (η.coeff a) (η'.coeff b)
  have h2 := Real.exp_pos (ℓ * a.degree)
  have h3 := Real.exp_pos (ℓ * b.degree)
  calc house (η.coeff a * η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ * b.degree))
      ≤ house (η.coeff a) * house (η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ *
          b.degree)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring
/-- 用归纳法证明幂的上界。 -/
lemma powBoundAux_62 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (η ^ k) ≤ supportHouse_3 ℓ η ^ k := by
  induction k with
  | zero => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ η))
/-- 由mulBoundAux_10推出乘积的上界。 -/
lemma supportHouseLeHouse (ℓ : ℝ) (x : F) (η : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (C x * η) ≤ house x * supportHouse_3 ℓ η :=
  (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right (mvPolyLeHouse ℓ x) (valueNonneg_41 ℓ η))
/-- 逐步推得supportHouse_3的上界。 -/
lemma supportHouseLePow_2 (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) (hP : DegreeOfCoeffCond ℓ k P
    B) :
    supportHouse_3 ℓ (map (Int.castRingHom F) P) ≤ (k + 1) ^ r * B := by
  classical
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hP.2 0)
  have hsub : (map (Int.castRingHom F) P).support ⊆ univImage_2 r k := by
    intro μ hμ
    have hμ' : μ ∈ P.support := support_map_subset _ _ hμ
    exact univImageMembership fun i => (monomial_le_degreeOf i hμ').trans (hP.1 i)
  rw [houseEq_4 ℓ hsub]
  calc ∑ μ ∈ univImage_2 r k, house ((map (Int.castRingHom F) P).coeff μ) * Real.exp (ℓ * μ.degree)
      ≤ ∑ _μ ∈ univImage_2 r k, B := Finset.sum_le_sum fun μ _ => by
        rw [coeff_map, eq_intCast, house_intCast]
        simpa [Int.cast_abs] using hP.2 μ
    _ = (univImage_2 r k).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k + 1) ^ r * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast univImageLePow k
/-- 用归纳法证明乘积的上界。 -/
lemma prodBound_2 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ S, f i) ≤ ∏ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))
/-- 改写后证明求值的上界。 -/
lemma aevalLeSupport_2 (ℓ : ℝ) (R : MvPolynomial (Fin r) F) (g : Fin r → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (aeval g R) ≤ ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (g i) ^ ν i := by
  classical
  conv_lhs => rw [as_sum R]
  rw [map_sum]
  refine (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine (supportHouseLeHouse ℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (prodBound_2 ℓ _ _).trans (Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _)
    (fun i _ => powBoundAux_62 ℓ _ _))
end Norm
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 以求和定义icoAux_7。 -/
def icoAux_7 (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico m (2 * m), x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : R)
/-- 化简后证明系数为零。 -/
private lemma mvPolyEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
    simp
/-- 化简后证明系数恒等式。 -/
private lemma coeffEq_70 (μ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := by simp
/-- 化简后证明icoAux_7恒等式。 -/
lemma icoEq {S : Type} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (icoAux_7 m x) = icoAux_7 m (φ x) := by
  simp [icoAux_7, map_sum, map_mul, map_pow, map_sub, map_one, map_natCast]
/-- 分情形证明DegreeCoeffCond。 -/
lemma coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0) (hg : DegreeCoeffCond b g
    0) :
    DegreeCoeffCond (a + b) (f * g) 0 := by
  classical
  intro μ hμ
  rw [coeff_mul, mvPolyEqZero_18]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hd : x.1.degree + x.2.degree = μ.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf x.1 h1, mvPolyEqZero_18, zero_mul]
  · have h2 : x.2.degree < b := by omega
    rw [hg x.2 h2, mvPolyEqZero_18,         mul_zero]
/-- 化简后证明DegreeCoeffCond。 -/
private lemma absurdNotLtZero_2 {a : ℕ} {f : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond a (f * g) 0 := by
  have h0 : DegreeCoeffCond 0 g 0 := fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  simpa using coeffMulSumEqZero hf h0
/-- 改写后证明DegreeCoeffCond。 -/
private lemma sumMembership_44 {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ S, DegreeCoeffCond a (f i) 0) : DegreeCoeffCond a (∑ i ∈ S, f i) 0 := by
  intro μ hμ
  rw [coeff_sum, mvPolyEqZero_18]
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi μ hμ, mvPolyEqZero_18]
/-- 用归纳法证明DegreeCoeffCond。 -/
lemma degreeFinsupp_2 {f : MvPolynomial (Fin r) R} (hf : constantCoeff f = 0) (k : ℕ) : DegreeCoeffCond k (f
    ^ k) 0 := by
  have h1 : DegreeCoeffCond 1 f 0 := by
    intro μ hμ
    have : μ.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff μ).mp this, ← constantCoeff_eq, hf, mvPolyEqZero_18]
  induction k with
  | zero => exact fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih h1
/-- 整理多项式得DegreeCoeffCond。 -/
lemma icoAux_5 (m : ℕ) {x : MvPolynomial (Fin r) R} (hx : constantCoeff x = 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) 0 := by
  rw [icoAux_7, Finset.sum_mul]
  apply sumMembership_44
  intro k hk
  have hmkCore : m ≤ k := (Finset.mem_Ico.mp hk).1
  have hpowA : x ^ k = x ^ m * x ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmkCore]
  rw [hpowA]
  have : x ^ m * x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial
      (Fin r) R) * g =
      x ^ m * (x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin
          r) R) * g) := by
    ring
  rw [this]
  exact absurdNotLtZero_2 (degreeFinsupp_2 hx m) _
/-- 由整数约束推出DegreeCoeffCond。 -/
lemma icoAux_8 (m : ℕ) (hm : 1 ≤ m) {x : MvPolynomial (Fin r) R} (hx :
    constantCoeff x = 1)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) g := by
  have hsplit : (1 : MvPolynomial (Fin r) R) = ∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) +
      icoAux_7 m x := by
    have h := add_pow x (1 - x) (2 * m - 1)
    rw [add_sub_cancel, one_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
    rw [icoAux_7, Finset.sum_range_add_sum_Ico
      (fun k => x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R))
      (by omega : m ≤ 2 * m)]
    exact h
  have hy : constantCoeff (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  have hlowAux : DegreeCoeffCond m ((∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g) 0
          := by
    rw [Finset.sum_mul]
    apply sumMembership_44
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have hpowA : (1 - x) ^ (2 * m - 1 - k) = (1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowA]
    have : x ^ k * ((1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m)) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g = (1 - x) ^ m * (x ^ k *
        (1 - x) ^ (2 * m - 1 - k - m) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g) := by
            ring
    rw [this]
    exact absurdNotLtZero_2 (degreeFinsupp_2 hy m) _
  intro μ hμ
  have h := hlowAux μ hμ
  have hg : g = (∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g +
      icoAux_7 m x * g := by
    rw [← add_mul, ← hsplit, one_mul]
  conv_rhs => rw [hg]
  rw [coeffEq_70, h, mvPolyEqZero_18, zero_add]
/-- 用归纳法证明求值恒等式。 -/
lemma powerSeriesEqEval (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    constantCoeff (aeval (fun i => C (p i) + X i) f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X, map_add, constantCoeff_C, constantCoeff_X,
        (add_zero)]
/-- 由整数约束推出icoAux_7的上界。 -/
lemma icoLeMul (m : ℕ) {x : MvPolynomial (Fin r) R} (i : Fin r) (hx : x.degreeOf
    i ≤ 1) :
    (icoAux_7 m x).degreeOf i ≤ 2 * m - 1 := by
  classical
  have hsub : (1 - x).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i 1 x).trans ?_
    rw [← C_1, degreeOf_C]
    omega
  rw [icoAux_7, degreeOf_le_iff]
  intro μ hμ
  obtain ⟨k, hk, realAux_88⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  have hk2Aux : k < 2 * m := (Finset.mem_Ico.mp hk).2
  have htermA : (x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r)
      R)).degreeOf i
      ≤ 2 * m - 1 := by
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [← map_natCast C, degreeOf_C, add_zero]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 := (degreeOf_pow_le i x k).trans (Nat.mul_le_mul_left k hx)
    have h2 := (degreeOf_pow_le i (1 - x) (2 * m - 1 - k)).trans (Nat.mul_le_mul_left _ hsub)
    omega
  exact (monomial_le_degreeOf i realAux_88).trans htermA
end ExpSr
section Trace
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明范数的上界。 -/
private lemma normLeHouse_6 (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  have := Finset.le_sup' (f := fun φ : F →+* ℂ => ‖φ x‖₊) (Finset.mem_univ φ)
  exact_mod_cast this
/-- 借助单调性证明Algebra.trace的上界。 -/
lemma traceLeFinrank (x : F) : |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x)
  have h1 : |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ := by
    rw [Complex.norm_ratCast]
  rw [h1, show ((Algebra.trace ℚ F x : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F x) from rfl, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x := by
        gcongr with σ
        exact normLeHouse_6 σ.toRingHom x
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ F ℂ, nsmul_eq_mul]
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ => ‖φ (q : F)‖₊) ≤ ‖(q : ℂ)‖₊ := by
    apply Finset.sup'_le
    intro φ _
    rw [map_ratCast]
  have h2 : ((‖(q : ℂ)‖₊ : NNReal) : ℝ) = |(q : ℝ)| := by
    rw [coe_nnnorm, Complex.norm_ratCast]
  rw [← h2]
  exact_mod_cast this
/-- 改写后证明该结论。 -/
lemma linearMapEqFinBasis (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
  rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ)]
  rfl
open Classical in
/-- 分情形证明和式恒等式。 -/
lemma sumEq_113 (b b' : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (σ τ : F →ₐ[ℚ] ℂ) :
    ∑ i, τ (b' i) * σ (b i) = if τ = σ then 1 else 0 := by
  let M : Matrix (Fin (finrank ℚ F)) (F →ₐ[ℚ] ℂ) ℂ := Matrix.of fun i σ => σ (b' i)
  let N : Matrix (F →ₐ[ℚ] ℂ) (Fin (finrank ℚ F)) ℂ := Matrix.of fun σ j => σ (b j)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N, Matrix.of_apply]
    have := linearMapEqFinBasis (F := F) (b' i * b j)
    simp only [map_mul] at this
    rw [← this, h i j]
    split_ifs <;> simp
  have e : Fin (finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ F ℂ])
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hMN
  have := congrFun (congrFun hNM σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [M, N, Matrix.of_apply] at this
  rw [show (∑ i, τ (b' i) * σ (b i)) = ∑ i, σ (b i) * τ (b' i) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, this]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp [hστ, Ne.symm hστ]
/-- 化简后证明logRootDiscriminant非负。 -/
lemma valueNonneg_48 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using this
/-- 由多项式不等式推出logAux_4非负。 -/
lemma valueNonneg_71 : 0 ≤ logAux_4 F := by
  unfold logAux_4 finrankExp
  have h0 := valueNonneg_48 (F := F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp h0
  have : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by
    have : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  have := Real.log_nonneg this
  linarith
/-- 改写后证明对数非负。 -/
lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity
/-- 由整数约束推出indicator2的上界。 -/
lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega
/-- 由线性关系推出维数的上界。 -/
lemma finrankLeExp : (finrank ℚ F : ℝ) ≤ Real.exp (indicator2 F) := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicator2 F :=
    Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega)
  have h3 : (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := by exact_mod_cast h1.trans h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := h3
    _ ≤ Real.exp 1 ^ indicator2 F := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (indicator2 F) := by rw [← Real.exp_nat_mul, mul_one]
end Trace
end Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquiv
end
end

/- P.M70324 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial TraceMulEqOneCommOfEquiv
section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 逐点验证求值恒等式。 -/
private lemma shiftEqAlgebraMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin r → A)
    (f : MvPolynomial (Fin r) A) :
    map φ (aeval (fun i => C (p i) + X i) f) = aeval (fun i => C (φ (p i)) + X i) (map φ f) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext x : 1; simp [algebraMap_eq]
  · funext i; simp
omit [NumberField F] in
/-- 逐点验证map恒等式。 -/
private lemma algebraMapEqAeval_17 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) =
      aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (Int.castRingHom F) P) := by
  rw [mvPolyAux_25, aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeN_2 (n : ℕ) : house (n : F) ≤ n := by
  have := house_intCast (K := F) (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]; simp
end Main
section ProjectiveVarietiesMeasurableSet
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 用外延性验证map。 -/
private lemma toRingHomEq_6 (σ : F →ₐ[ℚ] ℂ) (Ψ : MvPolynomial (Fin r) F) (Q : MvPolynomial (Fin
    r) ℚ)
    (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν)) :
    map σ.toRingHom (map (algebraMap ℚ F) Q) = ∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ := by
  ext ν
  rw [coeff_map, coeff_map, coeff_sum, hQc]
  simp only [coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, eq_ratCast, linearMapEqFinBasis]
  rfl
/-- 改写后证明eval₂恒等式。 -/
private lemma evalEqAeval_26 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r)
    ℤ) :
    eval₂ (τ.toRingHom.comp (Int.castRingHom F)) (fun j => σ ((s j : 𝓞 F) : F)) P =
      σ ((aeval s P : 𝓞 F) : F) := by
  have h := eval₂_comp_left (σ.toRingHom.comp (algebraMap (𝓞 F) F)) (algebraMap ℤ (𝓞 F)) s P
  rw [aeval_def]
  have h2 : (σ.toRingHom.comp (algebraMap (𝓞 F) F)).comp (algebraMap ℤ (𝓞 F)) =
      τ.toRingHom.comp (Int.castRingHom F) := RingHom.ext_int _ _
  rw [h2] at h
  exact h.symm
open Classical in
/-- 改写后证明和式恒等式。 -/
private lemma constantCoeffEq_17 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c
        i)) :
    constantCoeff (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i)
      (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0
          := by
  classical
  rw [powerSeriesEqEval, eval_map,
    ← sumEq_113 (fun i => ((valueAux s (c i) : 𝓞 F) : F)) b' hSpanGtWithLp σ τ]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalEqAeval_26, aevalAux_95]
  rfl
omit [NumberField F] in
/-- 改写后证明和式恒等式。 -/
private lemma aevalEqMonomial_3 (σ : F →+* ℂ) (p : Fin r → F) (a : (Fin r →₀ ℕ) → F) (S : Finset (Fin
    r →₀ ℕ)) :
    aeval (fun i => C (σ (p i)) + X i) (map σ (∑ μ ∈ S, C (a μ) * ∏ i, (X i - C (p i)) ^ μ i)) =
      ∑ μ ∈ S, monomial μ (σ (a μ)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [map_mul, map_prod, map_pow, map_sub, map_X, map_C, aeval_X, aeval_C, algebraMap_eq,
    (add_sub_cancel_left)]
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i; simp
/-- 用反证法证明系数恒等式。 -/
private lemma aevalEqCoeff_8 (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c i))
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)
    (Q : MvPolynomial (Fin r) ℚ) (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν))
    (μ : Fin r →₀ ℕ) (hμ : μ.degree < m) :
    (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (algebraMap ℚ F) Q)).coeff μ =
      ((η.coeff μ : 𝓞 F) : F) := by
  classical
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply σ.toRingHom.injective
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial (Fin r) ℂ →+* MvPolynomial (Fin r) ℂ,
      T = (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i) :
        MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ).toRingHom := ⟨_, rfl⟩
  have h1 : σ.toRingHom ((aeval (fun i => C ((s i : 𝓞 F) : F) + X i)
      (map (algebraMap ℚ F) Q)).coeff μ) = (T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ)).coeff μ := by
    rw [← coeff_map, shiftEqAlgebraMap, toRingHomEq_6 σ Ψ Q hQc, hT]
    rfl
  have h2 : T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ) = ∑ τ : F →ₐ[ℚ] ℂ,
      icoAux_7 m (T (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) *
        T (map τ.toRingHom (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hΨ, map_mul, map_mul, icoEq, icoEq]
  have hcc : ∀ τ : F →ₐ[ℚ] ℂ, constantCoeff (T (map τ.toRingHom
      (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0 := by
    intro τ
    rw [hT]
    exact constantCoeffEq_17 σ τ s c b' hSpanGtWithLp Pi aevalAux_95
  rw [h1, h2, coeff_sum, Finset.sum_eq_single σ]
  · rw [icoAux_8 m hm (by rw [hcc]; simp) _ μ hμ, hT]
    erw [aevalEqMonomial_3 σ.toRingHom (fun i => ((s i : 𝓞 F) : F)) (fun μ => ((η.coeff μ : 𝓞 F) :
        F))]
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : η.coeff μ = 0 := by
        by_contra h'
        exact h (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h', hμ⟩)
      simp [h0]
  · intro τ _ hτ
    rw [icoAux_5 m (by rw [hcc]; simp [hτ]) _ μ hμ]
    simp
  · intro h; exact absurd (Finset.mem_univ σ) h
end ProjectiveVarietiesMeasurableSet
section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 由整数约束推出乘积的上界。 -/
private lemma mulBoundAux_198 (m : ℕ) (s : Fin r → 𝓞 F) (b' : Fin (finrank ℚ F) → F)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (hPi : ∀ i j, (Pi i).degreeOf j ≤ 1)
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) :
    ∀ ν ∈ Ψ.support, ∀ i, ν i ≤ 3 * m := by
  have hCastRingHomEqBy : ∀ i, (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)).degreeOf i ≤ 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_le_iff]
    intro ν hν
    exact (monomial_le_degreeOf i (support_map_subset _ _ hν)).trans (hPi j i)
  have hCardEqBy_39 : ∀ i, (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i).degreeOf i ≤ m - 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun μ hμ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have h1 : ∀ j, ((X j - C ((s j : 𝓞 F) : F)) ^ μ j : MvPolynomial (Fin r) F).degreeOf i ≤ μ j
        := by
      intro j
      refine (degreeOf_pow_le _ _ _).trans ?_
      have : (X j - C ((s j : 𝓞 F) : F) : MvPolynomial (Fin r) F).degreeOf i ≤ 1 := by
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [degreeOf_C]; omega))
        rw [degreeOf_X]; split_ifs <;> omega
      calc μ j * _ ≤ μ j * 1 := Nat.mul_le_mul_left _ this
        _ = μ j := mul_one _
    calc ∑ j, _ ≤ ∑ j, μ j := Finset.sum_le_sum fun j _ => h1 j
      _ = μ.degree := (finsuppEqSum_3 μ).symm
      _ ≤ m - 1 := by have := (Finset.mem_filter.mp hμ).2; omega
  intro ν hν i
  rw [hΨ] at hν
  have h1 := (monomial_le_degreeOf i hν).trans (degreeOf_mul_le i _ _)
  have := icoLeMul m i (hCastRingHomEqBy i)
  have := hCardEqBy_39 i
  omega
/-- 清分母后证明和式的上界。 -/
private lemma supportHouseLeFinrank (ℓ G : ℝ) (hG : 0 < G) (b' : Fin (finrank ℚ F) → F)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ)
    (hPi : ∀ i, DegreeOfCoeffCond ℓ 1 (Pi i) (2 * G)) :
    supportHouse_3 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) ≤ 8 * finrank ℚ F * 2 ^ r := by
  refine (sumBound_13 _ _ _).trans ?_
  calc ∑ i, supportHouse_3 ℓ (C (b' i) * map (Int.castRingHom F) (Pi i))
      ≤ ∑ _i : Fin (finrank ℚ F), (4 / G) * (2 ^ r * (2 * G)) := by
        refine Finset.sum_le_sum fun i _ => (supportHouseLeHouse _ _ _).trans ?_
        have h1 := supportHouseLePow_2 (F := F) ℓ 1 (Pi i) (2 * G) (hPi i)
        have h2 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
        norm_num at h1
        exact mul_le_mul h2 h1 (valueNonneg_41 _ _) (div_nonneg (by norm_num) hG.le)
    _ = 8 * finrank ℚ F * 2 ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
/-- 由线性关系推出supportHouse_3的上界。 -/
private lemma supportHouseBound_30 (ℓ : ℝ) (m : ℕ) (hm : 1 ≤ m) (L : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (icoAux_7 m L) ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) := by
  have hIdealDistinct_7 := valueNonneg_41 ℓ L
  have hSupportHouseEq : supportHouse_3 ℓ (1 - L) ≤ 1 + supportHouse_3 ℓ L :=
    (subLeAdd_2 _ _ _).trans (by linarith [mvPolyLeOne_3 (F := F) (r := r) ℓ])
  have hValueNonnegEq_12 := valueNonneg_41 ℓ (1 - L)
  have htermA : ∀ k, supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
      ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) ≤
      supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
    intro k
    rw [← map_natCast (C : F →+* MvPolynomial (Fin r) F), mul_comm]
    refine (supportHouseLeHouse _ _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul ?_ (houseLeN_2 _) (house_nonneg _) (by positivity)
    refine (mulBoundAux_10 _ _ _).trans ?_
    exact mul_le_mul (powBoundAux_62 _ _ _) (powBoundAux_62 _ _ _) (valueNonneg_41 _ _)
      (pow_nonneg (valueNonneg_41 _ _) _)
  rw [icoAux_7]
  calc _ ≤ ∑ k ∈ Finset.Ico m (2 * m), supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) := sumBound_13 _ _ _
    _ ≤ ∑ k ∈ Finset.Ico m (2 * m),
        supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) :=
        Finset.sum_le_sum fun k _ => htermA k
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1 + 1),
        supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ = (supportHouse_3 ℓ L + supportHouse_3 ℓ (1 - L)) ^ (2 * m - 1) := (add_pow _ _ _).symm
    _ ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
/-- 由线性关系推出和式的上界。 -/
private lemma supportHouseLePow (ℓ B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (η : MvPolynomial (Fin r) (𝓞 F))
    (hη : DegreeHouseCond ℓ m η B) :
    supportHouse_3 ℓ (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤ m ^ r * (2 ^ m * B)
          := by
  refine (sumBound_13 _ _ _).trans ?_
  have hXs : ∀ i, supportHouse_3 ℓ (X i - C ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := by
    intro i
    refine (subLeAdd_2 _ _ _).trans ?_
    linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F), hsF i]
  have htermA : ∀ μ ∈ η.support.filter (fun μ => μ.degree < m),
      supportHouse_3 ℓ (C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        2 ^ m * B := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine (supportHouseLeHouse _ _ _).trans ?_
    have hprodA : supportHouse_3 ℓ (∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        (2 * Real.exp ℓ) ^ μ.degree := by
      rw [finsuppEqSum_3, ← Finset.prod_pow_eq_pow_sum]
      refine (prodBound_2 _ _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
        (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hXs i) _)
    calc house ((η.coeff μ : 𝓞 F) : F) * supportHouse_3 ℓ _
        ≤ house ((η.coeff μ : 𝓞 F) : F) * (2 * Real.exp ℓ) ^ μ.degree :=
          mul_le_mul_of_nonneg_left hprodA (house_nonneg _)
      _ = 2 ^ μ.degree * (house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)) := by
          rw [mul_pow, mul_comm ℓ, Real.exp_nat_mul]; ring
      _ ≤ 2 ^ m * B :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hμm.le) (hη μ hμm)
            (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by positivity)
  have hsub : η.support.filter (fun μ => μ.degree < m) ⊆ univImage_2 r (m - 1) := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine univImageMembership fun i => ?_
    have : μ i ≤ μ.degree := by
      rw [finsuppEqSum_3]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcard := (Finset.card_le_card hsub).trans (univImageLePow (r := r) (m - 1))
  rw [Nat.sub_add_cancel hm] at hcard
  calc _ ≤ ∑ _μ ∈ η.support.filter (fun μ => μ.degree < m), 2 ^ m * B := Finset.sum_le_sum htermA
    _ = (η.support.filter (fun μ => μ.degree < m)).card * (2 ^ m * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m ^ r * (2 ^ m * B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hB)
        exact_mod_cast hcard
/-- 由线性关系推出幂的上界。 -/
private lemma twoPowLeExpForProducts (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 由多项式不等式推出求值的上界。 -/
private lemma supportHouseLeExp_10 (m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (hℓ : 0 ≤ ℓ) (hMulBound_27 : ℓ * r ≤ Λ)
    (hr : (r : ℝ) ≤ Λ) (R : MvPolynomial (Fin r) F) (hR : R.support ⊆ univImage_2 r (3 * m))
    (hDegreeLeMul : ∀ ν ∈ R.support, ν.degree ≤ r * (3 * m)) (houseCoeff : ∀ ν, house (R.coeff ν) ≤ 1 / 2) :
    supportHouse_3 ℓ (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R) ≤ Real.exp (10 * m * Λ) := by
  refine (aevalLeSupport_2 _ _ _).trans ?_
  have hg : ∀ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := fun i => (addBound_36 _ _ _).trans
    (by linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F),
        hsF i])
  have lamAux_79 : 1 ≤ 2 * Real.exp ℓ := by linarith [Real.one_le_exp hℓ]
  have htermA : ∀ ν ∈ R.support, house (R.coeff ν) *
      ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))
          := by
    intro ν hν
    refine mul_le_mul (houseCoeff ν) ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (valueNonneg_41 _ _) _)
      (by norm_num)
    calc ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ ∏ i, (2 * Real.exp ℓ) ^ ν i :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (valueNonneg_41 _ _) _) fun i _ =>
            pow_le_pow_left₀ (valueNonneg_41 _ _) (hg i) _
      _ = (2 * Real.exp ℓ) ^ ν.degree := by rw [finsuppEqSum_3, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := pow_le_pow_right₀ lamAux_79 (hDegreeLeMul ν hν)
  have hcard : (R.support.card : ℝ) ≤ (3 * m + 1) ^ r := by
    exact_mod_cast (Finset.card_le_card hR).trans (univImageLePow _)
  have hA : ((3 * m + 1 : ℝ)) ^ r ≤ Real.exp (3 * m * r) := by
    rw [show (3 * m * r : ℝ) = r * (3 * m) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * m : ℝ)]) r
  have hB2 : (2 * Real.exp ℓ) ^ (r * (3 * m)) ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have := twoPowLeExpForProducts (r * (3 * m))
    calc (2 : ℝ) ^ (r * (3 * m)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ)
        ≤ Real.exp ((r * (3 * m) : ℕ)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (3 * m * r + 3 * m * (ℓ * r)) := by rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
          gcongr
  have hΛ : 0 ≤ Λ := le_trans (Nat.cast_nonneg r) hr
  calc ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i
      ≤ ∑ realAux_124 ∈ R.support, 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m)) := Finset.sum_le_sum htermA
    _ = R.support.card * (1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (3 * m * r) * (1 / 2 * Real.exp (3 * m * r + 3 * m * Λ)) := by
        gcongr
        exact hcard.trans hA
    _ ≤ Real.exp (3 * m * r) * Real.exp (3 * m * r + 3 * m * Λ) := by
        gcongr; linarith [(Real.exp_pos (3 * m * r + 3 * m * Λ)).le]
    _ = Real.exp (6 * m * r + 3 * m * Λ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (10 * m * Λ) := by
        gcongr
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
/-- 由多项式不等式推出维数的上界。 -/
private lemma finrankLeExp_2 (m : ℕ) (hm : 1 ≤ m) :
    (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m)) ≤
      Real.exp (30 * m ^ 3 * (r + indicator2 F)) := by
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDBound := finrankLeExp (F := F)
  have hD2Core : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast indicatorEqBound (F := F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hAddNeZero := twoPowLeExpForProducts r
  have hMulLtN := twoPowLeExpForProducts m
  have h32 := twoPowLeExpForProducts 5
  have ha : 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ Real.exp (5 + r + indicator2 F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F * 2 ^ r := by
      have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    calc 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ 2 ^ 5 * (2 ^ r * finrank ℚ F) := by nlinarith
      _ ≤ Real.exp 5 * (Real.exp r * Real.exp (indicator2 F)) := by
          gcongr
          · simpa using h32
      _ = Real.exp (5 + r + indicator2 F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hPowEqSubfield : (1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r) ^ (2 * m - 1) ≤
      Real.exp (2 * m * (5 + r + indicator2 F)) := by
    calc _ ≤ Real.exp (5 + r + indicator2 F) ^ (2 * m - 1) := pow_le_pow_left₀ (by positivity) ha _
      _ = Real.exp (((2 * m - 1 : ℕ) : ℝ) * (5 + r + indicator2 F)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 * m * (5 + r + indicator2 F)) := by
          gcongr
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (m * r) := by
    rw [show (m * r : ℝ) = r * m by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  calc (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))
      ≤ Real.exp (indicator2 F) * (Real.exp (2 * m * (5 + r + indicator2 F)) *
          (Real.exp (m * r) * Real.exp m)) := by
        gcongr
    _ = Real.exp (indicator2 F + 2 * m * (5 + r + indicator2 F) + m * r + m) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) := by
        gcongr
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hm2Aux : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
        have hmm : (m : ℝ) ≤ m ^ 3 := by nlinarith
        nlinarith
end PairComm
/-- 用反证法证明该结论。 -/
theorem eqZeroOrPosAbsurd_3 : ArithAllDegreesFormCond_30 := by
  intro hNF F _ _ r m s ℓ Λ B hP hB η hη
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun μ h => absurd h (Nat.not_lt_zero _), fun i => by simp, fun μ => ?_⟩
    have h0 : (0 : MvPolynomial (Fin r) ℤ).coeff μ = 0 := rfl
    rw [h0, Int.cast_zero, abs_zero, zero_mul]
    positivity
  obtain ⟨c, G, hG, ⟨-, b', hSpanGtWithLp, hb'⟩, hw⟩ := hP.frame
  have hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ := hP.normLeHeight
  have hlift := (hNF F r 1 1 m s ℓ (2 * G) (2 * G) hsF).2.2
  choose Pi hliftAux aevalAux_95 using fun i => hlift (c i) (hw i)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial (Fin r) F,
      Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
        ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin r) ℚ,
    Q = ∑ ν ∈ Ψ.support, monomial ν (Algebra.trace ℚ F (Ψ.coeff ν)) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin r) ℤ,
    P = ∑ ν ∈ Ψ.support, monomial ν (round (Algebra.trace ℚ F (Ψ.coeff ν))) := ⟨_, rfl⟩
  have hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν) := by
    intro ν
    rw [hQ, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero]
  have hPc : ∀ ν, P.coeff ν = round (Algebra.trace ℚ F (Ψ.coeff ν)) := by
    intro ν
    rw [hPdef, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero, round_zero]
  have hMulBoundEq_13 := mulBoundAux_198 m s b' Pi (fun i => (hliftAux i).1) η Ψ hΨ
  have hDegreeEqBy : ∀ ν ∈ Ψ.support, ν.degree ≤ r * (3 * m) := by
    intro ν hν
    rw [finsuppEqSum_3]
    calc ∑ i, ν i ≤ ∑ _i : Fin r, 3 * m := Finset.sum_le_sum fun i _ => hMulBoundEq_13 ν hν i
      _ = r * (3 * m) := by simp
  have hValueNonneg_25 := hP.size.1
  have hMulBound_27 := hP.size.2.1
  have hr : (r : ℝ) ≤ Λ := by
    linarith [hP.size.2.2, valueNonneg_71 (F := F), logNonneg_12 (F := F)]
  have hSupportHouseBound : supportHouse_3 ℓ Ψ ≤
      (1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B)) := by
    rw [hΨ]
    refine (mulBoundAux_10 _ _ _).trans (mul_le_mul ?_ (supportHouseLePow ℓ B hB m hm s hsF η hη)
      (valueNonneg_41 _ _) (by positivity))
    refine (supportHouseBound_30 ℓ m hm _).trans (pow_le_pow_left₀ (by
      have := valueNonneg_41 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)); positivity) ?_ _)
    linarith [supportHouseLeFinrank (F := F) (r := r) ℓ G hG b' hb' Pi hliftAux]
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial (Fin r) F,
    R = map (algebraMap ℚ F) Q - map (Int.castRingHom F) P := ⟨_, rfl⟩
  have houseCoeff : ∀ ν, R.coeff ν = ((Q.coeff ν - P.coeff ν : ℚ) : F) := by
    intro ν
    rw [hR, coeff_sub, coeff_map, coeff_map]
    push_cast
    rfl
  have hSupportEqBy_10 : R.support ⊆ Ψ.support := by
    intro ν hν
    by_contra h
    apply mem_support_iff.mp hν
    rw [houseCoeff, hQc, hPc, notMem_support_iff.mp h]
    simp
  have hHouseEqBy_7 : ∀ ν, house (R.coeff ν) ≤ 1 / 2 := by
    intro ν
    rw [houseCoeff]
    refine (houseBound_6 _).trans ?_
    rw [hPc, ← hQc]
    have := abs_sub_round (Q.coeff ν)
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h' ⊢
    exact h'
  have hTR := supportHouseLeExp_10 m s ℓ Λ hsF hValueNonneg_25 hMulBound_27 hr R
    (fun ν hν => univImageMembership (hMulBoundEq_13 ν (hSupportEqBy_10 hν))) (fun ν hν => hDegreeEqBy ν (hSupportEqBy_10 hν)) hHouseEqBy_7
  refine ⟨P, fun μ hμ => ?_, ⟨fun i => ?_, fun ν => ?_⟩⟩
  · have hcoe : (((η - mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) =
        (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R).coeff μ := by
      rw [coeff_sub, hR, map_sub, coeff_sub,
        aevalEqCoeff_8 m hm s c b' hSpanGtWithLp Pi aevalAux_95 η Ψ hΨ Q hQc μ hμ, ← algebraMapEqAeval_17, coeff_map]
      push_cast
      rfl
    rw [hcoe]
    exact (houseBound_5 _ _ _).trans hTR
  · rw [degreeOf_le_iff]
    intro ν hν
    refine (hMulBoundEq_13 ν ?_ i).trans (by omega)
    by_contra h
    apply mem_support_iff.mp hν
    rw [hPc, notMem_support_iff.mp h, map_zero, round_zero]
  · by_cases hν : ν ∈ Ψ.support
    · rw [hPc]
      have hq := traceLeFinrank (Ψ.coeff ν)
      have weierstrassCurve_31 : |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤
          |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)| + 1 / 2 := by
        have h1 := abs_sub_round (Algebra.trace ℚ F (Ψ.coeff ν))
        have h2 : |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ) -
            ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤ 1 / 2 := by
          have h1Core := (Rat.cast_le (K := ℝ)).mpr h1
          push_cast at h1Core
          exact h1Core
        have h3 := abs_sub_abs_le_abs_sub ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)
          ((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)
        rw [abs_sub_comm] at h3
        linarith
      have hN := (houseBound_5 ℓ Ψ ν).trans hSupportHouseBound
      have hexpAux : Real.exp (ℓ * ν.degree) ≤ Real.exp (3 * m * Λ) := by
        apply Real.exp_le_exp.mpr
        have h1 : (ν.degree : ℝ) ≤ r * (3 * m) := by exact_mod_cast hDegreeEqBy ν hν
        calc ℓ * ν.degree ≤ ℓ * (r * (3 * m)) := mul_le_mul_of_nonneg_left h1 hValueNonneg_25
          _ = 3 * m * (ℓ * r) := by ring
          _ ≤ 3 * m * Λ := by gcongr
      have hK := finrankLeExp_2 (F := F) (r := r) m hm
      have hE0 := Real.exp_pos (ℓ * ν.degree)
      have hH0 := house_nonneg (Ψ.coeff ν)
      calc |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| * Real.exp (ℓ * ν.degree)
          ≤ (finrank ℚ F * house (Ψ.coeff ν) + 1 / 2) * Real.exp (ℓ * ν.degree) :=
            mul_le_mul_of_nonneg_right (by linarith) hE0.le
        _ = finrank ℚ F * (house (Ψ.coeff ν) * Real.exp (ℓ * ν.degree)) +
            1 / 2 * Real.exp (ℓ * ν.degree) := by ring
        _ ≤ finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B))) +
            1 / 2 * Real.exp (3 * m * Λ) := by gcongr
        _ = (finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))) * B +
            1 / 2 * Real.exp (3 * m * Λ) := by ring
        _ ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (3 * m * Λ) := by
            gcongr
            linarith [Real.exp_pos (3 * m * Λ)]
    · rw [hPc, notMem_support_iff.mp hν, map_zero, round_zero, Int.cast_zero, abs_zero, zero_mul]
      positivity
end Arithmetic.AllDegreesForm
end
end

/- P.M70031 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial
variable {R : Type} [CommRing R] {r : ℕ}
/-- 组合各分量定义idealMvPoly_43。 -/
private def idealMvPoly_43 (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {p | ∀ ν ∈ p.support, ν.degree < m → t ≤ f ν}, add_mem' {p q} hp hq ν hν hdegAux := by
      classical
      rcases Finset.mem_union.1 (support_add hν) with h | h
      exacts [hp ν h hdegAux, hq ν h hdegAux]
    zero_mem' ν hν := by simp at hν
    smul_mem' c p hp ν hν hdegAux := by
      classical
      rw [smul_eq_mul] at hν
      obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hν)
      rw [map_add] at hdegAux ⊢
      exact le_add_left (hp b hb (by omega)) }
/-- 由整数约束推出乘积的上界。 -/
private theorem idealMulLe (f : (Fin r →₀ ℕ) →+ ℕ) (m s t : ℕ) :
    idealMvPoly_43 (R := R) f m s * idealMvPoly_43 f m t ≤ idealMvPoly_43 f m (s + t) := by
  classical
  refine Ideal.mul_le.2 fun p hp q hq ν hν hdegAux => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hν)
  rw [map_add] at hdegAux ⊢
  exact add_le_add (hp a ha (by omega)) (hq b hb (by omega))
/-- 由hp推出idealMvPoly_43的上界。 -/
private theorem arithAllDegreesForm_58 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    idealMvPoly_43 (R := R) f m t ≤ idealMvPoly_43 f m s :=
  fun _ hp ν hν hdegAux => h.trans (hp ν hν hdegAux)
/-- 验证幂的上界。 -/
private theorem powSuccSuccMul_2 (f : (Fin r →₀ ℕ) →+ ℕ) (m s : ℕ) :
    ∀ n : ℕ, idealMvPoly_43 (R := R) f m s ^ n ≤ idealMvPoly_43 f m (n * s)
  | 0 => fun _ _ _ _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left (powSuccSuccMul_2 f m s n)).trans (idealMulLe f m _ _)
/-- 由整数约束推出idealMvPoly_43的上界。 -/
private theorem finsuppDegree (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) :
    idealMvPoly_43 (R := R) Finsupp.degree m m ≤ idealMvPoly_43 f m t :=
  fun _ hp ν hν hdegAux => absurd (hp ν hν hdegAux) (by omega)
/-- 改写后证明属于idealMvPoly_43。 -/
private theorem monomialMembership_3 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ) :
    monomial α (1 : R) ∈ idealMvPoly_43 f m (f α) := fun ν hν _ => by
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)]
/-- 改写后证明属于idealMvPoly_43。 -/
private theorem subMemFinsupp {m : ℕ} {a b : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m a b) :
    a - b ∈ idealMvPoly_43 Finsupp.degree m m :=
  fun ν hν hdegAux => absurd (by rw [coeff_sub, h ν hdegAux, sub_self]) (mem_support_iff.1 hν)
/-- 用反证法证明属于idealMvPoly_43。 -/
private theorem pMemFinsupp {m : ℕ} {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    p ∈ idealMvPoly_43 Finsupp.degree m 1 := fun ν hν _ => by
  by_contra h0
  have real32 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
  subst real32
  exact mem_support_iff.1 hν h
/-- 改写后证明low的上界。 -/
private theorem lowLeIdeal {m : ℕ} {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) :
    low R r m ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 Finsupp.degree m m) := by
  have h1 : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) ≤
      Ideal.comap (aeval Φ) (idealMvPoly_43 (R := R) Finsupp.degree m 1) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.2 ?_
    rw [aeval_X]
    exact pMemFinsupp (hΦ i)
  refine (Ideal.pow_right_mono h1 m).trans ((Ideal.le_comap_pow _ m).trans (Ideal.comap_mono ?_))
  simpa using powSuccSuccMul_2 (R := R) Finsupp.degree m 1 m
/-- 要求属于idealMvPoly_43。 -/
private def MonomialCond (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin r) R) : Prop :=
  a - monomial α 1 ∈ idealMvPoly_43 f m (f α + 1)
/-- 由add_mem推出属于idealMvPoly_43。 -/
private theorem MonomialCond.zModIff {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : MonomialCond f m α a) : a ∈ idealMvPoly_43 f m (f α) := by
  have := add_mem (arithAllDegreesForm_58 f m (Nat.le_succ _) h) (monomialMembership_3 f m α)
  rwa [sub_add_cancel] at this
/-- 由整数约束推出MonomialCond。 -/
private theorem MonomialCond.mul {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α β : Fin r →₀ ℕ}
    {a b : MvPolynomial (Fin r) R} (ha : MonomialCond f m α a) (hb : MonomialCond f m β b) :
    MonomialCond f m (α + β) (a * b) := by
  have e : a * b - monomial (α + β) (1 : R) =
      (a - monomial α 1) * b + monomial α 1 * (b - monomial β 1) := by
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    ring
  unfold MonomialCond
  rw [e, map_add]
  exact add_mem
    (arithAllDegreesForm_58 f m (by omega) (idealMulLe f m _ _ (Ideal.mul_mem_mul ha hb.zModIff)))
    (arithAllDegreesForm_58 f m (by omega)
      (idealMulLe f m _ _ (Ideal.mul_mem_mul (monomialMembership_3 f m α) hb)))
/-- 改写后证明MonomialCond。 -/
private theorem monomialCond (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) :
    MonomialCond (R := R) f m 0 1 := by
  unfold MonomialCond
  rw [← C_apply, C_1, sub_self]
  exact zero_mem _
/-- 用归纳法证明MonomialCond。 -/
private theorem monomialCondMemProd {ι : Type} (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (s : Finset ι)
    (α : ι → Fin r →₀ ℕ) (a : ι → MvPolynomial (Fin r) R) (h : ∀ i ∈ s, MonomialCond f m (α i) (a i)) :
    MonomialCond f m (∑ i ∈ s, α i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using monomialCond f m
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 化简后证明MonomialCond。 -/
private theorem MonomialCond.pow {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : MonomialCond f m α a) (n : ℕ) :
    MonomialCond f m (n • α) (a ^ n) := by
  simpa [Finset.sum_const, Finset.prod_const] using
    monomialCondMemProd f m (Finset.range n) (fun _ => α) (fun _ => a) fun _ _ => h
/-- 按条件分段定义mapDomainAux_2。 -/
private def mapDomainAux_2 (i₁ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun i => if i = i₁ then 0 else 1
/-- 改写后证明和式恒等式。 -/
private theorem addEqDegree (i₁ : Fin r) (ν : Fin r →₀ ℕ) :
    mapDomainAux_2 i₁ ν + ν i₁ = ν.degree := by
  classical
  rw [mapDomainAux_2, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    Finset.sum_congr rfl (g := fun i => ν i) fun i hi => by
      simp [Finset.ne_of_mem_erase hi]]
  simp [add_comm]
/-- 由mapDomainAux_2构造finsuppApplyAddHom。 -/
private def finsuppApplyAddHom (K : ℕ) (i₁ i₂ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  K • mapDomainAux_2 i₁ + Finsupp.applyAddHom i₂
/-- 化简后证明finsuppApplyAddHom恒等式。 -/
private theorem mapDomainEq_6 (K : ℕ) (i₁ i₂ : Fin r) (ν : Fin r →₀ ℕ) :
    finsuppApplyAddHom K i₁ i₂ ν = K * mapDomainAux_2 i₁ ν + ν i₂ := by
  simp [finsuppApplyAddHom]
/-- 改写后证明finsuppApplyAddHom恒等式。 -/
private theorem finsuppEqAdd_10 (K : ℕ) (i₁ i₂ i : Fin r) :
    finsuppApplyAddHom K i₁ i₂ (Finsupp.single i 1) =
      K * (if i = i₁ then 0 else 1) + if i = i₂ then 1 else 0 := by
  classical
  rw [mapDomainEq_6, mapDomainAux_2, Finsupp.weight_single, one_smul, Finsupp.single_apply]
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_439 {m : ℕ} {i₁ i₂ : Fin r} {ν μ : Fin r →₀ ℕ} (hν : ν.degree < m)
    (h : ¬ DegreeMvPoCond i₁ i₂ ν μ) : finsuppApplyAddHom (m + 2) i₁ i₂ ν ≤ finsuppApplyAddHom (m + 2) i₁ i₂ μ := by
  rw [mapDomainEq_6, mapDomainEq_6]
  have hν' := addEqDegree i₁ ν
  have hμ' := addEqDegree i₁ μ
  have h2 := Finsupp.le_degree i₂ ν
  unfold DegreeMvPoCond at h
  rcases Nat.lt_or_ge (mapDomainAux_2 i₁ ν) (mapDomainAux_2 i₁ μ) with hlt | hgeAux
  · have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have he : mapDomainAux_2 i₁ ν = mapDomainAux_2 i₁ μ := by omega
    rw [he]
    omega
/-- 分情形证明MonomialCond。 -/
private theorem monomialCondFinsupp {m : ℕ} {i₁ i₂ : Fin r}
    {Φ G Γ : Fin r → MvPolynomial (Fin r) R}
    (h12 : i₁ ≠ i₂) (hinv : ConstantCoeffMvPolyCond m Φ G) (hrep : IdealSpanCond m i₁ i₂ G Γ) (i : Fin r) :
    MonomialCond (finsuppApplyAddHom (m + 2) i₁ i₂) m (Finsupp.single i 1) (aeval Φ (Γ i)) := by
  set f := finsuppApplyAddHom (m + 2) i₁ i₂ with hf
  have hX : ∀ j, X j ∈ idealMvPoly_43 (R := R) f m (f (Finsupp.single j 1)) := fun j =>
    monomialMembership_3 f m _
  have hG : ∀ j, aeval Φ (G j) - X j ∈ idealMvPoly_43 (R := R) Finsupp.degree m m := fun j => by
    have := (hinv.2 (X j)).1
    rw [aeval_X] at this
    exact subMemFinsupp this
  have submAux_679 : ∀ j t, f (Finsupp.single j 1) ≥ t → aeval Φ (G j) ∈ idealMvPoly_43 (R := R) f m t :=
    fun j t ht => by
      have := add_mem (finsuppDegree f m t (hG j)) (arithAllDegreesForm_58 f m ht (hX j))
      rwa [sub_add_cancel] at this
  have hS : Ideal.span (G '' {i₁}ᶜ) ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m (m + 2)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine submAux_679 j _ ?_
    have hj' : j ≠ i₁ := hj
    rw [hf, finsuppEqAdd_10]
    split_ifs <;> omega
  have hS2 : Ideal.span (G '' {i₁}ᶜ) ^ 2 ≤
      Ideal.comap (aeval Φ) (idealMvPoly_43 f m (2 * (m + 2))) :=
    (Ideal.pow_right_mono hS 2).trans ((Ideal.le_comap_pow _ 2).trans
      (Ideal.comap_mono (powSuccSuccMul_2 f m _ 2)))
  have hT : Ideal.span {G i₂} ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m (m + 3)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine submAux_679 i₂ _ ?_
    rw [hf, finsuppEqAdd_10]
    split_ifs <;> omega
  have hL : ∀ t, low R r m ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m t) := fun t =>
    (lowLeIdeal fun j => (hinv.1 j).1).trans (Ideal.comap_mono (finsuppDegree f m t))
  have hmainA : Γ i - G i ∈
      Ideal.comap (aeval Φ) (idealMvPoly_43 f m (f (Finsupp.single i 1) + 1)) := by
    by_cases h1 : i = i₁
    · subst h1
      have hw : f (Finsupp.single i 1) + 1 = 1 := by
        rw [hf, finsuppEqAdd_10]
        split_ifs <;> omega
      rw [hw]
      refine (sup_le (hS.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega)))) (hL _))
        hrep.1
    · by_cases h2 : i = i₂
      · subst h2
        have hw : f (Finsupp.single i 1) + 1 = m + 4 := by
          rw [hf, finsuppEqAdd_10]
          split_ifs <;> omega
        rw [hw]
        refine (sup_le (hS2.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega)))) (hL _))
          hrep.2.1
      · have hw : f (Finsupp.single i 1) + 1 = m + 3 := by
          rw [hf, finsuppEqAdd_10]
          split_ifs
          omega
        rw [hw]
        refine (sup_le (sup_le (hS2.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega))))
          (hT.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega))))) (hL _)) (hrep.2.2 i h1)
  have e : aeval Φ (Γ i) - monomial (Finsupp.single i 1) 1 =
      aeval Φ (Γ i - G i) + (aeval Φ (G i) - X i) := by
    rw [map_sub, X]
    ring
  unfold MonomialCond
  rw [e]
  exact add_mem hmainA (finsuppDegree f m _ (hG i))
/-- 用反证法证明MvPolyDegreeCond。 -/
theorem hleadMonomialCond : MvPolyDegreeCond := by
  intro R _ r m i₁ i₂ Φ G Γ h12 hinv hrep μ ν hν algebraMapAux_156
  classical
  set f := finsuppApplyAddHom (m + 2) i₁ i₂
  have hlead : MonomialCond f m μ (aeval Φ (∏ i, Γ i ^ μ i)) := by
    rw [map_prod]
    have := monomialCondMemProd f m Finset.univ (fun i => μ i • Finsupp.single i 1)
      (fun i => aeval Φ (Γ i ^ μ i)) fun i _ => by
        rw [map_pow]
        exact (monomialCondFinsupp h12 hinv hrep i).pow (μ i)
    simpa [Finsupp.smul_single_one] using this
  have hw : f ν ≤ f μ := addBound_439 hν algebraMapAux_156
  have hc : (aeval Φ (∏ i, Γ i ^ μ i) - monomial μ 1).coeff ν = 0 := by
    by_contra h
    have := hlead ν (mem_support_iff.2 h) hν
    omega
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at hc
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  · simp [h, Ne.symm h]
end Arithmetic.AllDegreesForm
end
end
