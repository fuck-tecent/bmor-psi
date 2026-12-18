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

/- P.M41342 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

section PairComm
variable (F : Type) [Field F] [NumberField F]

private lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma discrBound : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma valueNonneg_11 : 0 ≤ logRootDiscr F :=
  div_nonneg (Real.log_nonneg (discrBound F)) (Nat.cast_nonneg _)

private lemma expEqFinrank :
    Real.exp (logAux_4 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscr F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logAux_4 finrankExp
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * logRootDiscr F = logRootDiscr F + logRootDiscr F by ring, Real.exp_add]
  ring

private lemma oneBound_57 : 1 ≤ logAux_4 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * logRootDiscr F) :=
    Real.one_le_exp (by linarith [valueNonneg_11 F])
  have h6Aux : (6 : ℝ) ≤ Real.exp (logAux_4 F) := by
    rw [expEqFinrank]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma expBound_143 : finrankExp F ≤ Real.exp (logAux_4 F) := by
  rw [expEqFinrank]
  unfold finrankExp
  have h1 : Real.exp (logRootDiscr F) ≤ Real.exp (2 * logRootDiscr F) :=
    Real.exp_le_exp.mpr (by linarith [valueNonneg_11 F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (logRootDiscr F)]

/-- 选取 δ 使 δ ≠ 0。 -/
private lemma differentIdealNeHouse : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (logAux_4 F) := by
  classical
  have hNeA : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hNeA with hI
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with discrAux_5
  have hD : 1 ≤ D := discrBound F
  set t : ℝ := 3 * Real.exp (2 * logRootDiscr F) with adicAbvAddLeMax_2
  have ht0Aux : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have hd0Aux : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * logRootDiscr F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold logRootDiscr
      rw [← hSubEqD, ← discrAux_5]
      field_simp
      push_cast
      ring
    rw [adicAbvAddLeMax_2, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [discrAux_5, Nat.cast_natAbs]
  have hmkImpl : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← hSubEqD]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set matrixGt_3 : NNReal := ⟨t, ht0Aux⟩ with hNormEqLtOfLeOfLt
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← hSubEqD]
    calc ENNReal.ofReal (t ^ d) = ((matrixGt_3 : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    refine lt_of_le_of_lt hmkImpl (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have hD2Aux : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := houseLeR F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [expEqFinrank, adicAbvAddLeMax_2]
    have hd2Impl : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * logRootDiscr F)]

private lemma finrankLeIndicatorEq_2 : finrank ℚ F ≤ 2 ^ indicator2 F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega))

private lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega

end PairComm

section Bounds

/-- 给出 40 * m ^ 4 * (r + g) * (r + 1) ^ m 的上界。 -/
private lemma powBoundAux_919 {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have h6Aux : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ h6Aux
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring

private lemma addLePow_103 {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))

/-- 给出 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) 的上界。 -/
private lemma powBoundAux_529 {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have hY0Aux : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hY0Aux,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) hY0Aux]
    _ = _ := by ring

end Bounds

section SubmodCondMatrixCond
variable {F : Type} [Field F] [NumberField F]

private lemma unitAdapted {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (NumFieldMatrixUnitHouseData s m ℓ H E)) : Nonempty (NumFieldMatrixUnitHouseData s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.finsuppDistinct I).1, (f.finsuppDistinct I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.eNNRealLeMul I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩

end SubmodCondMatrixCond

/-- 分情况证明与积有关的存在性结论。 -/
private lemma valueEq_31 {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : ExpCard ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = valueAux s c ∧
        ExpCard ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold valueAux
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, phaseAux, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, hJA⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, hJA⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB

/-- 利用单调性证明条件 ArithAllDegreesFormCond_20。 -/
theorem unfoldOneBound : ArithAllDegreesFormCond_20 := by
  unfold ArithAllDegreesFormCond_20 NumFieldIndicatorEq
  intro hSpaceHchart_2 iffAux_4 dvdTrans_3 hconstAux_3 hMatrixEq_40 hComputable_3 F _ _ n K hn
  obtain ⟨δ, hValueNonneg, hByEq_23, hPowEqLeSelfPow_2⟩ := differentIdealNeHouse F
  obtain ⟨θ, hFinrankEqLeAbsSelf, hθ⟩ := hconstAux_3 F δ hValueNonneg
  have hS := oneBound_57 F
  have hIcoMem : house (θ : F) ≤ Real.exp (3 * logAux_4 F) := by
    have h1 := expBound_143 F
    calc house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 := hFinrankEqLeAbsSelf
      _ ≤ Real.exp (logAux_4 F) * Real.exp (logAux_4 F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * logAux_4 F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, hsvImpl, hoff, hP⟩ := hSpaceHchart_2 F K θ hIcoMem
  set g : ℕ := indicator2 F with finitePlaceLog_9
  have hg : 2 ≤ g := indicatorEqBound F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := logAux_4 F + Real.log ((K : ℝ) + 1) with logAux_180
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with mixedEmbeddingAux_2
  have hSmSF2 : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have hCardEqMulLeMulLeft_2 : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have hLogEq_37 : logAux_4 F ≤ Λ := by linarith
  have hsurj : Function.Surjective (valueAux s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hrel := dvdTrans_3 F r s ℓ Λ δ hP hByEq_23 (hPowEqLeSelfPow_2.trans (Real.exp_le_exp.mpr hLogEq_37))
  have hMvPoly_4 : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v hsvImpl hsurj hMvPoly_4
  have hToBlocksEqSym := fun m => hMatrixEq_40 F r m s i₁ i₂ ℓ Λ δ hP hi hValueNonneg hPowEqLeSelfPow_2 hMvPoly_4 hax
  have hValueNonneg_25 : 0 ≤ ℓ := hP.size.1
  have hMulBound_27 : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have hByEq_30 : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hPowEqLeSelfPow_6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have liftAux_39 : 4 * n * Λ ≤ indicatorEqLog F n K := by
    unfold indicatorEqLog
    rw [← finitePlaceLog_9, ← logAux_180, mixedEmbeddingAux_2]
    nlinarith [mul_le_mul_of_nonneg_right hPowEqLeSelfPow_6 hSmSF2, mul_nonneg (Nat.cast_nonneg n) hSmSF2]
  have hH2 : 2 * Λ ≤ indicatorEqLog F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ indicatorEq_3 F n := by
    unfold indicatorEq_3
    rw [← finitePlaceLog_9]
    exact_mod_cast addLePow_103 hn1 hg
  have h8Aux : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (indicatorEq_3 F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast finrankLeIndicatorEq_2 F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpowA : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := hpowA.trans (Real.exp_le_exp.mpr hT)
  have hMulGt_3 : ∀ m, m ≤ n → Nonempty (NumFieldMatrixUnitHouseData (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (indicatorEqLog F n K)
        (n ^ 5 * logAux_4 F + indicatorEq_3 F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hDvdEq : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine unitAdapted ?_ ?_
      (hComputable_3 F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) hValueNonneg_25 ?_ (hToBlocksEqSym m))
    · unfold indicatorEqLog
      rw [← finitePlaceLog_9, ← logAux_180]
      exact powBoundAux_529 hm hn1 hg1 hX mixedEmbeddingAux_2
    · have h1 : (m : ℝ) ^ 5 * logAux_4 F ≤ (n : ℝ) ^ 5 * logAux_4 F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ indicatorEq_3 F n := by
        unfold indicatorEq_3
        rw [← finitePlaceLog_9]
        exact_mod_cast powBoundAux_919 hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right hByEq_30 (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) hDvdEq (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.normLeHeight _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (hMulGt_3 m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨hValueNonneg_25, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hMulBound_27 (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, algebraMapAux_149⟩ := iffAux_4 F r s ℓ Λ hP x
    obtain ⟨c', hc', hAlgebraMapEqBy_9⟩ := valueEq_31 hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c algebraMapAux_149
    refine ⟨c', hc'.trans hc, fun J => (hAlgebraMapEqBy_9 J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr hH2
    nlinarith [mul_le_mul_of_nonneg_right h8Aux h0]

end Arithmetic.AllDegreesForm
end
end

/- P.M29457 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma houseEqZero_3 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def supportHouse_2 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma supportHouseEqHouse_6 (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    supportHouse_2 ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [houseEqZero_3]

private lemma supportHouseNonneg_3 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ supportHouse_2 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma houseLeSupportHouse_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ supportHouse_2 ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [houseEqZero_3] using supportHouseNonneg_3 ℓ η

private lemma supportHouseEqZero_3 (ℓ : ℝ) : supportHouse_2 ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [supportHouse_2]

private lemma supportHouseBound_14 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p + q) ≤ supportHouse_2 ℓ p + supportHouse_2 ℓ q := by
  classical
  rw [supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) support_add,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma supportHouseBound_5 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_2 ℓ (f i) :=
  Finset.le_sum_of_subadditive (supportHouse_2 ℓ) (supportHouseEqZero_3 ℓ).le (supportHouseBound_14 ℓ) s f

private lemma supportHouseLeHouse_3 (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    supportHouse_2 ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp

private lemma supportHouseBound_11 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p * q) ≤ supportHouse_2 ℓ p * supportHouse_2 ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (supportHouseBound_5 ℓ _ _).trans ?_
  rw [supportHouse_2, supportHouse_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma supportHouseEqOne (ℓ : ℝ) : supportHouse_2 ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp [houseEqOne_2]

private lemma supportHouseBound_34 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, supportHouse_2 ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouseEqOne]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_3 ℓ _))

private lemma supportHouseBound_12 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    supportHouse_2 ℓ (p ^ n) ≤ supportHouse_2 ℓ p ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg_3 ℓ _))

private lemma supportHouseLeHouse_2 (ℓ : ℝ) (a : 𝓞 F) :
    supportHouse_2 ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  simp

private lemma supportHouseLeExp_8 (ℓ : ℝ) (i : Fin r) :
    supportHouse_2 ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (supportHouseLeHouse_3 ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [houseEqOne_2]

private lemma addLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma degreeLeE {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => addLeTotalDegree h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma supportLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (addLeTotalDegree h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma powLeExp_21 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

/-- 给出 supportHouse_2 ℓ (mvPolyAux_25 s P) 的上界。 -/
private lemma supportHouseLeSupport {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    supportHouse_2 ℓ (mvPolyAux_25 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have hlinAux : ∀ i, supportHouse_2 ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := supportHouseLeHouse_2 (r := r) ℓ (s i)
    have h2 := supportHouseLeExp_8 (F := F) ℓ i
    linarith [supportHouseBound_14 ℓ (C (s i)) (X i), hs i]
  rw [mvPolyAux_25, aeval_def, eval₂_eq']
  refine (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (supportHouseBound_11 ℓ _ _).trans ?_
  have hconst : supportHouse_2 ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (supportHouseLeHouse_2 ℓ _).trans ?_
    simp
  have hprodA : supportHouse_2 ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (supportHouseBound_34 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => supportHouseNonneg_3 ℓ _)
      (fun i _ => (supportHouseBound_12 ℓ _ _).trans
        (pow_le_pow_left₀ (supportHouseNonneg_3 ℓ _) (hlinAux i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst hprodA (supportHouseNonneg_3 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

/-- 利用单调性证明关于指数函数的断言。 -/
private lemma expAux_78 {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeHouseCond ℓ m (mvPolyAux_25 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨hdegAux, hcoefA⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefA 0)
  intro ν _
  refine (houseLeSupportHouse_5 ℓ _ ν).trans ((supportHouseLeSupport hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast supportLeTotalDegree hdegAux
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := powLeExp_4 (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (hcoefA μ) (pow_le_pow_right₀ one_le_two (degreeLeE hdegAux hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact powLeExp_21 k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
/-- 分情况证明关于指数函数的断言。 -/
private lemma expAux_103 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) (hP' : DegreeOfCoeffCond ℓ k' P' B') :
    DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨hdegAux, hcoefA⟩ := hP
  obtain ⟨coeffAux_54, hPointSubmodEqBy⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefA 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hPointSubmodEqBy 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (hdegAux i) (coeffAux_54 i)), fun ν => ?_⟩
  have htermA : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (hcoefA _) (hPointSubmodEqBy _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have hcardA : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (supportLeTotalDegree hdegAux)
  rw [coeff_mul]
  push_cast
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum htermA
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact powLeExp_21 k r

private def finsuppEquivFunOnFinite_10 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma arithmeticAllDegreesFormMem (J : Finset (Fin r)) (i : Fin r) :
    finsuppEquivFunOnFinite_10 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppEquivFunOnFinite_10]

private lemma injectiveAux_102 :
    Function.Injective (finsuppEquivFunOnFinite_10 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [arithmeticAllDegreesFormMem] at this
  split_ifs at this <;> simp_all

private lemma degreeEqCard_2 (J : Finset (Fin r)) :
    (finsuppEquivFunOnFinite_10 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [arithmeticAllDegreesFormMem]

omit [NumberField F] in
private lemma aevalEqPhase (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (finsuppEquivFunOnFinite_10 J) a) = (a : 𝓞 F) * phaseAux s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [phaseAux, arithmeticAllDegreesFormMem, pow_ite, Finset.prod_ite_mem]

private lemma monomialEqZero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, finsuppEquivFunOnFinite_10 J = μ ∧
        (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, finsuppEquivFunOnFinite_10 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [injectiveAux_102.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show finsuppEquivFunOnFinite_10 J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma aevalEqValue_2 (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : ExpCard ℓ c B) : ∃ P, DegreeOfCoeffCond ℓ 1 P B ∧ aeval s P = valueAux s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (finsuppEquivFunOnFinite_10 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases monomialEqZero c μ with ⟨J, rfl, -⟩ | h
    · rw [arithmeticAllDegreesFormMem]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases monomialEqZero c μ with ⟨J, rfl, h⟩ | h
    · rw [h, degreeEqCard_2]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, valueAux]
    exact Finset.sum_congr rfl fun J _ => aevalEqPhase s J (c J)

theorem expHP_2 : NumFieldHouseCond := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => expAux_78 hs hP, fun P P' hP hP' => expAux_103 hP hP',
    fun c hc => aevalEqValue_2 s hc⟩

theorem expHP : NumFieldHouseCond := expHP_2

end Arithmetic.AllDegreesForm
end
end

/- P.M49471 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}

private lemma finsuppEq_53 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma finsuppEq_88 {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : DegreeCoeffCond 2 A B := by
  intro μ hμ
  rcases finsuppEq_53 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma DegreeCoeffCond.hahnEqPS {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCond 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma DegreeCoeffCond.coeffEq_118 {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCond 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma mvPolyCoeff_7 (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end ExpSr

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma coeffEqAeval_4 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff 0 = aeval s P := by
  change constantCoeff (mvPolyAux_25 s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolyAux_25, map_mul, aeval_X] at *; rw [hp]; simp

private lemma pderivEq_19 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (mvPolyAux_25 s P) = mvPolyAux_25 s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvPolyAux_25, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma coeffEqAeval_7 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (mvPolyAux_25 s P) 0
  rw [pderivEq_19, coeffEqAeval_4] at h
  simpa using h.symm

private lemma surjectiveGtMvPoly (hs : Function.Surjective (valueAux s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [valueAux, phaseAux]

private def evalLeUniv (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma aevalEq_286 (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    evalLeUniv s P j = aeval s (pderiv j P) := rfl

private lemma addEq_285 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P + Q) = evalLeUniv s P + evalLeUniv s Q := by
  ext j; simp [evalLeUniv]

private lemma subEq_100 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P - Q) = evalLeUniv s P - evalLeUniv s Q := by
  ext j; simp [evalLeUniv]

private lemma mulEqAeval_5 (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P * Q) = aeval s P • evalLeUniv s Q + aeval s Q • evalLeUniv s P := by
  ext j; simp [evalLeUniv, Derivation.leibniz]

private lemma powEqAeval_7 (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    evalLeUniv s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • evalLeUniv s P := by
  ext j; simp [evalLeUniv]; ring

private lemma singleEq_67 (i : Fin r) : evalLeUniv s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [evalLeUniv, pderiv_X]
  · simp [evalLeUniv, pderiv_X, h, Ne.symm h]

private lemma subEqSingle (i : Fin r) (v : ℤ) : evalLeUniv s (X i - C v) = Pi.single i 1 := by
  rw [subEq_100, ← singleEq_67 s i]
  ext j; simp [evalLeUniv]

private def submodAux_202 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g}

private lemma aevalEq_299
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ submodAux_202 s) : ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [evalLeUniv]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], addEq_285 s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [mulEqAeval_5, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma wEqCoeff {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma topLeL {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [wEqCoeff x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma topBound_15 {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (hJA : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl hJA) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma pLeIdeal {P : Ideal (𝓞 F)} [hSubringGtMvPoly : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (hPMem2 : θ ∈ P) (hIsNonarchimedeanBound : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP hSubringGtMvPoly.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at hassoc
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hPMem2) (Ideal.pow_le_self two_ne_zero)
    rw [hassoc, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact hSubringGtMvPoly.ne_top hle
  · rw [hassoc, pow_one]
  · rw [hassoc] at hmem
    exact absurd hmem hIsNonarchimedeanBound

variable {r : ℕ} (s : Fin r → 𝓞 F)

/-- 改写后证明上确界的比较关系。 -/
private lemma singleSubmod_3
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [hSubringGtMvPoly : P.IsMaximal] (hP : P ≠ ⊥) (hPMem2 : θ ∈ P)
    (hIsNonarchimedeanBound : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submodAux_202 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submodAux_202 s) ⊔ P • ⊤ with hK'
  have hsmulA : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → evalLeUniv s Q' ∈ K' → evalLeUniv s Q ∈ K' := by
    intro Q Q' h h'
    have hd : evalLeUniv s Q - evalLeUniv s Q' ∈ K' := by
      rw [← subEq_100]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [mulEqAeval_5]
      exact K'.add_mem (hsmulA _ ha _) (hsmulA _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [addEq_285]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have algebraMapAux_168 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (pLeIdeal hP hPMem2 hIsNonarchimedeanBound hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, algebraMapAux_168]) ?_
    rw [addEq_285, mulEqAeval_5, subEqSingle, algebraMapAux_168]
    refine K'.add_mem (K'.add_mem ?_ (hsmulA _ hPMem2 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have hpowA : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hallAux : ∀ Q, evalLeUniv s Q ∈ K' := by
    intro Q
    have hsplit : evalLeUniv s Q =
        evalLeUniv s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + evalLeUniv s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [subEq_100, sub_add_cancel]
    rw [hsplit, powEqAeval_7]
    exact K'.add_mem (hP1 _ (hpowA (aeval s Q)) _ (by simp)) (hsmulA _ (P.mul_mem_right _ hq) _)
  exact topLeL fun i => singleEq_67 s i ▸ hallAux (X i)

/-- 逐步推得上确界的比较关系。 -/
private lemma singleSubmod_2
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (hValueNonneg : δ ≠ 0)
    (idealAux_70 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submodAux_202 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submodAux_202 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submodAux_202 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact hValueNonneg (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have integerAux_21 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := idealAux_70 p inferInstance integerAux_21
      exact topBound_15 (singleSubmod_3 s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have hTrdegEqBy : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [wEqCoeff x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl hTrdegEqBy)

private lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma houseLeB_4 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

/-- 构造满足共轭绝对值条件的 θ。 -/
private lemma powMembership_32 (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have hspanA : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hspanA]
  have hNeA : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => hspanA (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (hNeA P hP) 1
    rw [pow_one] at hlt
    exact IsConcreteLE.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (hNeA P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := huFractionalIdeal F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P hSubringGtMvPoly hInvAntiEq => ?_⟩
  · have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
    have h := houseLeB_4 ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (houseBound w _) hμ)
    simpa [house_pow] using h
  · have err14 : P ∈ S := (hmem P).2 ⟨hSubringGtMvPoly.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hInvAntiEq⟩
    have h1 : y - x ⟨P, err14⟩ ∈ P ^ 2 := hy P err14
    have hd2Impl : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hInvAntiEq 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, err14⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 hd2Impl
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, err14⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, err14⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

/-- 利用外延性证明条件 NumFieldHouseCond_3。 -/
theorem powMembershipHsurj : NumFieldHouseCond_3 := by
  intro F _ _ δ hδ
  obtain ⟨θ, logHeightAux_14, hθ⟩ := powMembership_32 δ hδ
  refine ⟨θ, logHeightAux_14, fun r s i₁ v hs hsurj mat954 i => ?_⟩
  have hMvPolyEqBy_5 := surjectiveGtMvPoly s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submodAux_202 s := by
    intro i
    obtain ⟨P, hP⟩ := mat954 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.hahnEqPS
      rw [coeffEqAeval_4] at h
      simpa using h
    · ext j
      have h := hP.coeffEq_118 j
      rw [coeffEqAeval_7] at h
      rw [aevalEq_286, h, coeff_C_mul, mvPolyCoeff_7]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submodAux_202 s :=
    singleSubmod_2 s hMvPolyEqBy_5 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := aevalEq_299 s hMvPolyEqBy_5 hz
  refine ⟨a, P, finsuppEq_88 ?_ fun j => ?_⟩
  · rw [coeffEqAeval_4, hP0]
    simp
  · rw [coeffEqAeval_7, coeff_sub, coeff_C_mul, mvPolyCoeff_7, mvPolyCoeff_7,
      ← aevalEq_286]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem arithmeticAllDegreesForm_39 : NumFieldHouseCond_3 := powMembershipHsurj

end Arithmetic.AllDegreesForm
end
end
