import Conjectures.Goldbach.AlreadRationalInjection.SubspaceAuxiliaryPolynomial
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants3
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants5
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants6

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
逐层估计辅助常数，累积各步骤的幂塔开销。通过多项式的构造和消失阶估计得到子空间界。
-/

/- P.M59970 -/
/- 考虑一组线性无关的向量及其子式，结合有限位与无穷位的不等式约束逐次极小值。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix CastNonneg
set_option maxHeartbeats 1500000 in
/-- 用反证法证明kappa35。 -/
theorem lamDim {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : NumFieldFinrankCond_30 C₃) : NumFieldFinrankCond_34 (kappa35 C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hF a b x lam hminAux k hk hk1Aux hMatBd
  by_contra hNeA
  set ω := dim4 (castLEAux x k hk.le) with expAux_161
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hAlgEqEval
  set I₀ := cardAux_38 n k hk.le with hI₀
  have hd0Aux : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨hlam, hmono⟩ := heightLogHeight_2.2.2.2.2.2.2.2 K n R L T infinitePlaceAux_42 submoduleZMod_2 hF a b x lam hminAux
  have hquotAux : 0 ≤ Real.log |(discr K : ℝ)| := (heightLogHeight_2.2.2.2.2.2.2.1 K n R L T).1
  have isIntegralAux_186 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (hminAux.2 j).1.1 i
  have hIntervalIntegrableEqBy : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have isInt185 : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have hDetDistinct_8 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_col_iff_isUnit (A := X)).mp hminAux.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have hMatrixEq_59 : matrixAux_120 k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← singleEq_54 hk.le, ← (matrixEq_99 K n k X X).2.2, expAux_161]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have hValueNeZero_18 : ω ≠ 0 := by
    intro h
    have h2 := congrFun (yEqZero_5 hDetDistinct_8 (hMatrixEq_59.trans h)) I₀
    simp at h2
  have hPreimageStrictBound : ω ∈ submodAux_107 L ω := dimEqZero_2.mpr fun J hJA => hJA
  obtain ⟨ω₁, hSubmodSubmod, hω₁⟩ : ∃ ω₁ ∈ submodAux_107 L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push Not at h
    exact hNeA (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hPreimageStrictBound)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hValueNeZero_18
  let φ : ({g : Fin k → Fin R // dimAux_6 L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => dimAux_6 L g.1) (fun _ => Pi.single c₀ 1)
  have hspanA : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have hSubmodEq_63 : ω₂ ∈ submodAux_107 L ω := Submodule.sub_mem _ hSubmodSubmod (Submodule.smul_mem _ _ hPreimageStrictBound)
    have hMulNeZeroDistinct_2 : ω c₀ ≠ 0 := hc₀
    have hApplyNonneg_5 : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hMulNeZeroDistinct_2, sub_self]
    have hApplyNonneg_6 : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have hYEq_2 : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact dimEqZero_2.mp hSubmodEq_63 g hg
        · simp [φ, single_dotProduct, hApplyNonneg_5]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply hApplyNonneg_6
    funext l
    have := hYEq_2 (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have hDimEq_11 : ∀ (g : Fin k → Fin R) l, dimAux_6 L g l ∈ S := fun g l =>
    detMemS_2 S _ fun a b => (isInt185 _).mpr (hIntervalIntegrableEqBy _ _)
  have hAbcAndLogarithmicRadicalBound : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact hDimEq_11 g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have hInfinitePlace_19 : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (dimAux_6 L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := detLeFactorial (absoluteValueSumLeGt w.1) (Matrix.of fun a b => L (g b) (cardFin n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (houseBound_2 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact hInfinitePlace_19 w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, hHball_24, hyS, hyv⟩ := factorialBound_16 (Nat.choose_pos hk.le) φ hspanA
  have isAlgAux148 : ∀ g : Fin k → Fin R, dimAux_6 L g ⬝ᵥ ω = 0 → dimAux_6 L g ⬝ᵥ y = 0 :=
    fun g hg => hHball_24 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using hHball_24 (Sum.inr ())
  have hIsIntegralEq_2 : ∀ l, IsIntegral ℤ (y l) := fun l => (isInt185 _).mp (hyS S hAbcAndLogarithmicRadicalBound l)
  set Bd : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with hBd
  have hByEq_92 : 0 ≤ Bd := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ Bd := fun w l =>
    hyv w.1 _ (absoluteValueSumLeGt w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := matrixAux_120 k (adjugate X) *ᵥ y with hAddEq_8
  obtain ⟨I, hApplyNonneg_8, hIsIntegralEqBy_10⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push Not at h
    have hEvalEq_3 : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have isCoprimeAux_29 : X.det ^ k • y = δ I₀ • ω := by
      have h1 : matrixAux_120 k X *ᵥ δ = X.det ^ k • y := by
        have hIntegrableGtMul := matrixEqDet_6 k X
        calc matrixAux_120 k X *ᵥ δ = (matrixAux_120 k X * matrixAux_120 k (adjugate X)) *ᵥ y := by
              rw [hAddEq_8, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [hIntegrableGtMul, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = matrixAux_120 k X *ᵥ δ := h1.symm
        _ = matrixAux_120 k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ hEvalEq_3
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, hMatrixEq_59]
    have h2 := congrFun isCoprimeAux_29 c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at isCoprimeAux_29
    exact hy0 ((smul_eq_zero.mp isCoprimeAux_29).resolve_left (pow_ne_zero _ hDetDistinct_8))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine detMemS_2 S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (isInt185 _).mpr (isIntegralAux_186 c r)
  have hIsIntegralEq_20 : IsIntegral ℤ (δ I) := by
    rw [← isInt185, hAddEq_8]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (detMemS_2 S _ fun a b => hadj _ _) (hyS S hAbcAndLogarithmicRadicalBound J)
  have hIsIntegralEq_25 : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (isInt185 _).mp (detMemS_2 S _ fun a b => (isInt185 _).mpr (isIntegralAux_186 _ _))
  have hOnePointDistinct : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_row_iff_isUnit
      (A := Matrix.of fun i j => L (infinitePlaceAux_42 w i) j)).mp (hF.1 w))).ne_zero
  have hMatrixEq_5 : ∀ v ∈ T, (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det ≠ 0 := fun v hvAux =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_row_iff_isUnit
      (A := Matrix.of fun i j => L (submoduleZMod_2 v i) j)).mp (hF.2 v hvAux))).ne_zero
  have wittVector_115 : ∀ v : FinitePlace K, 0 < idealAbsNorm_2 v := fun v => by
    unfold idealAbsNorm_2
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have sm679 : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (infinitePlaceAux_42 w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (infinitePlaceAux_42 w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(hminAux.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (infinitePlaceAux_42 w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hEq36 : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (submoduleZMod_2 v i) j) *ᵥ x j) i) ≤ idealAbsNorm_2 v ^ (-(a v i : ℤ)) * 1 := by
    intro v hvAux i j
    rw [mul_one]
    exact (hminAux.2 j).1.2 v hvAux i
  have hinf := fun w : InfinitePlace K => dimNeMatrix (absoluteValueSumLeGt w.1)
    (fun m => Nat.cast_nonneg m) L (infinitePlaceAux_42 w) (hOnePointDistinct w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) hlam (sm679 w) (Real.exp_pos h₁).le
    (fun r l => (houseBound_2 w _).trans (hL r l).2) hk.le hValueNeZero_18 y isAlgAux148 I
  choose realAux_100 applyNonneg_4 hValuePos_35 using hinf
  have hfin := fun (v : FinitePlace K) (hvAux : v ∈ T) => dimNeMatrix
    (oneMulSumInductionGt v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (submoduleZMod_2 v) (hMatrixEq_5 v hvAux) x
    (fun i => idealAbsNorm_2 v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (wittVector_115 v) _)
    (fun _ => one_pos) (hEq36 v hvAux) zero_le_one (fun r l => oneBound_9 v (hIntervalIntegrableEqBy r l))
    hk.le hValueNeZero_18 y isAlgAux148 I
  choose! castAddNatAdd applyNonneg_3 hJvAux using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => hlam j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (cardFin n k I b))⁻¹ with hρ
  have kAux : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (hlam _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (hlam _).le))
  have hNpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set CastCharZeroIntegerData : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with hCwImpl
  have hByEq_10 : 0 < CastCharZeroIntegerData := by rw [hCwImpl]; positivity
  have hApplyNonneg_3 : 0 < Bd := by rw [hBd]; positivity
  have hAevalEqZero_2 : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det ^ k * w (δ I) *
        w (dimAux_6 L (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) ⬝ᵥ ω) ≤
      CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ := fun w =>
    (hValuePos_35 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) hByEq_92) (mul_nonneg hByEq_10.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) kAux)
  have comapAlgebraMap_11 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det ^ k * v (δ I) *
        v (dimAux_6 L (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) ⬝ᵥ ω) ≤
      (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k := by
    intro v hvAux
    have hHahnSeriesEq : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => oneBound_9 v (hIsIntegralEq_2 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (wittVector_115 v) _).le) _
    refine (hJvAux v hvAux).trans ?_
    calc _ = (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left hHahnSeriesEq hP0
      _ = _ := mul_one _
  have hmainA := multBound_3 (k := k) T
    (fun w => w (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det) (fun w => w (δ I))
    (fun w => w (dimAux_6 L (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) ⬝ᵥ ω))
    (fun w => CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ)
    (fun v => v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det) (fun v => v (δ I))
    (fun v => v (dimAux_6 L (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    hAevalEqZero_2 comapAlgebraMap_11
  have hU : (∏ w : InfinitePlace K,
        (CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k =
      CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ) ^ w.mult =
        (CastCharZeroIntegerData * Bd * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (CastCharZeroIntegerData * Bd * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, expEq_51]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T infinitePlaceAux_42 submoduleZMod_2 hF a b x lam hminAux
  have hLamBound_6 : (∏ j, lam j) ^ d * Real.exp (infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * logDiscr_5 K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := oneLeMult hIsIntegralEqBy_10 hIsIntegralEq_20 (house_nonneg (δ I))
      (fun w => houseBound_2 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set sa5 : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with carrierAux_16
  have hSubalgebraEqOneLeMulOfOneLeOfOneLe : 1 ≤ sa5 := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have hApplyNonneg_2 : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_42 w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_42 w = γ),
          w (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det) *
        sa5 ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have hGenNeMulNeZero : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_42 w = γ),
          w (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases hNeA : (Finset.univ.filter fun w => infinitePlaceAux_42 w = γ).Nonempty ∨
        (T.filter fun v => submoduleZMod_2 v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases hNeA with ⟨w, hw⟩ | ⟨v, hvAux⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact hOnePointDistinct w
        · rw [Finset.mem_filter] at hvAux
          rw [← hvAux.2]
          exact hMatrixEq_5 v hvAux.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (isInt185 _).mp (detMemS_2 S _ fun i j => (isInt185 _).mpr (hIntervalIntegrableEqBy _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ sa5 := fun w =>
        (detLeFactorial (absoluteValueSumLeGt w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by rw [mul_one]; exact (houseBound_2 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [carrierAux_16]))
      have h1 := oneLeMult hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => infinitePlaceAux_42 w = γ) (T.filter fun v => submoduleZMod_2 v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_42 w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => infinitePlaceAux_42 w = γ),
            w (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det :=
        Finset.prod_congr rfl fun v hvAux => by rw [(Finset.mem_filter.mp hvAux).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((multLeFinrank hSubalgebraEqOneLeMulOfOneLeOfOneLe _).trans_eq (by rw [hd])) hGenNeMulNeZero)
    · rw [not_or] at hNeA
      rw [Finset.not_nonempty_iff_eq_empty.mp hNeA.1, Finset.not_nonempty_iff_eq_empty.mp hNeA.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ hSubalgebraEqOneLeMulOfOneLeOfOneLe
  have hMultBoundEq := multBound infinitePlaceAux_42 T submoduleZMod_2 (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det) hApplyNonneg_2 (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at hMultBoundEq
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have hOneLeMulOfOneLeOfOneLeEq_2 : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨hrel0, finrankBound_20⟩ := heightLogHeight_2.2.2.1 K _ ω hValueNeZero_18
  have hFderivDistinct : (d : ℝ) ≠ 0 := hd0Aux.ne'
  have hLogEqAffineHeight : Real.log (relativeLogHeight ω) = (d : ℝ) * affHt ω := by
    rw [affHt, hd]
    field_simp
  have hRelEqRelBound : 1 ≤ relativeLogHeight ω := by
    have h0 : 0 ≤ Real.log (relativeLogHeight ω) := by rw [hLogEqAffineHeight]; exact mul_nonneg hd0Aux.le finrankBound_20
    exact (Real.log_nonneg_iff hrel0).mp h0
  have hApplyNonneg_4 : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) = γ),
          infiniteNorm w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) = γ), finiteNorm v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) = γ),
          w (dimAux_6 L (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) = γ),
          v (dimAux_6 L (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) ⬝ᵥ ω)) * (c₂ ^ d * relativeLogHeight ω) := by
    intro γ
    by_cases hNeA : (Finset.univ.filter fun w => (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) = γ).Nonempty ∨
        (T.filter fun v => (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) = γ).Nonempty
    · have hDistEqBy_4 : dimAux_6 L γ ⬝ᵥ ω ≠ 0 := by
        rcases hNeA with ⟨w, hw⟩ | ⟨v, hvAux⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact applyNonneg_4 w
        · rw [Finset.mem_filter] at hvAux
          rw [← hvAux.2]
          exact applyNonneg_3 v hvAux.1
      have hDimEqBy_6 : ∀ w : InfinitePlace K, w (dimAux_6 L γ ⬝ᵥ ω) ≤ c₂ * infiniteNorm w ω := by
        intro w
        have h := absoluteValueSumLeGt w.1 (Fin (n.choose k)) (fun l => dimAux_6 L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infiniteNorm w ω)
          (mul_nonneg (by positivity) (infiniteNormNonneg w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (hInfinitePlace_19 w γ l) (infiniteNormCons_2 w ω l) (apply_nonneg _ _) (by positivity))
        calc w (dimAux_6 L γ ⬝ᵥ ω) = w.1 (∑ l, dimAux_6 L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infiniteNorm w ω := by rw [Fintype.card_fin, hc₂]; ring
      have hDimEqBy_7 : ∀ v : FinitePlace K, v (dimAux_6 L γ ⬝ᵥ ω) ≤ finiteNorm v ω := by
        intro v
        have h := oneMulSumInductionGt v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => dimAux_6 L γ l * ω l) (finiteNorm v ω) (finiteNormNonneg v ω) (fun l => by
            rw [map_mul]
            calc v.1 (dimAux_6 L γ l) * v.1 (ω l) ≤ 1 * finiteNorm v ω :=
                  mul_le_mul (oneBound_9 v ((isInt185 _).mp (hDimEq_11 γ l))) (finiteNormCons_2 v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = finiteNorm v ω := one_mul _)
        calc v (dimAux_6 L γ ⬝ᵥ ω) = v.1 (∑ l, dimAux_6 L γ l * ω l) := rfl
          _ ≤ 1 * finiteNorm v ω := h
          _ = finiteNorm v ω := one_mul _
      have h1 := infiniteNormLeMult hValueNeZero_18 hDistEqBy_4 (by linarith) hDimEqBy_6 hDimEqBy_7
        (Finset.univ.filter fun w => (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) = γ)
        (T.filter fun v => (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) = γ),
            w (dimAux_6 L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) = γ),
            w (dimAux_6 L (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) = γ),
            v (dimAux_6 L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) = γ),
            v (dimAux_6 L (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v hvAux => by rw [(Finset.mem_filter.mp hvAux).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((multLeFinrank hOneLeMulOfOneLeOfOneLeEq_2 _).trans_eq (by rw [hd])) hrel0.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at hNeA
      rw [Finset.not_nonempty_iff_eq_empty.mp hNeA.1, Finset.not_nonempty_iff_eq_empty.mp hNeA.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeMulOfOneLeOfOneLeEq_2) hRelEqRelBound
  have hMultBoundEq_2 := multBound (fun w => fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) T
    (fun v => fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) (fun w => infiniteNorm w ω)
    (fun w => w (dimAux_6 L (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) ⬝ᵥ ω)) (fun v => finiteNorm v ω)
    (fun v => v (dimAux_6 L (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) ⬝ᵥ ω)) hApplyNonneg_4
    (fun w => infiniteNormNonneg w ω) (fun v => finiteNormNonneg v ω)
  have hEncardUnionLe := relativeLogHeightLeInfiniteNorm hValueNeZero_18 hIsIntegralEq_25 T
  have hCompletionEqPos : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (hlam _) (hlam _)
  have hLamEqBy_23 : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have qParam5 : 0 < ∏ b, lam (cardFin n k I b) := Finset.prod_pos fun b _ => hlam _
    have hl := hlam ⟨k - 1, by omega⟩
    have h := lamBound_32 hlam hmono hk hk1Aux hApplyNonneg_8
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (cardFin n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos qParam5 hl)).mpr h
  have hFrame4 : 0 ≤ (∏ w : InfinitePlace K,
        w (dimAux_6 L (fun a => infinitePlaceAux_42 w (cardFin n k (realAux_100 w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (dimAux_6 L (fun a => submoduleZMod_2 v (cardFin n k (castAddNatAdd v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (infinitePlaceAux_42 w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hValueNonneg_68 : 0 ≤ (∏ j, lam j) ^ d * Real.exp (infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b) := by positivity
  have diffExp := logBound_134 hrel0 hCompletionEqPos hByEq_10 hApplyNonneg_3 kAux hValueNonneg_68 (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < sa5) hFrame4 hD0 hEncardUnionLe hMultBoundEq_2 hΔ hMultBoundEq
    (hmainA.trans_eq hU) hLamBound_6 hLamEqBy_23
  rw [Real.log_exp] at diffExp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at diffExp
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (infinitePlaceAux_42 w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := logLePow_18 hk.le hR1 hh₁
  rw [← hCwImpl, ← hBd, ← hc₂, ← carrierAux_16] at hconst
  have hs : 1 + h₁ ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  have hAevalGtElim : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have colEqMemValSubring := mul_le_mul_of_nonneg_left hconst hd0Aux.le
  have BinaryPolynomial := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hAevalGtElim) hd0Aux.le
  have aevalCoeff_5 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have MumfordTateBounds := mul_le_mul_of_nonneg_right aevalCoeff_5 (mul_nonneg hd0Aux.le finrankBound_20)
  have hLogDiscrEqMulNonneg : 0 ≤ (C₃ n R d : ℝ) * logDiscr_5 K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold logDiscr_5; linarith)
  have hd1Aux : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have factorialAux_2 : (k : ℝ) ≤ d * n := by
    have hknAux : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := hknAux
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right hd1Aux (Nat.cast_nonneg n)
  have ModelSpecCond := mul_le_mul_of_nonneg_right factorialAux_2 hLogDiscrEqMulNonneg
  have hMatrixBound_10 := hMatBd
  push_cast [kappa35] at hMatrixBound_10
  have ModelSpecCond_2 := mul_lt_mul_of_pos_left hMatrixBound_10 hd0Aux
  have AlgNumbersSubgroupCond := mul_nonneg hd0Aux.le finrankBound_20
  rw [hLogEqAffineHeight] at diffExp
  linarith [diffExp, colEqMemValSubring, BinaryPolynomial, MumfordTateBounds, ModelSpecCond, ModelSpecCond_2, AlgNumbersSubgroupCond]
end Arithmetic.Roth.Subspace
end
end

/- P.M38228 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]
/-- 逐点验证Pt.map恒等式。 -/
private theorem wittVectorMapCoeffEq {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : Pt p ι A) : Pt.map g (Pt.map f z) = Pt.map (g.comp f) z := by
  funext l
  ext j
  simp only [Pt.map, WittVector.map_coeff, RingHom.comp_apply]
/-- 分情形证明Pt.map恒等式。 -/
private theorem evalE34 {A B : Type} [CommRing A] [CommRing B] (f : psIdl A dep →+* psIdl B dep)
    (hf : ∀ v, f (X v) = X v) : Pt.map f (aevalId p dep A) = aevalId p dep B := by
  funext l
  ext1 j
  rw [Pt.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [DepVec.aevalIdL hj, DepVec.aevalIdL hj, hf]
  · simp [aevalId, hj]
/-- 改写后证明系数恒等式。 -/
private theorem depEq_65 (x : Pt p ι S) (I : ProjH dep) (Q : psIdl K dep) :
    (ev K dep (Pt.map (C : S →+* psIdl S dep) x + aevalId p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (isRelBind p dep K Q) =
      ev K dep (Pt.map (C : S →+* psIdl S dep) x + aevalId p dep S) Q := by
    rw [isRelBind, sfE, Pt.add41, wittVectorMapCoeffEq,
      evalE34 (A := psIdl K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine DepVec.wittIffCoeff.2 fun j hj => ?_
    rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, DepVec.aevalIdL hj]
    exact (map_C _ _).trans (congrArg C (depEqCoeff x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor
section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N : ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)
/-- 按条件分段定义aevalEq_400。 -/
private def aevalEq_400 : Pt p (Fin N) (psIdl S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then aevalId p (fun _ : Fin N => m + 1) S l else 0
/-- 逐点定义mvPolyElimInr_5。 -/
private def mvPolyElimInr_5 (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S)) :
    Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl S fun _ : Fin N => m + 1)) :=
  Pt.map ((mapAlgHom (IsScalarTower.toAlgHom K S (psIdl S fun _ : Fin N => m + 1)) :
      MvPolynomial (inrE fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl S fun _ : Fin N => m + 1)) : _ →+* _) z +
    Pt.map ((IsScalarTower.toAlgHom K (psIdl S fun _ : Fin N => m + 1)
      (MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl S fun _ : Fin N => m + 1)) :
      (psIdl S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl S fun _ : Fin N => m + 1)) :
        _ →+* _) (aevalEq_400 p S m j₁ j₂)
/-- 逐点定义wittVector_88。 -/
private def wittVector_88 (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (psIdl S fun _ : Fin N => m + 1) :=
  fun i => WittVector.map (C : S →+* psIdl S fun _ : Fin N => m + 1) (u i) + aevalEq_400 p S m j₁ j₂ (![j₁, j₂] i)
end Shift
section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}
/-- 改写后证明j₁恒等式。 -/
private theorem filterEq_35 (a : ProjH fun _ : Fin N => m + 1) :
    heightOneSpectrumVal_6 m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = heightOneSpectrumVal_6 m j₁ j₂ p a := by
  have h0 : heightOneSpectrumVal_6 m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [heightOneSpectrumVal_6, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v hvAux => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
    rw [arithmeticRoth_39, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold heightOneSpectrumVal_6 at h0 ⊢
  rw [map_add, h0, add_zero]
/-- 用反证法证明两项为零。 -/
private theorem fEqZero_14 {f : ProjH fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : heightOneSpectrumVal_6 m j₁ j₂ p f = 0) : f = 0 := by
  rw [heightOneSpectrumVal_6, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra hNeA
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 hNeA
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 hvAux
  have h := h0 v hmem
  rw [arithmeticRoth_39, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact hvAux ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
/-- 整理多项式得和式恒等式。 -/
private theorem monomialEq_39 {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S))
    (hz : ∀ v : inrE (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : ProjH fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * heightOneSpectrumVal_6 m j₁ j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v hvAux
    rw [hz v (ha v hvAux).1 (ha v hvAux).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, heightOneSpectrumVal_6, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v hvAux => ?_
  rw [arithmeticRoth_39, if_neg (not_or.2 (ha v hvAux)), smul_eq_mul]
  ring
/-- 改写后证明mvPolyElimInr_4恒等式。 -/
private theorem monomialEq_20 (a : ProjH fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    mvPolyElimInr_4 m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [mvPolyElimInr_4, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v hvAux => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v hvAux).1, if_neg (ha v hvAux).2]
/-- 改写后证明所需的q存在。 -/
private theorem monomialEqConstantCoeff {S : Type} [CommRing S] [Algebra K S] (hNeA : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u 1)
    (a : ProjH fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : psIdl K fun _ : Fin 2 => m + 1, mvPolyElimInr_4 m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : inrE fun _ : Fin 2 => m + 1) ^ a v,
    ?_, ?_⟩
  · rw [mvPolyElimInr_4, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v hvAux => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v hvAux)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v hvAux => ?_).trans (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (depEqCoeff u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v hvAux; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => hNeA (e.symm.trans h)
      rw [if_neg h', h, h2]
/-- 分情形证明系数恒等式。 -/
private theorem coeffEqCoeffTwo {S : Type} [CommRing S] [Algebra K S] (hNeA : j₁ ≠ j₂)
    (P : psIdl K fun _ : Fin N => m + 1) (b : ProjH fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (hminAux : ∀ a ∈ P.support, heightOneSpectrumVal_6 m j₁ j₂ p b ≤ heightOneSpectrumVal_6 m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u 1)
    (hz : ∀ v : inrE (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * heightOneSpectrumVal_6 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (coeffTwo m j₁ j₂ K b P) := by
  rw [coeffTwo]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsmImpl : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsmImpl, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂ := by
    intro v hvAux
    rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
    exact hvAux.2
  have hinAux : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
    intro v hvAux
    rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
    exact hvAux.2
  obtain ⟨q, hq1Aux, hq2Aux⟩ := monomialEqConstantCoeff (K := K) hNeA u z h1 h2 _ hinAux
  have hw : heightOneSpectrumVal_6 m j₁ j₂ p b ≤ heightOneSpectrumVal_6 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
    rw [filterEq_35]
    exact hminAux α hα
  rw [hsplit, map_mul, map_mul, monomialEq_39 t z hz _ hout, monomialEq_20 _ hout, hq1Aux,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine fEqZero_14 (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v hvAux => hb v (Finsupp.support_tsub hvAux)) ?_
      have h4 : heightOneSpectrumVal_6 m j₁ j₂ p b = heightOneSpectrumVal_6 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) +
          heightOneSpectrumVal_6 m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (arithmeticRoth_39 m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, hq2Aux]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]
/-- 化简后证明系数恒等式。 -/
private theorem aevalEqEq_66 {S : Type} [CommRing S] (v : inrE fun _ : Fin N => m + 1) :
    (aevalEq_400 p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [aevalEq_400]
  split_ifs
  · exact DepVec.aevalIdEqZero v
  · exact WittVector.zero_coeff _ _ _
/-- 分情形证明系数恒等式。 -/
private theorem aevalEqEqFinsupp {S : Type} [CommRing S] [Algebra K S]
    (J : ProjH fun _ : Fin N => m + 1) (I : ProjH fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (aevalEq_400 p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
      if J = Finsupp.mapDomain (elimInr_15 m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [aevalEqEq_66]
  by_cases hJA : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (inrE fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v hvAux => by rw [if_pos (hJA v hvAux)]
    rw [e, coeff_monomial]
  · push_neg at hJA
    obtain ⟨v, hvAux, hv'⟩ := hJA
    have hrange : v ∉ Set.range (elimInr_15 m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (inrE fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero hvAux (by rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 hvAux)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 hvAux (by rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)
/-- 用外延性验证Function.Injective。 -/
private theorem elimInrGtAdd (hNeA : j₁ ≠ j₂) :
    Function.Injective (elimInr_15 m j₁ j₂ : inrE (fun _ : Fin 2 => m + 1) → inrE fun _ : Fin N => m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [elimInr_15, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact hNeA e | exact hNeA e.symm
  exact key _ _ h'.1
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqFinsupp {S : Type} [CommRing S] [Algebra K S]
    (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S)) (P : psIdl K fun _ : Fin N => m + 1)
    (b : ProjH fun _ : Fin N => m + 1) (I : ProjH fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (mvPolyElimInr_5 p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) P)).coeff b := by
  have key : ∀ (F : MvPolynomial (inrE fun _ : Fin N => m + 1) S) (c : psIdl S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (psIdl S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (psIdl S fun _ : Fin N => m + 1)
          (MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply, coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [mvPolyElimInr_5, eval10 _ _ P (s := insert (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) (isRelBind p _ K P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← sfE, ← sfE, key, aevalEqEqFinsupp, if_pos rfl, mul_one]
  · intro J _ hJA
    rw [← sfE, ← sfE, key, aevalEqEqFinsupp, if_neg hJA, mul_zero]
/-- 改写后证明系数恒等式。 -/
private theorem wittVectorEqAdd_2 {S : Type} [CommRing S] [Algebra K S] (hNeA : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : ProjH fun _ : Fin 2 => m + 1) (Q : psIdl K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (wittVector_88 p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← depEq_65 u I Q, ← coeff_rename_mapDomain _ (elimInrGtAdd hNeA)]
  refine congrArg (fun F : psIdl S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I)) ?_
  have h := sfE ((rename (elimInr_15 m j₁ j₂)).restrictScalars K :
    (psIdl S fun _ : Fin 2 => m + 1) →ₐ[K] psIdl S fun _ : Fin N => m + 1)
    (Pt.map (C : S →+* psIdl S fun _ : Fin 2 => m + 1) u + aevalId p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (evalId5L (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := psIdl S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [wittVector_88, Pt.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine DepVec.wittIffCoeff.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine DepVec.wittIffCoeff.2 fun k hk => ?_
    have hσ : aevalEq_400 p S m j₁ j₂ (![j₁, j₂] i) = aevalId p (fun _ : Fin N => m + 1) S (![j₁, j₂] i) := by
      simp only [aevalEq_400]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, DepVec.aevalIdL (dep := fun _ : Fin N => m + 1) (l := ![j₁, j₂] i) hk,
      DepVec.aevalIdL (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEq_95 {S : Type} [CommRing S] [Algebra K S]
    (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (mvPolyElimInr_5 p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* psIdl S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        aevalEq_400 p S m j₁ j₂ l := by
  simp only [mvPolyElimInr_5, Pi.add_apply, Pt.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqPow_3 {S : Type} [CommRing S] [Algebra K S]
    (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : inrE (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : inrE fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (mvPolyElimInr_5 p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : psIdl S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : aevalEq_400 p S m j₁ j₂ v.1.1 = 0 := by
    simp only [aevalEq_400]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [mvPolyElimInr_5, Pi.add_apply, Pt.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract
/-- 用外延性验证PrimeSupportCond_5。 -/
theorem wittVectorConstantCoeff_6 : PrimeSupportCond_5 := by
  intro p _ K _ S _ _ N m j₁ j₂ hNeA P b hb hminAux u t z hz1Aux hz2 hz I
  have hLogEqBy_12 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := coeffEqCoeffTwo (S := psIdl S fun _ : Fin N => m + 1) hNeA P b hb hminAux
    (wittVector_88 p S m j₁ j₂ u) (C t) (mvPolyElimInr_5 p K S m j₁ j₂ z)
    (by rw [wittVectorEq_95, hz1Aux]; simp [wittVector_88])
    (by rw [wittVectorEq_95, hLogEqBy_12]; simp [wittVector_88])
    (fun v h1 h2 => coeffEqPow_3 z t hz v h1 h2)
  rw [← coeffEqFinsupp z P b I, hE, ← map_pow, coeff_C_mul, wittVectorEqAdd_2 hNeA u I]
end Arithmetic.Roth.Subspace
end
end

/- P.M49624 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)
/-- 逐点定义wittVectorMvPoly_10。 -/
def wittVectorMvPoly_10 {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (psIdl K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)
/-- 用外延性验证差恒等式。 -/
theorem wittVectorEq_88 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (psIdl K fun _ : ι => m + 1) →+* S) (e : psIdl K (fun _ : ι => m + 1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (aevalId p (fun _ : ι => m + 1) K (y b i)) := by
  simp only [mvPolyAux_229, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [wittVectorMvPoly_10, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]
/-- 逐点验证属于nonUnitalSubalgebra。 -/
theorem mvPolyMembership_28 [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : psIdl K fun _ : Fin N => m + 1)
    (nonUnitalSubalgebra : Submodule K (psIdl K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq_4 p K m N y a) Q ∈ nonUnitalSubalgebra)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) Q).coeff α ∈ nonUnitalSubalgebra := by
  set G := ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := psIdl K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq_4 p K m N y fun b => WittVector.mk p fun k => x (b, k)) Q := by
    intro x
    have h := sfE (K := K)
      ((aeval (R := psIdl K fun _ : ι => m + 1) fun v => (C (x v) : psIdl K fun _ : ι => m + 1)).restrictScalars K)
      (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hptAux : Pt.map (((aeval (R := psIdl K fun _ : ι => m + 1) fun v => (C (x v) : psIdl K fun _ : ι => m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (psIdl K fun _ : ι => m + 1) →ₐ[K] psIdl K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (psIdl K fun _ : ι => m + 1) →+* psIdl K fun _ : ι => m + 1)
        (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) =
          wittVectorAevalEq_4 p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [Pt.map, wittVectorEq_88 p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v => by simp)
        (fun u => by simp)]
      simp only [wittVectorAevalEq_4]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, hptAux]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff nonUnitalSubalgebra (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have htRank : ∀ x, eval x H = φ (aeval (R := psIdl K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprodA : (∏ i ∈ d.support, (C (x i) : psIdl K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support, x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, hprodA, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ← smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have hH0 : H = 0 := MvPolynomial.funext fun x => by
    rw [htRank, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, hH0]
  simp
/-- 清分母后证明幂的上界。 -/
theorem finsuppLePow_2 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : psIdl K fun _ : Fin N => m + 1) (γ : ℝ)
    (hQ : Q ∈ smDep p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, WVD.AnalyticAtH (WVD.mvP14 (psIdl K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) 1 m
      (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m) i) := by
    intro i
    unfold mvPolyAux_229
    refine WVD.AnalyticAtH.mprA fun b _ => (WVD.AnalyticAtH.mul (δ := 0) ?_ ?_).ofeqA (add_zero 1)
    · intro j _
      simp only [wittVectorMvPoly_10, WittVector.coeff_mk]
      convert WVD.mvPMem2 (R := psIdl K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact WVD.mvPMem _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := depMem7 (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (WVD.mvP14 (psIdl K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (WVD.monotoneMvP _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact WVD.mvPMem _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (depIffSupp.1 hQ) a ha
      rw [depE] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (domDeg p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((domDeg p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (WVD.mvPIffSupp.1 hmem) α hα
  rw [WVD.finsupp2] at h
  exact_mod_cast Int.le_floor.1 h
end Universal
section IsOpenValCondCond
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)
/-- 逐点定义mvPolyDep。 -/
def mvPolyDep (σ : Type) : WVD.MulSubgroups (MvPolynomial σ (psIdl K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _, add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)
/-- 由hxy推出Monotone。 -/
theorem monotoneAux_48 (σ : Type) : Monotone (mvPolyDep p K ι m σ).F :=
  fun _ _ hxy _ hP β => WVD.monotoneMvP (R := K) _ hxy (hP β)
/-- 整理多项式得属于mvPolyDep。 -/
theorem prodMemFinsupp_3 {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (psIdl K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (mvPolyDep p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (mvPolyDep p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (psIdl K fun _ : ι => m + 1)) r ∈ (mvPolyDep p K ι m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact WVD.mvPMem _ _
    · exact zero_mem _
  have h := WVD.MulSubgroups.mvPLeSupp (R := K) (mvPolyDep p K ι m σ) (monotoneAux_48 p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h
/-- 逐点验证属于smDep。 -/
theorem pMemSubmodDep_6 {P : psIdl K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p : ℝ) ^ m) :
    P ∈ smDep p (fun _ : ι => m + 1) K 1 γ := by
  refine depIffSupp.2 fun μ hμ => ?_
  have h1 := (WVD.mvPIffSupp.1 hP) μ hμ
  rw [WVD.finsupp2] at h1
  have h2 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ μ
  have hind : (valLtOne2 (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [valLtOne2]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (dep3 p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : idlEqP p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end IsOpenValCondCond
/-- 逐点验证PrimeInfiniteCond_6。 -/
theorem mvPolyCoeff_12 : PrimeInfiniteCond_6 := by
  intro p _ K _ _ ι _ _ N m y Q γ nonUnitalSubalgebra hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (psIdl K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have htrAux : ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K σ m N y fun b => WittVector.mk p fun k => f (b, k)) Q := by
    refine DFunLike.congr_fun (evalId5L fun i => ?_) Q
    simp only [mvPolyAux_229, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K σ m N y fun b => WittVector.mk p fun k => f (b, k)) Q =
      aeval (R := psIdl K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) Q) := by
    have h := sfE (K := K) ((aeval (R := psIdl K fun _ : ι => m + 1) f).restrictScalars K)
      (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hptAux : Pt.map (((aeval (R := psIdl K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (psIdl K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (psIdl K fun _ : ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (psIdl K fun _ : ι => m + 1) →+* MvPolynomial σ (psIdl K fun _ : ι => m + 1))
        (mvPolyAux_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPoly_10 p K m)) =
          mvPolyAux_229 p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [Pt.map, wittVectorEq_88 p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, hptAux]
  have hFMemIntermediateField : ∀ v, f v ∈ (mvPolyDep p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with hvAux
    · exact ha v.1 v.2 hvAux β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [htrAux, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (mvPolyMembership_28 p K m y Q nonUnitalSubalgebra hNN α) ?_
  refine pMemSubmodDep_6 p K ι m (prodMemFinsupp_3 p K ι m σ c f hFMemIntermediateField α β) ?_
  have hw := finsuppLePow_2 p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring
end Arithmetic.Roth.Subspace
end
end

/- P.M54922 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF.PPM.WCP MvPolynomial
/-- 逐点定义finsuppWeight_19。 -/
def finsuppWeight_19 (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => s v.1.1 * p ^ v.1.2) a
/-- 逐点定义PolyCarrier。 -/
abbrev PolyCarrier (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (psIdl K fun _ : Fin N => m + 1)
/-- 逐点定义PolyCarrierCarrier。 -/
abbrev PolyCarrierCarrier (K : Type) [Field K] (m N : ℕ) : Type := psIdl (PolyCarrier K m N) fun _ : Fin N => m + 1
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 逐点定义polynomialCarrier。 -/
def polynomialCarrier (m N : ℕ) (j : Fin N) : Pt p (Fin N) (PolyCarrier K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : PolyCarrier K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    Pt.map ((Polynomial.CAlgHom : (psIdl K fun _ : Fin N => m + 1) →ₐ[K] PolyCarrier K m N) :
      (psIdl K fun _ : Fin N => m + 1) →+* PolyCarrier K m N) (aevalId p (fun _ : Fin N => m + 1) K) l
/-- 用归纳法证明幂恒等式。 -/
theorem depEqFinsuppWeight_2 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (τ : B) (s : ι → ℕ) (V : Pt p ι B) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ finsuppWeight_19 p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_19]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : psIdl K dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul_monomial, one_mul]
    have hw : finsuppWeight_19 p s (a + b) = finsuppWeight_19 p s a + finsuppWeight_19 p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, depEqCoeff]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, WVD.wittEqCoeff]
    simp only [finsuppWeight_19, Finsupp.weight_single, smul_eq_mul]
    ring
omit [Fact p.Prime] in
/-- 用归纳法证明ev恒等式。 -/
theorem depEqMonom {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : ProjH dep) :
    ev K dep (aevalId p dep B) (monomial a 1 : psIdl K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : psIdl K dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : psIdl B dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, depEqCoeff, DepVec.aevalIdEqZero]
/-- 用归纳法证明finsuppWeight_19恒等式。 -/
theorem finsuppWeightEqPow {ι : Type} {m : ℕ} (s : ι → ℕ) (a : ProjH fun _ : ι => m + 1) :
    (finsuppWeight_19 p s a : ℝ) = idlEqP p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_19, idlEqP]
  | add a b ha hb =>
    have h1 : finsuppWeight_19 p s (a + b) = finsuppWeight_19 p s a + finsuppWeight_19 p s b := map_add _ _ _
    have h2 : idlEqP p (fun l => (s l : ℝ)) (a + b) = idlEqP p (fun l => (s l : ℝ)) a + idlEqP p (fun l => (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [finsuppWeight_19, idlEqP, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, natBd]
    push_cast
    field_simp
    ring
/-- 整理多项式得ev恒等式。 -/
theorem polynomialCarrier_2 {m N : ℕ} (j : Fin N) (b : ProjH fun _ : Fin N => m + 1) (r : K) :
    ev K _ (polynomialCarrier (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) b := by
  have h1 : (monomial b r : psIdl K fun _ : Fin N => m + 1) = C r * monomial b 1 := by rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (polynomialCarrier (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (Pt.map ((Polynomial.CAlgHom : (psIdl K fun _ : Fin N => m + 1) →ₐ[K] PolyCarrier K m N) :
          (psIdl K fun _ : Fin N => m + 1) →+* PolyCarrier K m N) (aevalId p (fun _ : Fin N => m + 1) K)) (monomial b 1) :=
    depEqFinsuppWeight_2 _ _ _ _
  have h3 : ev K _ (polynomialCarrier (p := p) (K := K) m N j) (C r) = algebraMap K (PolyCarrier K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← sfE, depEqQ, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring
/-- 改写后证明系数恒等式。 -/
theorem polynomialCoeff_4 {m N : ℕ} (j : Fin N) (R : psIdl K fun _ : Fin N => m + 1)
    (a : ProjH fun _ : Fin N => m + 1) :
    ((ev K _ (polynomialCarrier (p := p) (K := K) m N j) R).coeff
      (finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [polynomialCarrier_2, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]
end
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 用反证法证明PrimeCharPCond_45。 -/
theorem powPosOut : PrimeCharPCond_45 := by
  intro p _ K _ _ N m srMvP2 P δ c hdetAux hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = valLtOne2 {j} := by
    funext l
    simp only [valLtOne2, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : PolyCarrier K m N →ₐ[K] PolyCarrierCarrier K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have hCAlgHom : ∀ b, ι₂ b = C b := fun b => rfl
  set finrankEqLinearMap : PolyCarrierCarrier K m N := C Polynomial.X with hEMem3
  set τ : WittVector p (PolyCarrierCarrier K m N) := WittVector.teichmuller p finrankEqLinearMap with hτ
  set algebraMapInl_3 : Pt p (Fin N) (PolyCarrierCarrier K m N) :=
    Pt.map (ι₂ : PolyCarrier K m N →+* PolyCarrierCarrier K m N) (polynomialCarrier (p := p) (K := K) m N j) with hxE
  set sgEquiv3 : Matrix (Fin N) (Fin N) (WittVector p (PolyCarrierCarrier K m N)) :=
    srMvP2.map (WittVector.map (algebraMap K (PolyCarrierCarrier K m N))) with hCm
  set ε : Pt p (Fin N) (PolyCarrierCarrier K m N) := aevalId p (fun _ : Fin N => m + 1) (PolyCarrier K m N) with hε
  set ε' : Fin N → WittVector p (PolyCarrierCarrier K m N) := Matrix.mulVec sgEquiv3⁻¹ ε with hε'
  set η : Pt p (Fin N) (PolyCarrierCarrier K m N) := fun l => τ * ε l with hη
  set hEMembership_4 : Pt p (Fin N) (PolyCarrierCarrier K m N) :=
    Pt.map (ev K (fun _ : Fin N => m + 1) algebraMapInl_3 : (psIdl K fun _ : Fin N => m + 1) →+* PolyCarrierCarrier K m N)
      (wittVectorAevalEq p K m N srMvP2) with hEEq_2
  set V : Pt p (Fin N) (PolyCarrierCarrier K m N) := fun l =>
    WittVector.map (ι₂ : PolyCarrier K m N →+* PolyCarrierCarrier K m N)
        (Pt.map ((Polynomial.CAlgHom : (psIdl K fun _ : Fin N => m + 1) →ₐ[K] PolyCarrier K m N) :
          (psIdl K fun _ : Fin N => m + 1) →+* PolyCarrier K m N) (aevalId p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : Pt p (Fin N) (PolyCarrierCarrier K m N) := fun l => τ ^ (Pi.single j 1 : Fin N → ℕ) l * V l with hW
  have hWx : ∀ l, W l = algebraMapInl_3 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, Pt.map, polynomialCarrier, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, hCAlgHom, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit sgEquiv3.det := by
    have h : sgEquiv3.det = WittVector.map (algebraMap K (PolyCarrierCarrier K m N)) srMvP2.det := (RingHom.map_det _ srMvP2).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hdetAux).map _
  have hinv : ∀ i, ∑ j', sgEquiv3 i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec sgEquiv3 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have hptAux : ∀ i, WittVector.truncate (m + 1)
      (Pt.map (ev K (fun _ : Fin N => m + 1) W : (psIdl K fun _ : Fin N => m + 1) →+* PolyCarrierCarrier K m N)
        (wittVectorAevalEq p K m N srMvP2) i) = WittVector.truncate (m + 1) ((hEMembership_4 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, hEEq_2, wittVectorEq_39, wittVectorEq_39, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [hCm, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (wittVectorAevalEq p K m N srMvP2) P) = ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P := by
    rw [sfE]
    exact DFunLike.congr_fun (evalId5L hptAux) P
  have hWLePow : ev K _ W (ev K _ (wittVectorAevalEq p K m N srMvP2) P) ∈ Ideal.span {finrankEqLinearMap ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N srMvP2) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ idlEqP p (valLtOne2 {j}) a := by
        have h := hP j
        rw [smDep3, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := finsuppWeightEqPow (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have hWa : ev K _ W (monomial a 1) = finrankEqLinearMap ^ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a * ev K _ V (monomial a 1) :=
      depEqFinsuppWeight_2 finrankEqLinearMap _ V a
    rw [show (monomial a (Q.coeff a) : psIdl K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, hWa, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  have htermA : ∀ J, ev K (fun _ : Fin N => m + 1) hEMembership_4 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (polynomialCarrier (p := p) (K := K) m N j) (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K J P)) *
        Polynomial.X ^ finsuppWeight_19 p (fun _ : Fin N => 1) J) := by
    intro J
    have hOneBd22 : ev K _ η (monomial J 1) = finrankEqLinearMap ^ finsuppWeight_19 p (fun _ : Fin N => 1) J * ev K _ ε (monomial J 1) := by
      have h := depEqFinsuppWeight_2 (p := p) (K := K) finrankEqLinearMap (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [hEEq_2, ← sfE, hxE, ← sfE, hOneBd22, hε, depEqMonom, hCAlgHom, hEMem3, ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_monomial, mul_one]
  have hcoefA : (ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P).coeff I =
      ev K _ (polynomialCarrier (p := p) (K := K) m N j) (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K I P)) *
        Polynomial.X ^ finsuppWeight_19 p (fun _ : Fin N => 1) I := by
    rw [eval10 hEMembership_4 η P (Finset.subset_insert I _), coeff_sum]
    simp only [htermA, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, differentiableAt33⟩ := Ideal.mem_span_singleton.1 (hG ▸ hWLePow)
  have hPointSubmodEqBy : ev K _ (polynomialCarrier (p := p) (K := K) m N j) (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K I P)) *
      Polynomial.X ^ finsuppWeight_19 p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← hcoefA, differentiableAt33, hEMem3, ← C_pow, coeff_C_mul]
  rw [smDep3, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1 (Finset.mem_coe.1 ha)
  have hk2Aux : k ≤ finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a + finsuppWeight_19 p (fun _ : Fin N => 1) I := by
    by_contra hlt
    have h := congrArg (fun f : PolyCarrier K m N => f.coeff
      (finsuppWeight_19 p (Pi.single j 1 : Fin N → ℕ) a + finsuppWeight_19 p (fun _ : Fin N => 1) I)) hPointSubmodEqBy
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← polynomialCoeff_4 (p := p) j, h]
    simp
  have h3 := finsuppWeightEqPow (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := finsuppWeightEqPow (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h6Aux : (k : ℝ) ≤ (idlEqP p (valLtOne2 {j}) a + idlEqP p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hk2Aux
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ idlEqP p (valLtOne2 {j}) a + idlEqP p 1 I := le_of_mul_le_mul_right (h5.trans h6Aux) hp
  change δ - c ≤ idlEqP p (valLtOne2 {j}) a
  linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M32843 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
private theorem cardMembership_6 {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, WVD.AnalyticAtH Φ γ m (c i)) : WVD.AnalyticAtH Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact WVD.AnalyticAtH.ackMem
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).ofeqA
      (by push_cast; ring)
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem cardDet_2 {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ} (M : Matrix n n (WittVector p S))
    (h : ∀ i j, WVD.AnalyticAtH Φ γ m (M i j)) : WVD.AnalyticAtH Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine WVD.AnalyticAtH.mprA fun σ _ => ?_
  have hp := cardMembership_6 (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.exAlgClos
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem wittVector_96 (k : ℕ) : WVD.AnalyticAtH Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((WVD.AnalyticAtH.ackMem (p := p) (Φ := Φ) (m := m)).exAlgClos.pow k).ofeqA (by simp)
end Weight
section SequenceOfBlowupsPullback_2
variable {N : ℕ}
/-- 用外延性验证Function.Injective。 -/
private theorem injectiveAux_120 (j : Fin N) : Function.Injective (inrCarrier j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [inrCarrier] at h'
  ext
  split_ifs at h' <;> omega
/-- 分情形证明所需的i'存在。 -/
private theorem iEq_9 {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), inrCarrier j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [inrCarrier]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [inrCarrier]
    split_ifs <;> omega
/-- 用外延性验证inrCarrier恒等式。 -/
private theorem succAboveEq {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) : inrCarrier j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [inrCarrier, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end SequenceOfBlowupsPullback_2
/-- 逐点验证和式为零。 -/
private theorem matrixEqZero_107 {R : Type*} [CommRing R] {n : ℕ} (Y : Fin n → Fin (n + 1) → R)
    (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) = 0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring
section TruncCarrier
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem depSubfield (l : ι) :
    WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aevalId p (fun _ : ι => m + 1) K l) :=
  (depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).ofeqA (by simp)
/-- 由WVD.monotoneMvP推出Monotone。 -/
private theorem monotoneDep : Monotone (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  WVD.monotoneMvP _
/-- 化简后证明系数恒等式。 -/
private theorem aevalEqEqBottom (l : ι) :
    (aevalId p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : ι => m + 1) := by
  simp [aevalId]
  rfl
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem depGtUniv_2 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (wittVector_44 p K m y j) :=
  ((wittVector_96 (j : ℕ)).mul (cardDet_2 _ fun _ _ => depSubfield p K m _)).ofeqA (by simp)
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqMatrix {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (wittVector_44 p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i => (aevalId p (fun _ : ι => m + 1) K (y b (inrCarrier j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, wittVector_44, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl
/-- 用外延性验证和式恒等式。 -/
private theorem grpOverEqCoeff [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j) = (wittVector_44 p K m y j).coeff 0 ^ p ^ m := by
  rw [coeffEqMatrix, ← iterateFrobenius_def (p := p)]
  simp only [mvPolyAux_38, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [grpOver, iterateFrobenius_def]
/-- 由整数约束推出和式为零。 -/
private theorem aevalEqEqZero_11 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N) (b : Fin (N - 1)) :
    ∑ i, (aevalId p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (wittVector_44 p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (matrixEqZero_107 (fun b i => (aevalId p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [coeffEqMatrix]
  simp only [succAboveEq]
/-- 用外延性验证系数非零。 -/
private theorem coeffNeZero_17 {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (wittVector_44 p K m y j).coeff 0 ≠ 0 := by
  rw [coeffEqMatrix]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → inrE fun _ : ι => m + 1 := fun x => ⟨(y x.1 (inrCarrier j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (inrCarrier j i) = y b' (inrCarrier j i') := congrArg (fun v : inrE fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, inrCarrier j i) : Fin (N - 1) × Fin N) = (b', inrCarrier j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, injectiveAux_120 j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i => (aevalId p (fun _ : ι => m + 1) K (y b (inrCarrier j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, rename_X,
      aevalEqEqBottom] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K ((map_eq_zero_iff _ (rename_injective f hf)).1 h)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 分情形证明所需的c存在。 -/
private theorem aevalEqEq_77 {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N} (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (psIdl K fun _ : ι => m + 1),
      (∀ b, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * aevalId p (fun _ : ι => m + 1) K (y b i) = if i = j then wittVector_44 p K m y j₁ else 0) ∧
      (∑ b, c b * aevalId p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(wittVector_44 p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := iEq_9 hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (psIdl K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => aevalId p (fun _ : ι => m + 1) K (y b (inrCarrier j₁ i))
  have hminAux : wittVector_44 p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have mulLeAdd : ∀ i, i ≠ j₁ → ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aevalId p (fun _ : ι => m + 1) K (y b i) =
      if i = j then wittVector_44 p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := iEq_9 hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, hminAux, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (injectiveAux_120 j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, mulLeAdd, ?_⟩
  · refine ((wittVector_96 (j₁ : ℕ)).mul ?_).ofeqA (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (cardDet_2 (γ := 1) _ fun r s => ?_).ofeqA (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact WVD.AnalyticAtH.ackMem.mono (monotoneDep p K m) zero_le_one
      · exact WVD.AnalyticAtH.aevalIff
    · exact depSubfield p K m _
  · have hcoordEach : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (aevalId p (fun _ : ι => m + 1) K (y b i)).coeff 0 = if i = j then (wittVector_44 p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (mulLeAdd i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
      exact h
    have hz : (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aevalId p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 * (aevalId p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (aevalId p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (wittVector_44 p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, aevalEqEqZero_11 p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [hcoordEach i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz, hcoordEach j hj,
      if_pos rfl] at key
    have e : (wittVector_44 p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aevalId p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (wittVector_44 p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (coeffNeZero_17 p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end TruncCarrier
/-- 由hy推出PrimeCharPCond_119。 -/
theorem depSubfield_5 : PrimeCharPCond_119 := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨depSubfield p K m, depGtUniv_2 p K m y, grpOverEqCoeff p K m y,
    fun _ _ hj => aevalEqEq_77 p K m y hy hj⟩
end Arithmetic.Roth.Subspace
end
end
