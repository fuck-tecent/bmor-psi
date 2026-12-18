import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M66337 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
noncomputable section
namespace APF.PPM.WCP.BinDeg3
variable {σ : Type} {w : σ → ℝ}
/-- 改写后证明Finsupp.weight非负。 -/
theorem logNonneg5 (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _
variable [Finite σ]
/-- 用归纳法证明乘积的上界。 -/
theorem cardNonneg_2 (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts4 (w := w) (P := (· ≤ T)) hT]
  | insert v s hvAux ih =>
    have hv0Aux := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hvAux, Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.factorial_succ]
    refine submFgIffFinDim hv0Aux fun T hrec hT => ?_
    rw [pts5 hw hvAux (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (pts w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : pts w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((logNonneg5 hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith
end APF.PPM.WCP.BinDeg3
end
end

/- P.M26543 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
/-- 以乘积定义mvPolyAux_221。 -/
def mvPolyAux_221 {K : Type} [Field K] {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    MvPolynomial (Fin 2) K :=
  C g₀ * ∏ w ∈ Finset.univ.erase v, (X 1 - C (θ w) * X 0)
/-- 要求所需的h存在。 -/
def InjectiveMvPolyCond_2 : Prop :=
  ∀ (K : Type) [Field K] (q C N : ℕ) (g₀ : K) (θ : Fin q → K), 1 ≤ q → g₀ ≠ 0 →
      Function.Injective θ → q * C ≤ N →
    ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous N →
      ∃ h : Fin q → MvPolynomial (Fin 2) K, (∀ v, (h v).IsHomogeneous (N - (q - 1) * C)) ∧
        P = ∑ v, h v * mvPolyAux_221 g₀ θ v ^ C
end Arithmetic.HomogSquarefreeCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open Finset
section OneVariable
open Polynomial
variable {K : Type} [Field K]
/-- 分情形证明所需的r存在。 -/
theorem natDegreeEqUniv {q : ℕ} (e N : ℕ) (θ : Fin q → K) (v₀ : Fin q)
    (hθ : Function.Injective θ) (hN : q * e ≤ N) (p : K[X]) (hp : p.natDegree ≤ N) :
    ∃ r : Fin q → K[X], (∀ v, (r v).natDegree ≤ N - (q - 1) * e) ∧
      p = ∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e := by
  classical
  have : Nonempty (Fin q) := ⟨v₀⟩
  have hq : 1 ≤ q := Fin.pos v₀
  have hqe : (q - 1) * e + e = q * e := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega]
    ring
  set L : Fin q → K[X] := fun w => (X - C (θ w)) ^ e
  have hmonAux : ∀ w, (L w).Monic := fun w => (monic_X_sub_C _).pow _
  have hCastRingHomEqBy : ∀ w, (L w).natDegree = e := fun w => by simp [L]
  have hcop : Pairwise (Function.onFun IsCoprime L) := fun a b hab =>
    (pairwise_coprime_X_sub_C hθ hab).pow
  obtain ⟨μ, hμ⟩ := exists_sum_eq_one_iff_pairwise_coprime'.mpr hcop
  set f : Fin q → K[X] := fun v => ∏ w ∈ univ.erase v, L w
  have hμ' : ∑ v, μ v * f v = 1 := by simpa [f, Finset.compl_singleton] using hμ
  have hMonicEqMonicProdOfMonic_2 : ∀ v, (f v).Monic := fun v => monic_prod_of_monic _ _ fun w _ => hmonAux w
  have hfdegCore : ∀ v, (f v).natDegree = (q - 1) * e := fun v => by
    rw [natDegree_prod_of_monic _ _ fun w _ => hmonAux w]
    simp [hCastRingHomEqBy, Finset.card_erase_of_mem]
  have hF : ∀ v, L v * f v = ∏ w, L w := fun v => Finset.mul_prod_erase _ _ (mem_univ v)
  set R : Fin q → K[X] := fun v => Polynomial.modByMonic (p * μ v) (L v)
  set Q : Fin q → K[X] := fun v => (p * μ v) /ₘ L v
  set S : K[X] := (∑ v, Q v) * L v₀
  set r : Fin q → K[X] := fun v => R v + if v = v₀ then S else 0
  have hsum : p = ∑ v, r v * f v := by
    calc p = p * ∑ v, μ v * f v := by rw [hμ', mul_one]
      _ = ∑ v, (p * μ v) * f v := by
            rw [Finset.mul_sum]
            simp only [mul_assoc]
      _ = ∑ v, (R v + L v * Q v) * f v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [modByMonic_add_div]
      _ = ∑ v, R v * f v + (∑ v, Q v) * ∏ w, L w := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← hF v]; ring
      _ = ∑ v, r v * f v := by
            simp only [r, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', mem_univ, ite_true, S, ← hF v₀]
            ring
  have hDegreeLeMul : ∀ v, (R v).natDegree + (q - 1) * e ≤ N := fun v => by
    by_cases h0 : R v = 0
    · rw [h0, natDegree_zero]; omega
    · have := natDegree_lt_natDegree h0 (degree_modByMonic_lt (p * μ v) (hmonAux v))
      rw [hCastRingHomEqBy] at this
      omega
  refine ⟨r, fun v => ?_, hsum⟩
  by_cases hvAux : v = v₀
  · subst hvAux
    have hrestA : r v * f v = p - ∑ w ∈ univ.erase v, R w * f w := by
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [hsum]
      rw [← Finset.add_sum_erase _ _ (mem_univ v)]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [r, Finset.ne_of_mem_erase hw]
    have hle : (r v * f v).natDegree ≤ N := by
      rw [hrestA]
      refine (natDegree_sub_le _ _).trans (max_le hp ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
      exact (natDegree_mul_le).trans (by rw [hfdegCore]; exact hDegreeLeMul w)
    by_cases h0 : r v = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_mul h0 (hMonicEqMonicProdOfMonic_2 v).ne_zero, hfdegCore] at hle
      omega
  · have : r v = R v := by simp [r, hvAux]
    rw [this]
    have := hDegreeLeMul v
    omega
end OneVariable
open MvPolynomial
variable {K : Type} [Field K]
/-- 取mvPolyPoly_5为aeval ![1, Polynomial.X]。 -/
def mvPolyPoly_5 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![1, Polynomial.X]
/-- 以求和定义aevalEq_19。 -/
def aevalEq_19 (M : ℕ) : Polynomial K →ₗ[K] MvPolynomial (Fin 2) K where
  toFun p := ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i
  map_add' p p' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]
/-- 由定义得aevalEq_19恒等式。 -/
theorem aevalEqEqRange (M : ℕ) (p : Polynomial K) :
    aevalEq_19 M p = ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i := rfl
/-- 由整数约束推出aevalEq_19。 -/
theorem aevalEqHomog (M : ℕ) (p : Polynomial K) : (aevalEq_19 M p).IsHomogeneous M := by
  rw [aevalEqEqRange]
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := ((isHomogeneous_C (Fin 2) (p.coeff i)).mul
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) (M - i))).mul
    (isHomogeneous_X_pow (R := K) (1 : Fin 2) i)
  convert this using 1
  omega
/-- 改写后证明mvPolyPoly_5恒等式。 -/
theorem aevalEqEqP {M : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ M) :
    mvPolyPoly_5 (aevalEq_19 M p) = p := by
  rw [aevalEqEqRange, map_sum]
  conv_rhs => rw [p.as_sum_range' (M + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mvPolyPoly_5, Polynomial.C_mul_X_pow_eq_monomial]
/-- 改写后证明mvPolyPoly_5的上界。 -/
theorem aevalEqLeM (M : ℕ) (p : Polynomial K) :
    (mvPolyPoly_5 (aevalEq_19 M p)).natDegree ≤ M := by
  rw [aevalEqEqRange, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simpa [mvPolyPoly_5, Polynomial.C_eq_algebraMap] using
    (Polynomial.natDegree_C_mul_X_pow_le (p.coeff i) i).trans hi'
/-- 由整数约束推出aevalEq_19恒等式。 -/
theorem aevalEqEqP_2 {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    aevalEq_19 M (mvPolyPoly_5 P) = P := by
  classical
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegAux : d 0 + d 1 = M := by
    have := hP (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [Fin.sum_univ_two] using this
  have hMonomialEqPoly : mvPolyPoly_5 (monomial d (P.coeff d)) =
      Polynomial.C (P.coeff d) * Polynomial.X ^ (d 1) := by
    simp [mvPolyPoly_5, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
        Polynomial.C_eq_algebraMap]
  rw [hMonomialEqPoly, aevalEqEqRange, Finset.sum_eq_single (d 1)]
  · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      show M - d 1 = d 0 by omega, mul_assoc]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h
/-- 改写后证明mvPolyPoly_5的上界。 -/
theorem natDegreeLeTotalDegree_2 {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    (mvPolyPoly_5 P).natDegree ≤ M := by
  rw [← aevalEqEqP_2 hP]
  exact aevalEqLeM M _
/-- 化简后证明mvPolyPoly_5恒等式。 -/
theorem polynomialEq_102 {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    mvPolyPoly_5 (mvPolyAux_221 g₀ θ v) =
      Polynomial.C g₀ * ∏ w ∈ univ.erase v, (Polynomial.X - Polynomial.C (θ w)) := by
  simp [mvPolyPoly_5, mvPolyAux_221, map_prod, Polynomial.C_eq_algebraMap]
/-- 化简后证明mvPolyAux_221。 -/
theorem isHomogeneousAux_57 {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    (mvPolyAux_221 g₀ θ v).IsHomogeneous (q - 1) := by
  have hlinAux : ∀ w, (X 1 - C (θ w) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := fun w =>
    (isHomogeneous_X K 1).sub (by simpa using (isHomogeneous_C (Fin 2) (θ w)).mul
                                    (isHomogeneous_X K 0))
  have := (isHomogeneous_C (Fin 2) g₀).mul (IsHomogeneous.prod (univ.erase v)
      (fun w => X 1 - C (θ w) * X 0) (fun _ => 1) fun w _ => hlinAux w)
  unfold mvPolyAux_221
  convert this using 1
  simp [Finset.card_erase_of_mem]
/-- 由整数约束推出该结论。 -/
theorem mvPolyAevalEq_2 : InjectiveMvPolyCond_2 := by
  intro K _ q e N g₀ θ hq hg₀ hθ hN P hP
  classical
  set v₀ : Fin q := ⟨0, hq⟩
  obtain ⟨r, hr, hsum⟩ := natDegreeEqUniv e N θ v₀ hθ hN (mvPolyPoly_5 P)
    (natDegreeLeTotalDegree_2 hP)
  set h : Fin q → MvPolynomial (Fin 2) K :=
    fun v => aevalEq_19 (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v) with hh
  refine ⟨h, fun v => aevalEqHomog _ _, ?_⟩
  have hdegAux : ∀ v, (Polynomial.C (g₀ ^ e)⁻¹ * r v).natDegree ≤ N - (q - 1) * e := fun v =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hr v)
  have hRHSCore : (∑ v, h v * mvPolyAux_221 g₀ θ v ^ e).IsHomogeneous N := by
    refine IsHomogeneous.sum _ _ _ fun v _ => ?_
    have := (aevalEqHomog (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v)).mul
      ((isHomogeneousAux_57 g₀ θ v).pow e)
    convert this using 1
    have : (q - 1) * e ≤ q * e := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  rw [← aevalEqEqP_2 hP, ← aevalEqEqP_2 hRHSCore]
  congr 1
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hNeA : g₀ ^ e ≠ 0 := pow_ne_zero _ hg₀
  rw [map_mul, map_pow, hh, aevalEqEqP (hdegAux v), polynomialEq_102, mul_pow,
    Finset.prod_pow, ← Polynomial.C_pow, mul_comm (Polynomial.C (g₀ ^ e)⁻¹) (r v), mul_assoc,
    ← mul_assoc (Polynomial.C (g₀ ^ e)⁻¹), ← Polynomial.C_mul, inv_mul_cancel₀ hNeA, Polynomial.C_1,
    one_mul]
end Arithmetic.HomogSquarefreeCond
end
end
end

/- P.M72677 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIcc
/-- 由多项式不等式推出幂的上界。 -/
theorem sizeBound_8 {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have hn : 2 * n * x ≤ 1 := by linarith
    have ih := mul_le_mul_of_nonneg_right (sizeBound_8 hx n hn) (by linarith : 0 ≤ 1 + x)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn hx]
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_126 {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ) (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n :=
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ (1 + 2 * n * ε) * Δ ^ n := mul_le_mul_of_nonneg_right (sizeBound_8 hε n hn) (pow_nonneg hΔ n)
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_143 {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n :=
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΔ n)
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -ε) (by linarith) n
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n
section Cells
variable {B : Type} [Fintype B] [DecidableEq B]
/-- 逐点定义framePre。 -/
def framePre (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊
variable {q : B → ℝ} {a Δ : ℝ}
/-- 改写后证明属于framePre。 -/
theorem frameIffMul (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ framePre q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  rw [framePre, Fintype.mem_piFinset]
  refine forall_congr' fun β => ?_
  have pos : 0 < q β := one_pos.trans_le (hq β)
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ pos, div_lt_iff₀ pos]
/-- 由线性关系推出基数至多为一。 -/
theorem icoCard {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (le_add_of_nonneg_right hy)), abs_le]
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one hx
  have h₃ := Nat.le_ceil (x + y)
  have h₄ := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith
/-- 由线性关系推出基数的上界。 -/
theorem insertLeSubfield (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((framePre q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => Nat.cast_nonneg _) fun β _ => ?_
  have pos : 0 ≤ q β := zero_le_one.trans (hq β)
  have h := (abs_le.1 (icoCard (mul_nonneg ha pos) (mul_nonneg hΔ pos))).2
  rw [add_mul]
  linarith [hq β]
/-- 由线性关系推出乘积的上界。 -/
theorem cardLeFramePre (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((framePre q a Δ).card : ℝ) := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have pos : ∀ β, 0 ≤ q β := fun β => zero_le_one.trans (hq β)
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (pos β) (sub_nonneg.2 hΔ)) fun β _ => ?_
  have h := (abs_le.1 (icoCard (mul_nonneg ha (pos β)) (mul_nonneg (zero_le_one.trans hΔ) (pos β)))).1
  rw [add_mul]
  linarith [hq β]
end Cells
section CastMatrixCond
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}
/-- 改写后证明所需的t存在。 -/
theorem sumBd12 (hV : 0 < V) (hT : V ≤ T.card) (hc : 0 ≤ c) (h : ∑ t ∈ T, f t ≤ V * c) : ∃ t ∈ T, f t ≤ c := by
  have ne : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (hV.trans_le hT))
  refine Finset.exists_le_of_sum_le ne (h.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
/-- 改写后证明所需的t存在。 -/
theorem cBound_31 (ne : T.Nonempty) (hT : T.card ≤ V) (hc : 0 ≤ c) (h : V * c ≤ ∑ t ∈ T, f t) :
    ∃ t ∈ T, c ≤ f t := by
  refine Finset.exists_le_of_sum_le ne (le_trans ?_ h)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
end CastMatrixCond
/-- 由多项式不等式推出所需的t存在。 -/
theorem jLeRk {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V) (hr : 0 < r)
    (hη : 0 ≤ η) (existsCongr : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (hCardLeExp_2 : T₁.card ≤ (1 + η) * V) (cellsAux_28 : (1 - η) * V ≤ T₂.card)
    (cells27 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (hSumLeAdd : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (hSumLeMul_2 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') :
    ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have hVr : 0 < V * r := mul_pos hV hr
  obtain ⟨t', ht', up⟩ : ∃ t' ∈ T₂, m t' ≤ (1 + 4 * η) * r := by
    refine sumBd12 (mul_pos (by linarith) hV) cellsAux_28 (by positivity) (hSumLeAdd.trans ?_)
    have : 1 + η ≤ (1 - η) * (1 + 4 * η) := by nlinarith
    nlinarith
  obtain ⟨t, ht, low⟩ : ∃ t ∈ T₁, ε * ((1 - 3 * η) * r) ≤ ε * m t - k t := by
    refine cBound_31 ne hCardLeExp_2 (mul_nonneg hε.le (mul_nonneg (by linarith) hr.le)) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left cells27 hε.le
    have h₂ : 0 ≤ η ^ 2 * (ε * (V * r)) := by positivity
    nlinarith
  have mid := (step t ht t' ht').trans up
  have hMulEqMulNonneg_4 : 0 ≤ η * r := mul_nonneg hη hr.le
  have small : k t ≤ η * r := by
    have h₁ := mul_le_mul_of_nonneg_left mid hε.le
    have h₂ := mul_le_mul_of_nonneg_right hε' (hk t)
    have h₃ := mul_le_mul_of_nonneg_right hε' hMulEqMulNonneg_4
    nlinarith
  have facBd : (1 - 3 * η) * r ≤ m t := le_of_mul_le_mul_left (by linarith [hk t]) hε
  exact ⟨t, ht, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
end APF.PPM.WittGeo.RPosPiUnivIcc
end
end

/- P.M79885 -/
/- 追踪维特向量运算对加权滤过的影响。 -/
section
section
open Polynomial
namespace Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc
section Weights
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
/-- 用归纳法证明该结论。 -/
theorem isWeightedHomogeneous_4 {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have hlowAux : IsWeightedHomogeneous w (∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w
      (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr hlowAux)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm
/-- 按条件分段定义arithAllDegreesForm_10。 -/
def arithAllDegreesForm_10 (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2
omit [Fact p.Prime] in
/-- 改写后证明rename。 -/
theorem isWeightedHomogeneousEqPow (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithAllDegreesForm_10 p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (arithAllDegreesForm_10 p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (arithAllDegreesForm_10 p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [arithAllDegreesForm_10]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']
/-- 改写后证明WittVector.wittAdd。 -/
theorem isWeightedHomogeneousWittVector_2 (δ n : ℕ) :
    IsWeightedHomogeneous (arithAllDegreesForm_10 p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine isWeightedHomogeneous_4 p (arithAllDegreesForm_10 p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogeneousEqPow p δ δ 0 n
    have h1 := isWeightedHomogeneousEqPow p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1
/-- 改写后证明WittVector.wittMul。 -/
theorem isWeightedHomogeneousWittVector (δ ε n : ℕ) :
    IsWeightedHomogeneous (arithAllDegreesForm_10 p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine isWeightedHomogeneous_4 p (arithAllDegreesForm_10 p δ ε) (δ + ε)
      (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogeneousEqPow p δ ε 0 n
    have h1 := isWeightedHomogeneousEqPow p δ ε 1 n
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1
variable {p} {σ k : Type} [CommRing k]
end Weights
end Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc
end
end

/- P.M20280 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 改写后证明PolyMvP7。 -/
theorem cardinalMkLeTrdegMvPoly : PolyMvP7 := by
  intro L σ _ _ v hvAux
  have h := hvAux.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp Submodule Module
noncomputable section
namespace Arithmetic.WittVan
section ContainsSpecialLinearTopCond
variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]
end ContainsSpecialLinearTopCond
section MvPolyAlgebraicIndependent
variable {σ L A : Type*} [Field L] [CommRing A] [Algebra L A]
end MvPolyAlgebraicIndependent
section Step
variable {K L A Y : Type} [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
  [Algebra L A] [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y]
end Step
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
section Graded
variable (K : Type) {O : Type} [Field K] [CommRing O] [Algebra K O]
/-- 由Polynomial.monomial构造polynomialAux_65。 -/
private def polynomialAux_65 (k : ℕ) : O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K
/-- 由定义得polynomialAux_65恒等式。 -/
private lemma polynomialEq_57 (k : ℕ) (u : O) :
    polynomialAux_65 K k u = Polynomial.monomial k u := rfl
variable {K}
/-- 化简后证明乘积恒等式。 -/
private lemma polynomialEq_97 (a b : ℕ) (x y : O) :
    polynomialAux_65 K (a + b) (x * y) = polynomialAux_65 K a x * polynomialAux_65 K b y := by
  simp [polynomialEq_57, Polynomial.monomial_mul_monomial]
/-- 改写后证明乘积恒等式。 -/
private lemma polynomialEq_77 (a b : ℕ) (P Q : Submodule K O) :
    (P * Q).map (polynomialAux_65 K (a + b)) = P.map (polynomialAux_65 K a) * Q.map (polynomialAux_65 K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, polynomialEq_97]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← polynomialEq_97]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)
/-- 用归纳法证明幂恒等式。 -/
private lemma polynomialEq_88 (U : Submodule K O) (k : ℕ) :
    U.map (polynomialAux_65 K 1) ^ k = (U ^ k).map (polynomialAux_65 K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [polynomialEq_57]
  | succ k ih => rw [pow_succ, pow_succ, ih, polynomialEq_77]
/-- 由整数约束推出系数为零。 -/
private lemma coeffEqZero_39 (U : Submodule K O) (s : ℕ) {z : Polynomial O}
    (hz : z ∈ ⨆ j ≤ s, U.map (polynomialAux_65 K 1) ^ j) : z.coeff (s + 1) = 0 := by
  have hle : (⨆ j ≤ s, U.map (polynomialAux_65 K 1) ^ j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s + 1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [polynomialEq_88, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, polynomialEq_57, Polynomial.coeff_monomial]
    simp [show j ≠ s + 1 by omega]
  simpa using hle hz
end Graded
/-- 用归纳法证明DepLiouville。 -/
theorem varArithHouse : DepLiouville := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let U : Submodule K (MvPolynomial σ K) := Submodule.span K (S : Set (MvPolynomial σ K))
  let V : Submodule K (Polynomial (MvPolynomial σ K)) := U.map (polynomialAux_65 K 1)
  have hSubmPolyEqSubm : V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, hVBound, hHnormPoly, -, hpowA⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ + 1) V 0 (hP K σ) hSubmPolyEqSubm
        (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at hpowA
  have hinj : Function.Injective (polynomialAux_65 K 1 : MvPolynomial σ K →
      Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (polynomialAux_65 K 1)
  have hPolyEq_31 : U'.map (polynomialAux_65 K 1) = V' :=
    Submodule.map_comap_eq_of_le (hVBound.trans (LinearMap.map_le_range (f := polynomialAux_65 K 1)))
  have hMatrixEq_26 : U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hVBound (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank : Module.finrank K U' ≤ Fintype.card σ + 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), hPolyEq_31]
    exact hHnormPoly
  have key : U ^ (s + 1) ≤ U' * U ^ s := by
    intro u hu
    have h1 : polynomialAux_65 K (s + 1) u ∈ V ^ (s + 1) := by
      rw [polynomialEq_88]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hpowA h1)
    rw [← hPolyEq_31, polynomialEq_88, ← polynomialEq_77] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hz0Aux := coeffEqZero_39 U s hz
    have hc : w = u := by
      have := congrArg (fun q : Polynomial (MvPolynomial σ K) => q.coeff (s + 1)) hyz
      simpa [polynomialEq_57, Polynomial.coeff_monomial, hz0Aux, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have hiterCore : ∀ j, U ^ (s + j) ≤ U' ^ j * U ^ s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U ^ (s + (j + 1)) = U ^ (s + j) * U := by rw [← add_assoc, pow_succ]
        _ ≤ U' ^ j * U ^ s * U := mul_le_mul' ih le_rfl
        _ = U' ^ j * U ^ (s + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ U' ^ j * (U' * U ^ s) := mul_le_mul' le_rfl key
        _ = U' ^ (j + 1) * U ^ s := by rw [pow_succ, mul_assoc]
  have : FiniteDimensional K U := FiniteDimensional.span_finset K S
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hMatrixEq_26
  let b := Module.finBasis K U'
  let g : Fin (Fintype.card σ + 1) → MvPolynomial σ K := fun i =>
    if h : (i : ℕ) < Module.finrank K U' then (b ⟨i, h⟩ : MvPolynomial σ K) else 0
  have hg : ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have hRestrictScalarsEqBy_2 : U' ≤ I.restrictScalars K := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have hpowI : ∀ j, U' ^ j ≤ (I ^ j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (hRestrictScalarsEqBy_2 hy)
  have hLe_75 : U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have hJU : J ≤ Ideal.span (↑U : Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span : (S : Set (MvPolynomial σ K)) ⊆ U)
  have hJpow : ∀ n, J ^ n ≤ Ideal.span (↑(U ^ n) : Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hJU).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => hLe_75 (hMatrixEq_26 (hg i)), fun j => (hJpow (s + j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin : U' ^ j * U ^ s ≤ (I ^ j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (hpowI j hy)
  exact hfin (hiterCore j hx)
end Arithmetic.WittVan
end
end
end

/- P.M31342 -/
/- 多项式除法的加权支集界沿用已导入的 Arithmetic.WittVan.asSumMem。 -/
/- P.M90617 -/
/- 消元所需的支集与理想引理已由同一命名空间的 leftNeZeroRightNeZeroMul2 和 idealSubsetSpan 给出。 -/

/- P.M74104 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open MeasureTheory
open scoped Pointwise
namespace Arithmetic.AllDegreesForm
section vAddInvariantMeasure
variable {E : Type*} [NormedAddCommGroup E] {L L' : Submodule ℤ E}
/-- 由AddSubgroup.comap构造addSubgroupAux_45。 -/
private abbrev addSubgroupAux_45 (L L' : Submodule ℤ E) : AddSubgroup L :=
  AddSubgroup.comap L.subtype.toAddMonoidHom L'.toAddSubgroup
/-- 逐点定义addSubgroupOfAux。 -/
private noncomputable def addSubgroupOfAux (h : L' ≤ L) : (L ⧸ addSubgroupAux_45 L L') × L' ≃ L :=
  Equiv.ofBijective (fun p => p.1.out + ⟨p.2, h p.2.2⟩) (by
    constructor
    · rintro ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ heq
      have hq : q₁ = q₂ := by
        have key : ∀ (q : L ⧸ addSubgroupAux_45 L L') (m : L'),
            (QuotientAddGroup.mk (q.out + ⟨m, h m.2⟩) : L ⧸ addSubgroupAux_45 L L') = q := by
          intro q m
          rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq]
          simp
        rw [← key q₁ m₁, ← key q₂ m₂]
        exact congrArg _ heq
      subst hq
      have := add_left_cancel heq
      have hm : (m₁ : E) = m₂ := congrArg (fun x : L => (x : E)) this
      exact Prod.ext rfl (Subtype.ext hm)
    · intro l
      refine ⟨(QuotientAddGroup.mk l, ⟨((-(QuotientAddGroup.mk l : L ⧸ addSubgroupAux_45 L L').out + l : L) :
          E), ?_⟩), ?_⟩
      · have := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq'
            (QuotientAddGroup.mk l : L ⧸ addSubgroupAux_45 L L'))
        simpa using this
      · apply Subtype.ext
        simp)
/-- 由定义得addSubgroupOfAux恒等式。 -/
private theorem outEq_2 (h : L' ≤ L) (p : (L ⧸ addSubgroupAux_45 L L') × L') :
    ((addSubgroupOfAux h p : L) : E) = ((p.1.out : L) : E) + p.2 := rfl
/-- 逐点验证和式恒等式。 -/
private theorem interEqAddSubgroup [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] (h : L' ≤ L) {F G : Set E}
        (hF : IsAddFundamentalDomain L F μ)
    (hG : IsAddFundamentalDomain L' G μ) {A : Set E} (hA : ∀ l : L, l +ᵥ A = A) :
    μ (A ∩ G) = ∑' _q : L ⧸ addSubgroupAux_45 L L', μ (A ∩ F) := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  have : VAddInvariantMeasure L' E μ := (inferInstance : VAddInvariantMeasure L'.toAddSubgroup E μ)
  rw [hF.measure_eq_tsum]
  have h1 : ∀ l : L, (l +ᵥ (A ∩ G)) ∩ F = (A ∩ F) ∩ (l +ᵥ G) := by
    intro l
    rw [Set.vadd_set_inter, hA l]
    ext x; simp only [Set.mem_inter_iff]; tauto
  simp_rw [h1]
  rw [← (addSubgroupOfAux h).tsum_eq, tsum_prod']
  congr 1
  funext q
  rw [(hG.vadd_of_comm ((q.out : L) : E)).measure_eq_tsum' (A ∩ F)]
  congr 1
  funext m
  congr 2
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, vadd_eq_add, outEq_2]
  rw [show -(((q.out : L) : E) + m) + x = -((q.out : L) : E) + (-(m : E) + x) by abel]
end vAddInvariantMeasure
/-- 用外延性验证乘积的上界。 -/
theorem addLeMul_11 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {L L' : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L']
        [IsZLattice ℝ L']
    (h : L' ≤ L) {F G : Set E} (hF : IsAddFundamentalDomain L F μ)
    (hG : IsAddFundamentalDomain L' G μ)
    (T : Set E) :
    μ ({y | ∃ l ∈ L, y + l ∈ T} ∩ G) * μ F ≤ μ T * μ G := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  set P : Set E := {y | ∃ l ∈ L, y + l ∈ T} with hPdef
  have hP : ∀ l : L, l +ᵥ P = P := by
    intro l
    ext y
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, hPdef, Set.mem_ofPred_eq, Submodule.vadd_def,
        vadd_eq_add]
    constructor
    · rintro ⟨m, hm, hMulLeT⟩
      exact ⟨-(l : E) + m, L.add_mem (L.neg_mem l.2) hm, by convert hMulLeT using 1; abel⟩
    · rintro ⟨m, hm, hMulLeT⟩
      exact ⟨(l : E) + m, L.add_mem l.2 hm, by convert hMulLeT using 1; abel⟩
  have hU : ∀ l : L, l +ᵥ (Set.univ : Set E) = Set.univ := fun l => Set.vadd_set_univ
  have overAux_24 : μ (P ∩ F) ≤ μ T := by
    rw [hF.measure_eq_tsum T]
    calc μ (P ∩ F) ≤ μ (⋃ l : L, (l +ᵥ T) ∩ F) := by
          apply measure_mono
          rintro y ⟨⟨m, hm, hMulLeT⟩, nonnegativeGt⟩
          refine Set.mem_iUnion.mpr ⟨-⟨m, hm⟩, ?_, nonnegativeGt⟩
          rw [Set.mem_vadd_set_iff_neg_vadd_mem]
          simpa [Submodule.vadd_def, add_comm] using hMulLeT
      _ ≤ ∑' l : L, μ ((l +ᵥ T) ∩ F) := measure_iUnion_le _
  calc μ (P ∩ G) * μ F = ∑' _q : L ⧸ addSubgroupAux_45 L L', μ (P ∩ F) * μ F := by
        rw [interEqAddSubgroup h hF hG hP, ENNReal.tsum_mul_right]
    _ ≤ ∑' _q : L ⧸ addSubgroupAux_45 L L', μ T * μ F := by gcongr
    _ = μ T * μ G := by
        rw [← Set.univ_inter G, interEqAddSubgroup h hF hG hU, ENNReal.tsum_mul_left]
        simp
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 用外延性验证LinearMap.det恒等式。 -/
private theorem linearMapEqNorm (c : ℂ) :
    LinearMap.det (LinearMap.mulRight ℝ c) = ‖c‖ ^ 2 := by
  have h : LinearMap.mulRight ℝ c = Algebra.lmul ℝ ℂ c := by
    ext x
    simp [mul_comm]
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
/-- 用外延性验证LinearMap.mulRight恒等式。 -/
private theorem linearMapEq_25 {F : Type*} [Field F] (y : mixedSpace F) :
    LinearMap.mulRight ℝ y =
      LinearMap.prodMap
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.1 w)).comp (LinearMap.proj w))
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.2 w)).comp (LinearMap.proj w)) :=
  LinearMap.ext fun _ => rfl
/-- 改写后证明LinearMap.det恒等式。 -/
private theorem linearMapDet {F : Type*} [Field F] [NumberField F] (y : mixedSpace F) :
    |LinearMap.det (LinearMap.mulRight ℝ y)| = mixedEmbedding.norm y := by
  rw [linearMapEq_25, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi,
    mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  simp only [LinearMap.det_mulRight, linearMapEqNorm, abs_mul, Finset.abs_prod, abs_pow,
    abs_norm, mult_isReal, mult_isComplex, pow_one]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isComplex w.2]
/-- 改写后证明乘积恒等式。 -/
theorem volumeEq_3 {F : Type*} [Field F] [NumberField F] {y : mixedSpace F}
    (hy : mixedEmbedding.norm y ≠ 0) (s : Set (mixedSpace F)) :
    volume ((· * y) ⁻¹' s) * ENNReal.ofReal (mixedEmbedding.norm y) = volume s := by
  have hdetAux : LinearMap.det (LinearMap.mulRight ℝ y) ≠ 0 := by
    rw [← abs_ne_zero, linearMapDet]
    exact hy
  have hpos : 0 < mixedEmbedding.norm y := lt_of_le_of_ne (mixedEmbedding.norm_nonneg y) hy.symm
  have h := MeasureTheory.Measure.addHaar_preimage_linearMap volume hdetAux s
  rw [abs_inv, linearMapDet] at h
  change volume ((LinearMap.mulRight ℝ y) ⁻¹' s) * _ = _
  rw [h, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hy,
    ENNReal.ofReal_one, one_mul]
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 清分母后证明绝对范数的上界。 -/
theorem volumeBound_4 {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {a : F} (haI : a ∈ I) (ha : a ≠ 0)
    {s : Set (mixedSpace F)} :
    volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩ fundamentalDomain
        (latticeBasis F)) *
      ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) ≤ volume s := by
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ a⁻¹ * I with hJdef
  have hJA : J ≠ 0 := mul_ne_zero (by simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha) hI
  set U : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 J hJA with hUdef
  set L := mixedEmbedding.idealLattice F U
  set L' : Submodule ℤ (mixedSpace F) := Submodule.span ℤ (Set.range (latticeBasis F))
  set T : Set (mixedSpace F) := (· * mixedEmbedding F a) ⁻¹' s with hTdef
  have hlength : L' ≤ L := by
    intro x hx
    rw [mem_span_latticeBasis] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [mem_idealLattice]
    refine ⟨(r : F), ?_, rfl⟩
    have hra : (r : F) * a ∈ I := by
      have := Submodule.smul_mem (I : Submodule (𝓞 F) F) r haI
      rwa [Algebra.smul_def] at this
    have := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hra
    rwa [show a⁻¹ * ((r : F) * a) = r by field_simp] at this
  have hsub : {x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ⊆
      {y | ∃ l ∈ L, y + l ∈ T} := by
    rintro x ⟨b, hb, hbs⟩
    refine ⟨mixedEmbedding F (a⁻¹ * b), ?_, ?_⟩
    · rw [mem_idealLattice]
      exact ⟨a⁻¹ * b, FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hb, rfl⟩
    · simp only [hTdef, Set.mem_preimage, add_mul, ← map_mul]
      rwa [show a⁻¹ * b * a = b by field_simp, add_comm]
  have hG := ZSpan.isAddFundamentalDomain (latticeBasis F) volume
  have finiteDimensionalAux_43 := fundamentalDomain_idealLattice F U
  have key := addLeMul_11 volume hlength finiteDimensionalAux_43 hG T
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis] at key
  have hvol := volumeEq_3 (y := mixedEmbedding F a) (by simpa using ha) s
  have hJn : (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * mixedEmbedding.norm
      (mixedEmbedding F a) =
      (FractionalIdeal.absNorm I : ℚ) := by
    rw [norm_eq_norm, hUdef, Units.val_mk0, hJdef, map_mul, FractionalIdeal.absNorm_span_singleton]
    have h1 : |Algebra.norm ℚ a⁻¹| * |Algebra.norm ℚ a| = 1 := by
      rw [← abs_mul, ← map_mul, inv_mul_cancel₀ ha, map_one, abs_one]
    have h1Core : |(Algebra.norm ℚ a⁻¹ : ℝ)| * |(Algebra.norm ℚ a : ℝ)| = 1 := by exact_mod_cast h1
    push_cast
    linear_combination ((FractionalIdeal.absNorm I : ℚ) : ℝ) * h1Core
  have hg0 : volume (fundamentalDomain (latticeBasis F)) ≠ 0 := by
    rw [volume_fundamentalDomain_latticeBasis]; simp [discr_ne_zero]
  have hgt : volume (fundamentalDomain (latticeBasis F)) ≠ ⊤ := by
    rw [volume_fundamentalDomain_latticeBasis]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.coe_ne_top
  have hnn : 0 ≤ (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) :=
    Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
  set g := volume (fundamentalDomain (latticeBasis F))
  suffices H : volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩
      fundamentalDomain (latticeBasis F)) * ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * g ≤
          volume s * g by
    calc _ = _ * g * g⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
      _ ≤ volume s * g * g⁻¹ := by gcongr
      _ = volume s := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
  calc _ = volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩
          fundamentalDomain (latticeBasis F)) *
          (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) *
          ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        rw [← hJn, ENNReal.ofReal_mul hnn]; ring
    _ ≤ volume ({y | ∃ l ∈ L, y + l ∈ T} ∩ fundamentalDomain (latticeBasis F)) *
          (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) *
          ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ ≤ volume T * g * ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ = volume s * g := by
        rw [← hvol]; ring
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
open Filter Topology Pointwise
/-- 改写后证明convexBodyLT恒等式。 -/
theorem convexBodyLTEqMetric {F : Type*} [Field F] [NumberField F] {r : ℝ≥0} (hr : 0 < r) :
    convexBodyLT F (fun _ => r) = Metric.ball 0 (r : ℝ) := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same, ball_pi _ (by exact_mod_cast hr),
    ball_pi _ (by exact_mod_cast hr)]
  rfl
/-- 清分母后证明所需的R₀存在。 -/
theorem infinitePlaceGe {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) : ∃ R₀ : ℝ, ∀ R ≥ R₀,
    {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.Finite ∧
    ({a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.ncard : ℝ≥0∞) *
      (ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * volume
          (fundamentalDomain (latticeBasis F))) ≤
      2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
  set J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 I hI
  set b := fractionalIdealLatticeBasis F J
  set D := fundamentalDomain b
  have hvol : volume D = ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) *
      volume (fundamentalDomain (latticeBasis F)) := by
    have := volume_fundamentalDomain_fractionalIdealLatticeBasis F J
    simp only [J, Units.val_mk0] at this
    exact this
  obtain ⟨c, hc0, hComputableGt⟩ := (fundamentalDomain_isBounded b).subset_ball_lt 0 0
  have hlim : Tendsto (fun R : ℝ => (1 + c / R) ^ finrank ℚ F) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add this).pow (finrank ℚ F)
  have htRank : ∀ᶠ R in atTop, (1 + c / R) ^ finrank ℚ F ≤ 2 ∧ 1 ≤ R :=
    (hlim.eventually (ge_mem_nhds one_lt_two)).and (eventually_ge_atTop 1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp htRank
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨h2, hR1⟩ := hR₀ R hR
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  set S := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}
  have hmem : ∀ a ∈ S, mixedEmbedding F a ∈
      Metric.ball 0 R ∩ (Submodule.span ℤ (Set.range b) : Set (mixedSpace F)) := by
    rintro a ⟨haI, haw⟩
    refine ⟨?_, ?_⟩
    · have := (convexBodyLT_mem F (fun _ => R.toNNReal)).mpr
        (by simpa [Real.coe_toNNReal _ hIdealEqPosOfNeZero.le] using haw)
      rwa [convexBodyLTEqMetric (by simpa using hIdealEqPosOfNeZero), Real.coe_toNNReal _ hIdealEqPosOfNeZero.le] at this
    · exact (mem_span_fractionalIdealLatticeBasis F J).mpr ⟨a, by simpa [J] using haI, rfl⟩
  have hMetricBall_2 : (Metric.ball (0 : mixedSpace F) R ∩
      (Submodule.span ℤ (Set.range b) : Set (mixedSpace F))).Finite :=
    setFinite_inter b Metric.isBounded_ball
  have hS : S.Finite := (hMetricBall_2.preimage (mixedEmbedding_injective F).injOn).subset hmem
  refine ⟨hS, ?_⟩
  set P := hS.toFinset.image (mixedEmbedding F)
  have hcard : (S.ncard : ℝ≥0∞) = P.card := by
    rw [Finset.card_image_of_injective _ (mixedEmbedding_injective F),
      Set.ncard_eq_toFinset_card _ hS]
  have hP : ∀ p ∈ P, p ∈ Metric.ball (0 : mixedSpace F) R ∧
      p ∈ Submodule.span ℤ (Set.range b) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hmem a (hS.mem_toFinset.mp ha)
  have hdisj : (P : Set (mixedSpace F)).PairwiseDisjoint (fun p => p +ᵥ D) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    apply hpq
    have hfx : fract b (p + x) = x := by
      rw [fract_zSpan_add b x (hP p hp).2, (fract_eq_self (b := b)).mpr hx]
    have hfy : fract b (q + y) = y := by
      rw [fract_zSpan_add b y (hP q hq).2, (fract_eq_self (b := b)).mpr hy]
    simp only [vadd_eq_add] at hxy
    have hxy' : x = y := by rw [← hfx, ← hfy, hxy]
    subst hxy'
    exact (add_right_cancel hxy).symm
  have hsub : (⋃ p ∈ P, p +ᵥ D) ⊆ Metric.ball (0 : mixedSpace F) (R + c) := by
    simp only [Set.iUnion_subset_iff]
    rintro p hp _ ⟨x, hx, rfl⟩
    have h1 := (hP p hp).1
    have h3 := hComputableGt hx
    rw [Metric.mem_ball, dist_zero_right] at h1 h3 ⊢
    simp only [vadd_eq_add]
    exact (norm_add_le p x).trans_lt (add_lt_add h1 h3)
  have hD : MeasurableSet D := fundamentalDomain_measurableSet b
  have hsum : volume (⋃ p ∈ P, p +ᵥ D) = P.card * volume D := by
    rw [measure_biUnion_finset hdisj (fun p _ => hD.const_vadd p)]
    simp [measure_vadd]
  have houseCoeff : 0 < R + c := by linarith
  have hball : volume (Metric.ball (0 : mixedSpace F) (R + c)) =
      convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := by
    rw [← Real.coe_toNNReal _ houseCoeff.le, ← convexBodyLTEqMetric (by simpa using houseCoeff),
      convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal]
  have hRealEqTrue : (R + c) ^ finrank ℚ F ≤ 2 * R ^ finrank ℚ F := by
    have : R + c = R * (1 + c / R) := by field_simp
    rw [this, mul_pow, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [← hvol, hcard, ← hsum]
  calc volume (⋃ p ∈ P, p +ᵥ D) ≤ volume (Metric.ball (0 : mixedSpace F) (R + c)) :=
        measure_mono hsub
    _ = convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := hball
    _ ≤ 2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
      rw [← ENNReal.ofReal_pow houseCoeff.le, ← ENNReal.ofReal_pow hIdealEqPosOfNeZero.le, mul_comm (2 : ℝ≥0∞),
        mul_assoc]
      gcongr
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hRealEqTrue
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 由多项式不等式推出幂的上界。 -/
theorem convexBodyLTFactorLtFinrank (F : Type*) [Field F] [NumberField F] :
    4 * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ nrComplexPlaces F < 36 ^ finrank ℚ F := by
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← card_add_two_mul_card_eq_rank] at hd ⊢
  set r₁ := nrRealPlaces F
  set r₂ := nrComplexPlaces F
  have hr : 1 ≤ r₁ + r₂ := by omega
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h1 : (4 : ℝ) * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ r₂ ≤ 4 * (4 ^ r₁ * 40 ^ r₂) := by
    have : (convexBodyLTFactor F : ℝ) = 2 ^ r₁ * Real.pi ^ r₂ := by
      simp [convexBodyLTFactor, r₁, r₂]
    rw [this, mul_pow, ← pow_mul, ← pow_mul, mul_comm r₁ 2, mul_comm r₂ 2, pow_mul, pow_mul,
        mul_assoc,
      mul_assoc]
    gcongr
    · norm_num
    · rw [← mul_pow]
      gcongr
      nlinarith
  have h2 : (9 : ℝ) ≤ 9 ^ r₁ * 32 ^ r₂ := by
    calc (9 : ℝ) ≤ 9 ^ (r₁ + r₂) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hr
      _ = 9 ^ r₁ * 9 ^ r₂ := pow_add _ _ _
      _ ≤ 9 ^ r₁ * 32 ^ r₂ := by gcongr; norm_num
  have h3 : (36 : ℝ) ^ (r₁ + 2 * r₂) ≥ (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
    rw [pow_add, pow_mul]
    calc (36 : ℝ) ^ r₁ * (36 ^ 2) ^ r₂ ≥ 36 ^ r₁ * 1280 ^ r₂ := by gcongr; norm_num
      _ = (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
        rw [show (36 : ℝ) = 4 * 9 by norm_num, show (1280 : ℝ) = 40 * 32 by norm_num, mul_pow,
                                                                              mul_pow]; ring
  have h4 : (0 : ℝ) < 4 ^ r₁ * 40 ^ r₂ := by positivity
  nlinarith
end Arithmetic.AllDegreesForm
end
end

/- P.M56225 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
variable {F : Type*} [Field F] [NumberField F]
/-- 用幂运算定义mixedSpaceAux。 -/
def mixedSpaceAux (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F <
      √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}
/-- 改写后证明属于Metric.ball。 -/
private theorem metricIffInfinitePlace {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp
/-- 改写后证明volume恒等式。 -/
private theorem volumeEqConvexBodyLTFactor {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) =
      convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convexBodyLTEqMetric (by simpa using hr),
    convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]
set_option maxHeartbeats 1200000 in
/-- 以混合嵌入的球体积估计格点邻域，选取一致有效的小半径。 -/
theorem volumeBound_3 {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 * volume (mixedSpaceAux I ε ∩ fundamentalDomain (latticeBasis F)) <
        volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with denAux_14
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 :=
        fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with derivAux_4
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with faAux_2
  have hρ : 0 < ρ := by positivity
  have hasCompactSupportAux_7 : (6 * ρ) ^ d = K := by
    rw [faAux_2, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := infinitePlaceGe hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε hMulLeOfLeOneLeftEq => ?_⟩
  set R : ℝ := ρ / ε with maxAux_118
  have hIdealEqPosOfNeZero : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp hMulLeOfLeOneLeftEq
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, hcountA⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with toFinsetAux_2
  have hInvAntiEq_2 : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with maxAux_117
  set hAddEq_13 := fundamentalDomain (latticeBasis F) with fundamentalDomainLatticeBasis
  set T := hfin.toFinset.erase 0 with hSubmatrixSucc
  have hsub : mixedSpaceAux I ε ∩ hAddEq_13 ⊆
      ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13) := by
    rintro x ⟨⟨a, haI, ha0, b, hbICore, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧
        normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← derivAux_4, ← hasCompactSupportAux_7] at h
      have h6Aux := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩,
      ⟨b, hbICore, ?_⟩, hxF⟩
    · rw [maxAux_118, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [metricIffInfinitePlace]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (mixedSpaceAux I ε ∩ hAddEq_13) with hMulEqUnits
  have hstepA : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13)) *
            ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13) *
            ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, haAAux⟩ := Finset.mem_erase.mp ha
          exact volumeBound_4 hI (hfin.mem_toFinset.mp haAAux).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with submAux_696
  have hmainA : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddEq_13) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddEq_13)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume hAddEq_13) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume hAddEq_13)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [maxAux_117, volumeEqConvexBodyLTFactor hInvAntiEq_2]
  have hVolumeFundamentalDomainLattice := volume_fundamentalDomain_latticeBasis F
  have hVolumeNeFiniteness : volume hAddEq_13 ≠ ⊤ := by rw [fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]; finiteness
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top hVolumeNeFiniteness (measure_mono Set.inter_subset_right)
  set volumeToReal_4 := (volume hAddEq_13).toReal with volumeToReal_5
  have hDetEq : volumeToReal_4 = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [volumeToReal_5, fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  have hMulPosEq_8 : 0 < volumeToReal_4 := by rw [hDetEq]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have hNrComplexPlacesEqDiscr : volumeToReal_4 ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [hDetEq, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have hRealEqTrue := ENNReal.toReal_mono (by finiteness) hmainA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal hInvAntiEq_2.le, ENNReal.toReal_ofReal hIdealEqPosOfNeZero.le, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hRealEqTrue
  rw [← volumeToReal_5] at hRealEqTrue
  set matrixAux_60 := m.toReal with matrixToReal
  have hMultiplicityEqBy : 0 ≤ matrixAux_60 := ENNReal.toReal_nonneg
  have hNNRealEq_7 : ε * ρ * R = ρ ^ 2 := by rw [maxAux_118]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := hasCompactSupportAux_7
    rw [derivAux_4, mul_pow] at this
    have pointsAux_13 : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pointsAux_13, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, hNNRealEq_7, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at hRealEqTrue
  have hnum := convexBodyLTFactorLtFinrank F
  rw [← submAux_696, ← hSubEqD] at hnum
  have hkeyAux : matrixAux_60 * volumeToReal_4 * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have hPowEq_346 : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hRealEqTrue hPowEq_346.le]
  have hCoeffEqLeOfMulLeMulRight : matrixAux_60 * volumeToReal_4 * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| :=
    le_of_mul_le_mul_right hkeyAux (by positivity)
  have hfinalCore : 2 * matrixAux_60 < volumeToReal_4 := by
    have hPowEq_346 : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * matrixAux_60 * volumeToReal_4 * 36 ^ d < volumeToReal_4 * volumeToReal_4 * 36 ^ d := by
      rw [← hNrComplexPlacesEqDiscr] at hCoeffEqLeOfMulLeMulRight
      have hV2 : 0 < volumeToReal_4 ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * matrixAux_60) * (volumeToReal_4 * 36 ^ d) < volumeToReal_4 * (volumeToReal_4 * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have hMulLtN : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) hmtop
  rw [← ENNReal.toReal_lt_toReal hMulLtN hVolumeNeFiniteness, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact hfinalCore
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 借助单调性证明所需的w存在。 -/
theorem fractionalIdealLeFinrank {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (hb0Aux : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
        w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact hb0Aux ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb0Aux
  set J := I⁻¹ * S with hJA
  have hIJ : I * J = S := by rw [hJA, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have hAddEqCastNonneg : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀,
      FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hAddEqCastNonneg (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, hvAux⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact hvAux w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
end Arithmetic.AllDegreesForm
end
end
