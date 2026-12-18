import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M19547 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport zilberHeights trEqMul mvPolySupport_2)
namespace SlowSmall
section integersAux
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_485 {x : 𝓞 F} (hx : house (x : F) ≤ 1) : localHeight x = 0 := by
  simp [localHeight, max_eq_left hx]
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_458 {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : localHeight x = 0 := by
  apply valueEqZero_485
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]
/-- 由Real.log_nonneg推出localHeight非负。 -/
theorem valueNonneg_84 (x : 𝓞 F) : 0 ≤ localHeight x := Real.log_nonneg (le_max_left _ _)
end integersAux
section Weights
variable {ι : Type}
/-- 由多项式不等式推出zilberHeights的上界。 -/
theorem powLeRightLeTransLe (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : zilberHeights n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold zilberHeights mvPolySupport
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith
/-- 改写后证明Finsupp.weight的上界。 -/
theorem finsuppLeSum_3 (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)
end Weights
section MvPolyAlgebraicIndependent
variable {ι : Type} {s : ℕ}
/-- 由Finsupp.mapDomain构造finsuppMapDomain。 -/
def finsuppMapDomain (a : ι →₀ ℕ) (e : ℕ) : ArithCarrier ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι Unit s) e
/-- 化简后证明finsuppMapDomain恒等式。 -/
theorem inlEq_30 (a : ι →₀ ℕ) (e : ℕ) (l : ι) : finsuppMapDomain (s := s) a e (Sum.inl l) = a l := by
  simp [finsuppMapDomain, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, evalIff5]
/-- 改写后证明finsuppMapDomain恒等式。 -/
theorem sumUnfold (a : ι →₀ ℕ) (e : ℕ) :
    ((finsuppMapDomain (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold finsuppMapDomain
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
/-- 用外延性验证两项恒等式。 -/
theorem injectiveAux_50 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = finsuppMapDomain (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← inlEq_30 (s := s) a (E - Finsupp.weight w a) l, h, inlEq_30]
/-- 分情形证明系数恒等式。 -/
theorem mvPolyAux_472 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : ArithCarrier ι Unit s →₀ ℕ) :
    (mvPolyAux_76 (s := s) w E U).coeff b = 0 ∨ ∃ a, (mvPolyAux_76 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (mvPolyAux_76 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold mvPolyAux_76
    rw [coeff_sum]
    simp only [coeff_monomial, finsuppMapDomain]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ hNeA => by
      rw [ite_eq_right_iff]
      intro h'
      exact (hNeA (injectiveAux_50 w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim
/-- 改写后证明mvPolyAux_76的上界。 -/
theorem mvPolyAux_497 {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (mvPolyAux_76 (s := s) w E U).totalDegree ≤ D + E := by
  unfold mvPolyAux_76
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((finsuppMapDomain (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [sumUnfold]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)
end MvPolyAlgebraicIndependent
section Small
variable {σ R : Type} [CommRing R]
/-- 化简后证明MvPolynomial至多为一。 -/
theorem mvPolyLeOne_2 (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]
/-- 由totalDegree_mul推出乘积的上界。 -/
theorem mvPolyBound_6 (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (mvPolyLeOne_2 a) (mvPolyLeOne_2 b))
/-- 改写后证明乘积恒等式。 -/
theorem mvPolyEqMonomial_9 (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]
/-- 改写后证明系数恒等式。 -/
theorem mvPolyEq_315 (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have hNeA : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [mvPolyEqMonomial_9, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hNeA
  · simp
  · simp
  · simp
/-- 改写后证明系数恒等式。 -/
theorem mvPolyEq_231 (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [mvPolyEqMonomial_9, mvPolyEqMonomial_9, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 e3A e3A e2 e3A e3A
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e3A.symm) h1
  · simp
  · exact absurd (e2.trans e3A.symm) h2
  · simp
  · simp
  · simp
end Small
section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}
/-- 改写后证明TotalDegreeCoeffCond。 -/
theorem mulZeroAux (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (hJA : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        TotalDegreeCoeffCond K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [valueEqZero_458 (hc m), mul_zero]
  exact hJA
end Slow
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_170 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ trEqMul k := by
  unfold trEqMul
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega
end SlowSmall
open SlowSmall in
/-- 由整数约束推出该结论。 -/
theorem leTransUnfold : NumberFieldMvPolyCond_73 := by
  intro F _ _ ι κ n s k hn hnk AevalEqSubmSystem Q' J ρ u τ hJA hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have hscAux : (1 : ℝ) ≤ (mvPolySupport_2 k : ℝ) := by
    unfold mvPolySupport_2
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (mvPolySupport_2 k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hJA.le
  have hK : 2 ≤ trEqMul k := by
    unfold trEqMul
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (mvPolyAux_76 (s := s) (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i))
    have hE : supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold supportSup_2
      refine Finset.sup_le fun b hb => ?_
      exact (finsuppLeSum_3 _ _ (powLeRightLeTransLe n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(mvPolyAux_497 _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (powBoundAux_170 n k hk hnk)
    · rcases mvPolyAux_472 (s := s) (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, valueEqZero_458 (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have hQc : (Q' : ℝ) ≤ AevalEqSubmSystem := by exact_mod_cast (by omega : Q' ≤ AevalEqSubmSystem)
        calc (Q' : ℝ) * localHeight ((ρ i).coeff c) ≤ AevalEqSubmSystem * localHeight ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right hQc (valueNonneg_84 _)
          _ ≤ J := (hρ i).2 c
          _ ≤ mvPolySupport_2 k * J := le_mul_of_one_le_left hJA.le hscAux
  · fin_cases a
    · show TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (X (Sum.inl (u j)) - X (inrAux j f 0) * X (inrAux j f 1))
      refine mulZeroAux _ _ _ _ hK hJ' ?_
          (mvPolyEq_315 _ _ _ (by simp [inrAux]) (by simp [inrAux]))
      exact (totalDegree_sub _ _).trans (max_le ((mvPolyLeOne_2 _).trans (by norm_num))
        (mvPolyBound_6 _ _))
    · show TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (X (inrAux j f 2) * X evalIff5 + X (inrAux j f 3) * X (inrAux j f 0) - 1)
      refine mulZeroAux _ _ _ _ hK hJ' ?_
        (mvPolyEq_231 _ _ _ _ (by simp [inrAux]) (by simp [inrAux]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (mvPolyBound_6 _ _) (mvPolyBound_6 _ _))) ?_)
      rw [totalDegree_one]
      norm_num
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
namespace RenameMonomialCoeAevalEqEval
section Hom
variable {ι : Type} {s : ℕ}
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_135 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring
/-- 改写后证明mvPolyAux_76恒等式。 -/
theorem mvPolyAux_478 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    mvPolyAux_76 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (evalIff5 : ArithCarrier ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold mvPolyAux_76
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
/-- 逐点验证求值恒等式。 -/
theorem aevalMvPoly_8 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : ArithCarrier ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x evalIff5 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (mvPolyAux_76 (s := s) w E U) = x evalIff5 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x evalIff5 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [mvPolyAux_478, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aevalEq_135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]
end Hom
section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}
omit [NumberField F] in
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_159 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h
/-- 逐点定义val4。 -/
def val4 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    ArithCarrier ι Unit s → F :=
  fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l
/-- 化简后证明val4恒等式。 -/
theorem valuationEq_70 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    val4 (s := s) n k q J τ z u c evalIff5 = 1 / (q : F) ^ logMvPoly n k q J := by
  simp [val4, inlInr_19, inlInr_20, evalIff5]
/-- 改写后证明val4恒等式。 -/
theorem valuationEq_96 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    val4 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * val4 (s := s) n k q J τ z u c evalIff5 ^ zilberHeights n k τ l := by
  rw [valuationEq_70, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl
/-- 改写后证明求值为零。 -/
theorem aevalValuationEq {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (val4 (s := s) n k q J τ z u c)
        (mvPolyAux_76 (s := s) (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ supportSup_2 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) ha
  rw [aevalMvPoly_8 (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (valuationEq_96 n k q J τ z u c) hE,
    aevalEq_159, hρ i]
  simp
/-- 清分母后证明求值为零。 -/
theorem aevalValuationEq_2 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (val4 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (inrAux j () 0) * X (inrAux j () 1) :
          MvPolynomial (ArithCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [val4, inlInr_19, inlInr_20, inrAux]
  field_simp
  ring
/-- 清分母后证明求值为零。 -/
theorem aevalValuationEq_3 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (val4 (s := s) n k q J τ z u c)
      (X (inrAux j () 2) * X evalIff5 + X (inrAux j () 3) * X (inrAux j () 0) - 1 :
          MvPolynomial (ArithCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, valuationEq_70]
  simp [val4, inlInr_19, inlInr_20, inrAux]
  field_simp
  ring
end Field
end RenameMonomialCoeAevalEqEval
open RenameMonomialCoeAevalEqEval in
/-- 化简后证明该结论。 -/
theorem castNeZeroNeZero_3 : NumberFieldMvPolyCond_50 := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have hq0Aux : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (val4 n k q J τ z u c) (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aevalValuationEq hρ i
    · cases f
      fin_cases a
      · exact aevalValuationEq_2 hq0Aux j
      · exact aevalValuationEq_3 hq0Aux j
  · simp only [arithAllDegreesForm_6, inrAevalIff, hj, ↓reduceDIte]
    rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.E.IsPoslyHomog (mvPolySupport zilberHeights)
namespace SupportMapSubsetCeilLe
/-- 由多项式不等式推出zilberHeights的上界。 -/
theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    zilberHeights n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberHeights mvPolySupport
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]
/-- 改写后证明Finsupp.weight的上界。 -/
theorem finsuppLeSum_2 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)
end SupportMapSubsetCeilLe
open SupportMapSubsetCeilLe in
/-- 整理多项式得该结论。 -/
theorem supportMapSubsetSupLe : NumberFieldMvPolyCond_70 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ hdegAux i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (hdegAux i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (zilberHeights n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          finsuppLeSum_2 _ _ (powLeRightLeTransLe n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (hdegAux i))
      _ = (n + 1) * k ^ 3 := by ring
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
/-- 由logNonneg_27推出CardMvPolyCond_3。 -/
theorem logNonneg_4 : CardMvPolyCond_3 := logNonneg_27 finrankFinrankPos subgroupNonnegValuePos ltOfLtOfLeOneDivPos
/-- 由leTransUnfold推出该结论。 -/
theorem arithAllDegreesForm : NumberFieldCardCond_6 := arithAllDegreesForm_28 leTransUnfold castNeZeroNeZero_3
/-- 由tagA推出该结论。 -/
theorem tagAux_3 : NumberFieldMvPolyCond_33 := supportSupFinCases tagA supportMapSubsetSupLe
end Arithmetic.AllDegreesForm.IsPoslyHomog
end

/- P.M83278 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 zilberHeights wittVector_5 inrInl_8 pNeTotalDegree wittVector_26 aevalEqInl_3 tendstoAtTop inrInl_22 inrInl_23 inrInl_25
  wittVectorTruncate_2
  aevalXIfPos aevalXIfNegEq wittVector_58)
namespace PrimeMvPolyCond_24
variable {ι : Type} {s : ℕ}
/-- 整理多项式得乘积恒等式。 -/
theorem evalEq_199 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S)
    (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : ArithCarrier ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt evalIff5 ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (mvPolyAux_76 (s := s) w E U) := by
  classical
  have h1 : pt evalIff5 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt evalIff5), hb]
  have hu : IsUnit (pt evalIff5) := ⟨⟨pt evalIff5, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [mvPolyAux_76, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt evalIff5 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt evalIff5 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt evalIff5 ^ (E - Finsupp.weight w a) * pt evalIff5 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt evalIff5 ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X,
      eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVector_68 (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _
end PrimeMvPolyCond_24
open PrimeMvPolyCond_24 in
/-- 分情形证明PrimeMvPolyCond_24。 -/
theorem wittVectorSubfield_5 : PrimeMvPolyCond_24 := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have htrAux : ∀ x y : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply htrAux
    have hfunCore : ∀ l : ι, WittVector.truncate n
        (WittVector.map (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ).toRingHom
        (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l)) =
        WittVector.truncate n (inrInl_8 (s := s) (φ := Unit) p (ResGeo.PFC p) n (Sum.inl l)) *
          WittVector.truncate n (wittVector_5 (s := s) (φ := Unit) p (ResGeo.PFC p) n (zilberHeights n k τ l)) := by
      intro l
      rw [← map_mul, inrInl_22]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [aevalId, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalEqInl_3, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map
          (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ).toRingHom
          (evalWittVector_2 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n
                (inrInl_8 (s := s) (φ := Unit) p (ResGeo.PFC p) n (Sum.inl l)) *
              WittVector.truncate n (wittVector_5 (s := s) (φ := Unit) p (ResGeo.PFC p) n (zilberHeights n k τ l)))
                  (ρ i) := by
          rw [evalWittVector_2, eval₂_comp_left, eval₂_comp_left, wittVector_68]
          simp only [Function.comp_def, hfunCore]
      _ = WittVector.truncate n (wittVector_5 (s := s) (φ := Unit) p (ResGeo.PFC p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ inrInl_8 (s := s) (φ := Unit) p (ResGeo.PFC p) n)
              (mvPolyAux_76 (s := s) (zilberHeights n k τ) (E i) (ρ i)) :=
          evalEq_199 _ (zilberHeights n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ inrInl_8 p (ResGeo.PFC p) n)
            (fun kkA => WittVector.truncate n (wittVector_5 p (ResGeo.PFC p) n kkA))
            (fun kkA => by
              simp only [Function.comp_apply, inrInl_23]
              exact wittVectorTruncate_2 p n hn kkA)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n))).coeff
        m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n))).coeff m = 0 ∨
        (wittVector_26 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (wittVector_58 p _ n)
      · exact Or.inl (h1 m h)
    have hmapAux : ∀ l : ArithCarrier ι Unit s, WittVector.map (pNeTotalDegree (ResGeo.PFC p) n hn).toRingHom
        (aevalId p (fun _ : ArithCarrier ι Unit s => n) (ResGeo.PFC p) l) = inrInl_8 p (ResGeo.PFC p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [inrInl_22]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalId, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : inrE (fun _ : ArithCarrier ι Unit s => n) => v.1.1) h
            simp [evalIff5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + wittVector_26 p (ResGeo.PFC p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd),
            AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [aevalId, wittVector_26, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact aevalXIfPos _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact aevalXIfNegEq _ n hn _ (fun h => by
              have := congrArg (fun v : inrE (fun _ : ArithCarrier ι Unit s => n) => v.1.2) h
              simp [tendstoAtTop] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [inrInl_25]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalId, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : inrE (fun _ : ArithCarrier ι Unit s => n) => v.1.1) h
            simp [evalIff5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
    have hr : evalWittVector_2 p n (relativeLogHeightCore (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (aevalId p (fun _ : ArithCarrier ι Unit s => n) (ResGeo.PFC p))
          (mvPolyAux_76 (s := s) (zilberHeights n k τ) (E i) (ρ i)) := rfl
    have hc : pNeTotalDegree (ResGeo.PFC p) n hn
        ((evalWittVector_2 p n (relativeLogHeightCore (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (pNeTotalDegree (ResGeo.PFC p) n hn).toRingHom
          (evalWittVector_2 p n (relativeLogHeightCore (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, wittVector_68]
    simp only [Function.comp_def, hmapAux]
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog.IsWeightedHomogeneousOneWeighted
namespace PrimeMvPolyCond_25
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem wittVectorArith {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (ResGeo.PFC p)) :
    WVD.AnalyticAtH (dep18 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n k τ) 0 m
      (WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p)
          (fun _ : Arithmetic.E.IsPoslyHomog.ArithCarrier ι Unit s => n)) c) := by
  have hk : ∀ x : ResGeo.PFC p, algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p)
      (fun _ : Arithmetic.E.IsPoslyHomog.ArithCarrier ι Unit s => n)) x ∈
      (dep18 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WVD.AnalyticAtH.coeffEqSupp hk c
end PrimeMvPolyCond_25
open PrimeMvPolyCond_25 in
/-- 改写后证明PrimeMvPolyCond_25。 -/
theorem keyRelativeLogHeight : PrimeMvPolyCond_25 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply fMemSubm
  have key : WVD.AnalyticAtH (dep18 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n k τ) (E i : ℤ) j
      (evalWittVector_2 p n (relativeLogHeightCore (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [evalWittVector_2, relativeLogHeightCore, mvPolyAux_76]
    rw [← coe_eval₂Hom, map_sum]
    refine WVD.AnalyticAtH.mprA fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((wittVectorArith p n k τ j _).mul (finsuppGtPow _ _ _ (fun v => (Arithmetic.E.IsPoslyHomog.inlInr_14 n k τ v : ℤ))
      fun v _ => depAevalEq p _ n k τ v j)).ofeqA ?_
    rw [zero_add, supportEqFinsupp_2, finsuppWeight_9 (φ := Unit) (s := s) n k τ _ a
        (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial ConstTuple ConstTuple.ContainsSpecialLinearNumberField Arithmetic.E.IsPoslyHomog.OneMonomialZero
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 mvPolySupport zilberHeights trEqMul inlInr_3 supportMonomial_2 aevalEqInl_3 submAux_111 submAux_141 pNeTotalDegree PrimeSubmCond PrimeRestrictSupportCond PrimeWittVectorCond_5 PrimeWittVectorCond_7 arithAux_29
  wittVector_5 inrInl_8)
/-- 由多项式不等式推出该结论。 -/
theorem powPosCastPos : ArithAllDegreesFormCond_57 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn ofNatH τ u p _ ρ E hτ hρ
  rintro _ ⟨B, hMatrixBound_2, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (ResGeo.PFC p)
  have hAddEq_83 := fun l => Arithmetic.E.IsPoslyHomog.CardMvPolyCond_3.powLeRightLeTransLe (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights (m + 1) k τ) a ≤ E i :=
      fun i => (hρ i).2.1
  obtain ⟨dA, hHasFDerivAtContinuousLinear⟩ := (hΦ ι Unit (m + 1) s k hn τ p (ResGeo.PFC p) A).2.2.1 k
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (depIffSupp.2 fun a ha => (suppLeSumLe (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hAddEq_83 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha)
            (Nat.cast_nonneg _))
        simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply,
            nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := evalEqEval (r := evalWittVector_2 p (m + 1) (relativeLogHeightCore (s := s) (m + 1) k τ E ρ u))
      (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (ResGeo.PFC p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have logBd : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      arithAux_29 (m + 1) k := by
    have rkEqSm : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := rkEqSm 4 (by norm_num)
    have h3 := rkEqSm 3 (by norm_num)
    have h4 := rkEqSm 1 (by norm_num)
    rw [arithAux_29, mvPolySupport]
    nlinarith
  have exists_ne_zero_ne_one : 2 * k ≤ trEqMul k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [trEqMul]
    omega
  generalize aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) (m + 1) k τ = Φ at dA hHasFDerivAtContinuousLinear phi ⊢
  generalize hz : (Sum.elim (fun i => wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p)
      (m + 1) (E i))
    fun i => WittVector.map (pNeTotalDegree (ResGeo.PFC p) (m + 1) m.succ_pos).toRingHom
      (evalWittVector_2 p (m + 1) (relativeLogHeightCore (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (ResGeo.PFC p) _ (evalWittVector_2 p (m + 1) ρ) B) =
      ev (ResGeo.PFC p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (ResGeo.PFC p) _ (fun i => aevalId p (fun _ : κ ⊕ κ => m + 1) (ResGeo.PFC p) (.inl i) *
        aevalId p (fun _ : κ ⊕ κ => m + 1) (ResGeo.PFC p) (.inr i)) B) := by
    rw [sfE, sfE]
    refine DFunLike.congr_fun (evalId5L fun i => ?_) B
    have t := fun y => wittVecE2 (K := ResGeo.PFC p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WVD.wittIffCoeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (inrInl_8 p (ResGeo.PFC p) (m + 1))
          (mvPolyAux_76 (s := s) (zilberHeights (m + 1) k τ) (E i) (ρ i))) :=
      WVD.wittIffCoeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [Pt.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p)
      (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ smDep p _ _ (inlInr_3 (m + 1) k τ) (arithAux_29 (m + 1) k) ∧
          supportMonomial_2 p _ (m + 1) k hn τ (arithAux_29 (m + 1) k) (X * Φ A) ∈
        sm15 p _ (m + 1) (trEqMul k) (evalWittVector_2 p (m + 1) (relativeLogHeightCore (s := s) (m + 1) k τ E ρ u)) *
          smDep p _ _ 1 (2 * (arithAux_29 (m + 1) k : ℝ)) :=
    ⟨(smDep p _ _ (inlInr_3 (m + 1) k τ) (arithAux_29 (m + 1) k) ⊓
      (sm15 p _ (m + 1) (trEqMul k) (evalWittVector_2 p (m + 1) (relativeLogHeightCore (s := s) (m + 1) k τ E ρ u)) *
        smDep p _ _ 1 (2 * (arithAux_29 (m + 1) k : ℝ))).comap ({
          toFun := supportMonomial_2 p _ (m + 1) k hn τ (arithAux_29 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResGeo.PFC p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZImpl, e]
  refine ContainsSpecialLinearNumberField.tensorProductMemAdjoin _ fun a ha => ?_
  have lo := depIffSupp3.1 (aevalEqMemMul hMatrixBound_2).1 a ha
  have hi := depIffSupp.1 (aevalEqMemMul hMatrixBound_2).2 a ha
  obtain ⟨N, β, a', e1, e2, e3A, e4, e5, e6⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 e4).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2A := mul_le_mul_of_nonneg_left hi m0
  have scAux_2 := (Nat.cast_le (α := ℝ)).2 logBd
  have q1A : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2A : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 n2A scAux_2 dA hHasFDerivAtContinuousLinear hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * arithAux_29 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ arithAux_29 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have toNNRealSubm : (N' : ℝ) / (p : ℝ) ^ m = arithAux_29 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1A := succPosMemAdd e2
  have w2A : β * Φ A ∈ smDep p _ _ (inlInr_3 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
      depBound_3 (by linarith) (mulDep e5 dA)
  rw [hZImpl, e1, mul_assoc]
  refine ⟨depBound_3 (by linarith) (mulDep (addIffInlInr.1 w1A) w2A), ?_⟩
  rw [supportMonomial_2, Nat.add_sub_cancel, hN', (law N N' _ _).1 w1A (addIffInlInr.2 w2A),
      (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1,
      ⟨depIffSupp3.2 fun x hx => ?_, depIffSupp.2 fun x hx => ?_⟩, rfl⟩
    (depBound_3 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mulDep e6 hHasFDerivAtContinuousLinear)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3A]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3A]
    refine ((suppLeSumLe (fun l => ?_) a).trans hi).trans (by exact_mod_cast exists_ne_zero_ne_one)
    unfold valLtOne2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
end

/- P.M18419 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux zilberHeights supportSup hom mvPolyAux_53 subfieldAux_16 subfieldAux_33 subfieldAux_30 inrAevalIff)
namespace PrimeMvPolyCond_21
/-- 取elimInr_11为⟨(e v.1.1, v.1.2), v.2⟩。 -/
def elimInr_11 {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : inrE fun _ : κ' => n) : inrE fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩
/-- 用外延性验证Function.Injective。 -/
theorem injectiveElimInr_2 {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (elimInr_11 n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [elimInr_11, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)
/-- 用归纳法证明idlEqP恒等式。 -/
theorem finsupp5 {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : ProjH fun _ : κ' => n) :
    idlEqP p 1 (Finsupp.mapDomain (elimInr_11 n e) a) = idlEqP p 1 a := by
  unfold idlEqP
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl
/-- 改写后证明属于smDep3。 -/
theorem renameMembership_2 {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : psIdl K fun _ : κ' => n}
    (hF : F ∈ smDep3 p (fun _ : κ' => n) K 1 1 ⊓ smDep p (fun _ : κ' => n) K 1 k) :
    rename (elimInr_11 n e) F ∈ smDep3 p (fun _ : κ => n) K 1 1 ⊓ smDep p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [smDep3, mem_restrictSupport_iff] at h1
  rw [smDep, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [smDep3, mem_restrictSupport_iff, support_rename_of_injective (injectiveElimInr_2 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ idlEqP p 1 _
    rw [finsupp5]
    exact h1 hb
  · rw [smDep, mem_restrictSupport_iff, support_rename_of_injective (injectiveElimInr_2 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show idlEqP p 1 _ ≤ k
    rw [finsupp5]
    exact h2 hb
/-- 化简后证明sm15的上界。 -/
theorem renameElimInrLe {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : Pt p κ (psIdl K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    sm15 p K n k (r ∘ e) ≤ sm15 p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (elimInr_11 n e) F, renameMembership_2 p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl
/-- 化简后证明hom恒等式。 -/
theorem mvPolyInl_4 {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (supportSup w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, supportSup, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl
/-- 化简后证明subfieldAux_16恒等式。 -/
theorem subfieldAux_97 {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (WittField p)) (E : κ → ℕ) (x : ArithCarrier_3 Empty Unit s) :
    subfieldAux_16 (s := s) p n k τ (fun i => i.elim) (mvPolyAux_138 u) x =
      evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [subfieldAux_16, evalWittVector_2, relativeLogHeightCore, mvPolyAux_53, mvPolyAux_138, mvPolyInl_4]
/-- 化简后证明subfieldAux_33恒等式。 -/
theorem subfieldEq_31 {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    subfieldAux_33 p n (mvPolyAux_138 u) (fun j _ => g j) j () = subfieldAux_41 p n u g j () := by
  simp [subfieldAux_33, subfieldAux_41, mvPolyAux_138]
/-- 化简后证明subfieldAux_30恒等式。 -/
theorem subfieldAux_91 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    subfieldAux_30 (ι := ι) (s := s) p n (fun j _ => g j) j () =
        subfieldAux_41 p n (arithAllDegreesForm_6 (ι := ι) s) g j () := by
  simp [subfieldAux_30, subfieldAux_41, arithAllDegreesForm_6]
end PrimeMvPolyCond_21
open PrimeMvPolyCond_21 in
/-- 逐点验证PrimeMvPolyCond_21。 -/
theorem leTransArith : PrimeMvPolyCond_21 := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := Arithmetic.E.IsPoslyHomog.transLeCeilLe Arithmetic.E.IsPoslyHomog.exa Arithmetic.E.IsPoslyHomog.castPosOut
    Arithmetic.E.IsPoslyHomog.haveICharP_2 ι Empty Unit n s k hn hnk τ (fun i => i.elim) (mvPolyAux_138 u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [mvPolyAux_138] using hk) hg A hA
  rw [subfieldEq_31] at h1 h2
  rw [subfieldAux_91] at h2
  refine ⟨h1, ?_⟩
  have hr : subfieldAux_16 (s := s) p n k τ (fun i => i.elim) (mvPolyAux_138 u) =
      evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (subfieldAux_97 p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := renameElimInrLe p (ResGeo.PFC p) n (Arithmetic.E.IsPoslyHomog.trEqMul k)
      (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end

/- P.M33055 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
/-- 由hPdimT_2推出CardMvPolyCond_4。 -/
theorem hzeroZMODHkillKeyDep : CardMvPolyCond_4 :=
  hPdimT_2 Arithmetic.E.IsPoslyHomog.exa Arithmetic.E.IsPoslyHomog.castPosOut Arithmetic.E.IsPoslyHomog.leRflSupportIff Arithmetic.E.IsPoslyHomog.hsuppWittVector_2
      wittVectorSubfield_5 keyRelativeLogHeight
    powPosCastPos leTransArith oneLePowUnfold unfoldMulNonneg powNeZeroCastNeZero hsuppSupport_2 supportMonomial_20 subfieldAevalEq sub92 hkillKey
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end

/- P.M99862 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
/-- 取matrixAux_261为!![1, s; 0, 1]。 -/
def matrixAux_261 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]
/-- 由E.sections构造subAux_80。 -/
def subAux_80 {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k) (s : A.psIdl) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.sections e).map (mvPolyFractionRing (symMat (matrixAux_261 s) e))
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M56708 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
/-- 要求交的上界。 -/
def MatrixSubCond : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toGsGeo.StepGen S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matZ A.F t)) +
      A.B.globalDefect t S ≤ FMS.rank (S.map (matZ A.F t)) * Real.log q + 2 * lamBinEnt (Fintype.card ι + Fintype.card κ)
/-- 要求A.dg.deg的上界。 -/
def MatrixSubCond_5 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toGsGeo.StepGen Λ →
    A.dg.deg (RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ) ≤
      A.dg.deg (Λ.comap (matZ A.F t)) + lamBinEnt (Fintype.card ι + Fintype.card κ)
/-- 要求属于Real.log。 -/
def MatrixSubCond_3 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toGsGeo.StepGen Λ → 1 ≤ N → maxAbs t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).directSum Λ).map (matZ A.F (RedEmptyLeft.evalNeElim t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * lamBinEnt (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.comap (matZ A.F t))
/-- 要求A.dg.deg恒等式。 -/
def DegLamCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), A.dg.deg (RedEmptyLeft.lam E.z E.R) = ∑ v, -A.D (E.z v)
/-- 要求属于Real.log。 -/
def PrimesLogCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.sumR → e ≤ 2 * E.sumR + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal -
      90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)
/-- 要求A.dg.deg为零。 -/
def SubDegCond_2 : Prop := ∀ (A : SmMask) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0
/-- 要求和式的上界。 -/
def DegLogCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (s : A.psIdl), E.saMvP ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (subAux_80 E s (e + 1)) ≤ A.dg.deg (subAux_80 E s e) +
      A.idlEqP ((E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2
/-- 要求对数的上界。 -/
def SubDegCond_3 : Prop :=
  ∀ (A : SmMask) (s : A.psIdl) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg S - e * (e * (Real.log 2 + localHeight s) + logFinrank_2 A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (mvPolyFractionRing (symMat (matrixAux_261 s) e)))
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M33068 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由A.dg.deg构造addLeCard。 -/
def addLeCard (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (matZ A.F t)) +
    A.B.globalDefect t S
/-- 要求A.B.realize恒等式。 -/
def PrimesMatrixCond_3 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.realize ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι ∧ A.B.realize ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.realize ℓ (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) = A.B.realize ℓ S ⊓ SMS.Sub.comap t ⊥ ∧
    (A.B.realize ℓ S).map t ≤ A.B.realize ℓ (S.map (matZ A.F t))
/-- 要求交恒等式。 -/
def PrimesMatrixCond_11 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.localReal ℓ (s * t) S + A.B.localReal ℓ t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.localReal ℓ s (S.map (matZ A.F t)) + A.B.localReal ℓ t S
/-- 要求A.B.localReal恒等式。 -/
def PrimesMatrixCond_5 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.localReal ℓ (q • t) S =
      A.B.localReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FMS.rank (S.map (matZ A.F t)))
/-- 要求A.B.localReal为零。 -/
def PrimesMatrixCond_8 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.localReal ℓ t S = 0
/-- 要求A.B.localReal恒等式。 -/
def PrimesMatrixCond_7 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ) → A.B.localReal ℓ t S =
        A.B.localReal ℓ t' S
/-- 要求A.dg.deg恒等式。 -/
def DegSubCond : Prop :=
  ∀ (A : SmMask) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0
/-- 要求交恒等式。 -/
def MatrixSubCond_7 : Prop :=
  ∀ (A : SmMask) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toGsGeo.StepGen S →
    addLeCard A S (s * t) + addLeCard A (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      addLeCard A S t + addLeCard A (S.map (matZ A.F t)) s
/-- 要求addLeCard的上界。 -/
def MatrixSubCond_4 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toGsGeo.StepGen S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    addLeCard A S g ≤ FMS.rank S * Real.log q + logCost g
/-- 要求addLeCard的上界。 -/
def SubMatrixCond_2 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toGsGeo.StepGen X →
    addLeCard A X (projLeftMat ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2
/-- 要求addLeCard恒等式。 -/
def SubMatrixCond : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toGsGeo.StepGen K → q ≠ 0 →
    addLeCard A K (q • inclRightMat κ ι) = FMS.rank K * Real.log |(q : ℝ)|
/-- 要求addLeCard恒等式。 -/
def MatrixSubCond_6 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ) → addLeCard A S t = addLeCard A S t'
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesMatrixCond_11
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] [Fintype μ] in
/-- 由Matrix.map_mul推出乘积恒等式。 -/
theorem mul45 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
/-- 改写后证明交恒等式。 -/
theorem linMap2 (A : SmMask) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)).map (matZ A.F t) =
      S.map (matZ A.F t) ⊓ SMS.Sub.comap (matZ A.F s) ⊥ := by
  rw [mul45, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]
end PrimesMatrixCond_11
open PrimesMatrixCond_11 in
/-- 改写后证明PrimesMatrixCond_11。 -/
theorem grpOverSubmSystem (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_11 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (grpOver A ℓ t S).2.2.2
  have hK : A.B.realize ℓ (S.map (matZ A.F t)) ⊓ SMS.Sub.comap s ⊥ ⊓ (A.B.realize ℓ S).map t =
      (A.B.realize ℓ S ⊓ SMS.Sub.comap (s * t) ⊥).map t := by
    rw [← SMS.Sub.comapEqV, SMS.Sub.comapSm2, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.localReal ℓ (s * t) S = A.B.localReal ℓ s (S.map (matZ A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.realize ℓ (S.map (matZ A.F t))).map s) (((A.B.realize ℓ S).map t).map s) := by
    rw [NumberFieldPrimesPlaceDegData.localReal, mul45, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL]
    exact (A.B.pl ℓ).T.rel_add (SMS.Sub.monoE s hXY) (grpOver A ℓ s (S.map (matZ A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel8 s hXY
  rw [← (A.B.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  have h₃ : A.B.localReal ℓ t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.realize ℓ (S.map (matZ A.F t)) ⊓ SMS.Sub.comap s ⊥)
        ((A.B.realize ℓ S ⊓ SMS.Sub.comap (s * t) ⊥).map t) := by
    rw [NumberFieldPrimesPlaceDegData.localReal, linMap2, (grpOver A ℓ s (S.map (matZ A.F t))).2.2.1,
        (grpOver A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam SMS SMS.Sub
namespace PrimesMatrixCond_5
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明A.natNeEval2恒等式。 -/
theorem relEqReal14 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hkerAux : A.B.realize ℓ (S ⊓ comap (matZ A.F t) (⊥ : A.M.Sub κ)) = A.B.realize ℓ S ⊓ comap t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.natNeEval2 ℓ).T.rel ((A.B.realize ℓ S).map t) ((A.natNeEval2 ℓ).T.scale ϑ ((A.B.realize ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FMS.rank (S.map (matZ A.F t))) := by
  have e := EvalNeZero.relEqReal11 t (A.B.isPurerank ℓ S).1 (hkerAux ▸ (A.B.isPurerank ℓ _).1) h
  rw [← hkerAux, (A.B.isPurerank ℓ S).2, (A.B.isPurerank ℓ _).2, FMS.rankMapKer (matZ A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FMS.valNonneg5 _)) (mul_nonneg h (FMS.valNonneg5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
end PrimesMatrixCond_5
/-- 用外延性验证PrimesMatrixCond_5。 -/
theorem matrixGrpOver (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_5 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matZ A.F (q • t) = (q : A.F) • matZ A.F t := by
    ext
    simp [matZ]
  have hC := (A.natNeEval2 ℓ).T.map_mem_C t _ (A.B.isPurerank ℓ S).1.1
  have e' : (A.B.realize ℓ S).map (q • t) = (A.natNeEval2 ℓ).T.scale (padicValInt ℓ q) ((A.B.realize ℓ S).map t) := by
    rw [← A.B.map_smul_eq_scale_padicValInt ℓ _ hC q hq, Sub.hIdL, Matrix.smul_mul, Matrix.one_mul]
  rw [NumberFieldPrimesPlaceDegData.localReal, e, smulSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    (A.natNeEval2 ℓ).T.rel_add (matLeS q t _) (grpOver A ℓ t S).2.2.2, e',
    PrimesMatrixCond_5.relEqReal14 A ℓ t S (grpOver A ℓ t S).2.2.1 (Nat.cast_nonneg _), NumberFieldPrimesPlaceDegData.localReal]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam SMS SMS.Sub
/-- 用外延性验证PrimesMatrixCond_8。 -/
theorem castRingHomMatrix (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_8 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matZ A.F s * matZ A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matZ A.F t * matZ A.F s = matZ A.F (1 - t * s) := by
    ext i j
    simp [matZ, Matrix.mul_apply, Matrix.one_apply]
  have himgAux : S.map (matZ A.F t) = (⊤ ⊓ S.comap (matZ A.F s)) ⊓ Sub.comap
      (matZ A.F (1 - t * s)) ⊥ := by
    rw [comapSm13 hc, top_inf_eq, inf_comm, e]
  have hEq34 : A.B.realize ℓ (S.map (matZ A.F t)) ≤ (A.B.realize ℓ S).map t := by
    rw [himgAux, (grpOver A ℓ (1 - t * s) _).2.2.1, A.B.realize_inf_comap, comapSm13 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.natNeEval2 ℓ).T.rel_eq_zero_of_le hEq34
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesMatrixCond_7
/-- 由Matrix.map_sub推出差恒等式。 -/
theorem subEq_48 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    matZ R (t - t') = matZ R t - matZ R t' :=
  Matrix.map_sub _ Int.cast_sub _ _
/-- 改写后证明A.B.realize的上界。 -/
theorem grpOverLeSubmSystem (grpOver : PrimesMatrixCond_3) (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ)) :
    A.B.realize ℓ S ≤ SMS.Sub.comap (t - t') ⊥ := by
  rw [← subEq_48] at h
  have hkerAux := (grpOver A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hkerAux
  rw [hkerAux]
  exact inf_le_right
end PrimesMatrixCond_7
/-- 改写后证明PrimesMatrixCond_7。 -/
theorem grpOver_4 (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_7 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [NumberFieldPrimesPlaceDegData.localReal, NumberFieldPrimesPlaceDegData.localReal, MatCalculus.coeCongrEq h,
    MatCalculus.coeCongrEq (PrimesMatrixCond_7.grpOverLeSubmSystem grpOver A ℓ h)]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace DegSubCond
variable (A : SmMask)
/-- 用外延性验证乘积为一。 -/
private theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMat A.F e * reindexMat A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMat, Ne.symm hk])
    (by simp)]
  simp [reindexMat, Matrix.one_apply, eq_comm]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_10 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← SMS.Sub.subEqBot2 (reindexMat A.F e), A.dg.reindex e ⊥ (SMS.GeneratedBy.bot ι)]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← SMS.Sub.subEqTop5 (mulEqOne_17 A e), A.dg.reindex e ⊤ (SMS.GeneratedBy.top ι)]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_12 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqBot12, A.dg.directSum _ _ (SMS.GeneratedBy.bot ι) (SMS.GeneratedBy.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.degEqZero
  rw [unit, add_zero]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqTop11, A.dg.directSum _ _ (SMS.GeneratedBy.top ι) (SMS.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero2
  rw [unit, add_zero]
/-- 用归纳法证明A.dg.deg恒等式。 -/
theorem degEq_15 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degEq_12, degEq_10 A (Equiv.emptySum (Fin 0) Unit), ← degEq_5,
      degEq_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.degEqZero, A.degEqZero2⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← degEq_10 A e, degEq_12, ← degEq_9 A e, degEq_5]
    exact ih
end DegSubCond
/-- 改写后证明DegSubCond。 -/
theorem degEqEquivFin : DegSubCond := fun A ι _ => by
  rw [DegSubCond.degEq_10 A (Fintype.equivFin ι),
      DegSubCond.degEq_9 A (Fintype.equivFin ι)]
  exact DegSubCond.degEq_15 A _
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace MatrixSubCond_7
variable {A : SmMask} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] [Fintype μ] in
/-- 由Matrix.map_mul推出乘积恒等式。 -/
theorem mul45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ A.F (s * t) =
    matZ A.F s * matZ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)
/-- 改写后证明交恒等式。 -/
theorem sms8 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ SMS.Sub.comap (matZ A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) := by
  rw [mul45, ← SMS.Sub.comapEqV, inf_assoc, ← SMS.Sub.comapSmId3, inf_bot_eq]
/-- 改写后证明交恒等式。 -/
theorem submSystemEqMatrix_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)).map (matZ A.F t) =
      S.map (matZ A.F t) ⊓ SMS.Sub.comap (matZ A.F s) (⊥ : A.M.Sub μ) := by
  rw [mul45, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEq_514 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (matZ A.F (s * t)) = (S.map (matZ A.F t)).map (matZ A.F s) := by
  rw [mul45, SMS.Sub.hIdL]
/-- 改写后证明A.B.globalDefect恒等式。 -/
theorem primesENNRealEq_5 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalReal t S ≠ ∞) :
    A.B.globalDefect t S = (A.B.globalReal t S).toReal := by
  rw [NumberFieldPrimesPlaceDegData.globalReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), NumberFieldPrimesPlaceDegData.globalDefect]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
/-- 改写后证明和式恒等式。 -/
theorem addEqPrimes {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toGsGeo.StepGen S) (hS' : A.B.toGsGeo.StepGen S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.globalDefect t S + A.B.globalDefect t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.localReal ℓ t S + A.B.localReal ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [primesENNRealEq_5 h, primesENNRealEq_5 h', ← ENNReal.toReal_add h h', NumberFieldPrimesPlaceDegData.globalReal, NumberFieldPrimesPlaceDegData.globalReal,
    ← ENNReal.tsum_add]
  simp only [mul_add]
/-- 逐点验证交恒等式。 -/
theorem globalKernel (mul : PrimesMatrixCond_11) {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.globalDefect (s * t) S + A.B.globalDefect t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.globalDefect s (S.map (matZ A.F t)) + A.B.globalDefect t S := by
  have hK : A.B.toGsGeo.StepGen (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    SMS.GeneratedBy.inf hS (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot μ))
  rw [addEqPrimes hS hK, addEqPrimes (SMS.GeneratedBy.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)
end MatrixSubCond_7
/-- 由线性关系推出MatrixSubCond_7。 -/
theorem divisorsBoundMatrixEq (mul : PrimesMatrixCond_11) : MatrixSubCond_7 := by
  intro A ι κ μ _ _ _ s t S hS
  have := MatrixSubCond_7.globalKernel mul hS s t
  simp only [addLeCard, MatrixSubCond_7.sms8, MatrixSubCond_7.submSystemEqMatrix_2, MatrixSubCond_7.matrixEq_514]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 改写后证明MatrixSubCond_6。 -/
theorem unfoldTsumCongrMap : PrimesMatrixCond_7 → MatrixSubCond_6 := by
  intro congr A ι κ _ _ t t' S h
  have hUnfoldE : A.B.globalDefect t S = A.B.globalDefect t' S := by
    unfold NumberFieldPrimesPlaceDegData.globalDefect
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold addLeCard
  rw [MatCalculus.kercongr h, MatCalculus.coeCongrEq h, hUnfoldE]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end

/- P.M32813 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open Arithmetic.V.SubIffFam.AdjugateFilterNe
section MvPowerSeriesCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}
/-- 改写后证明Matrix.of恒等式。 -/
private theorem matrixGtPderiv (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (valuationLtOne_15 p f).det := by
  rw [RingHom.map_det]
  rfl
/-- 由Fact.out推出analyticAtMatrix为正。 -/
private theorem valuePos_77 {m : ℕ} (v : Fin s × Fin m) : 0 < analyticAtMatrix p v := by
  unfold analyticAtMatrix
  have := (Fact.out : p.Prime).pos
  positivity
/-- 由Finset.sup_mono推出赋值的上界。 -/
private theorem totalDegreeLeG {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (valuationLtOne_15 p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((pderivEqZero l (f i)).trans (hf i))
open Classical in
/-- 按条件分段定义pre。 -/
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0
/-- 由pre推出algebraMap恒等式。 -/
private theorem algebraMapEqR {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec
/-- 改写后证明pre恒等式。 -/
private theorem preEq_2 {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebraMapEqR ⟨0, map_zero _⟩, map_zero])
end MvPowerSeriesCond
section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 由多项式不等式推出属于mvPolyAux_29。 -/
private theorem fractionRingMvPoly_4 {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (valuationLtOne_15 p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    arithAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (submAux_137 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (analyticAtMatrix p) 1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      arithAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (carrierAlgebraMap (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det)
          (analyticAtMatrix p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      arithAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (dep4 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det hΔ)
          (analyticAtMatrix p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hd0Aux : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (mvPolyWittVector_2 F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (mvPolyWittVector_2 F (t + 1) m)).injective p
  set S := mvPolyWittVector_2 F (t + 1) m with hS
  have hcSCore : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have hLtAux_10 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (submAux_137 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((valuationLtOne_15 p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using adjugateLeMul (valuationLtOne_15 p f) (totalDegreeLeG f hf) i l
  have hinv : ∀ k i l, algebraMapDet p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [algebraMapDet, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd0Aux, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), mvPolyAux_74 (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [mvPolyAux_74, hk, dite_true]
  have hCastPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hToNatEqAlgebraMap : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (carrierAlgebraMap (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have hPowEqAlgebraMap_2 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (dep4 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have hMulDistinct_2 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have hNatDegreeBound : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneSubm F) _ _)
    (fun r => by rw [hcSCore]; exact mvPolyMembership_4 _ _ (hLtAux_10 _ le_rfl)) 0 1 0 0
    (fun l => mvPolyMembership_4 _ _ (hLtAux_10 _ le_rfl))
    (fun k i l => mvPolyMembership_4 _ _ (hLtAux_10 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert mvPolyMembership_3 (submAux_137 F) (analyticAtMatrix p) 1 (l, ⟨k, hk⟩) using 2
      simp [analyticAtMatrix])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneAux_17 Δ) _ _)
      (fun r => by
        rw [hcSCore]
        exact mvPolyMembership_4 _ _ (hToNatEqAlgebraMap _ (algebraMap K R r) le_rfl (by simp [hMulDistinct_2])))
      0 2 1 1
      (fun l => mvPolyMembership_4 _ _ (hToNatEqAlgebraMap _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => mvPolyMembership_4 _ _ (by
        rw [hNatDegreeBound]
        exact hToNatEqAlgebraMap _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPoly_2 (monotoneAux_17 Δ) _ _ ?_
          (mvPolyMembership_3 (carrierAlgebraMap (L := F) Δ) (analyticAtMatrix p) 0 _)
        have := hCastPos k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneDep Δ hΔ) _ _)
      (fun r => by
        rw [hcSCore]
        exact mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (algebraMap K R r) (by simp [hMulDistinct_2])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((valuationLtOne_15 p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [hCastPos k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPoly_2 (monotoneDep Δ hΔ) _ _ ?_
          (mvPolyMembership_3 (dep4 (L := F) Δ hΔ) (analyticAtMatrix p) 0 _)
        have := hCastPos k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i
end Bounds
section hexistsAux
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 逐点验证赋值恒等式。 -/
private theorem fractionRingMvPoly_5 {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (valuationLtOne_15 p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det ^ (2 * analyticAtMatrix p v)) *
        arithAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ^ (2 * analyticAtMatrix p v) * (x v.1).coeff (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  obtain ⟨hι, hgen⟩ := letIAux_6 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let unitGt : Fin (t + 1) × Fin m → U := fun v' =>
    (mvPolyWittVector p K (specCommRingCat p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have hRenameEq_4 : rename (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * analyticAtMatrix p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ unitGt (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2
  have hMvPolyEq_11 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have hContinuousAtEqContinuousAtConst : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, hMvPolyEq_11, aeval_X]
  have hMatrixEq_18 : ∀ v', ψ (unitGt v') = (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have hmapAux := wittVectorEqSubfield p ψ (specCommRingCat p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (specCommRingCat p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact hMvPolyEq_11 l n
    rw [hx] at hmapAux
    rw [← hmapAux, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← hMvPolyEq_11, ← map_pow, ← map_mul, hRenameEq_4, ← AlgHom.coe_toRingHom, eval₂_comp_left, hContinuousAtEqContinuousAtConst]
  congr 1
  funext v'
  exact hMatrixEq_18 v'
end hexistsAux
/-- 用反证法证明PrimeCharPCond_29。 -/
theorem eqZeroOrPos_3 : PrimeCharPCond_29 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hHexists : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A),
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det := by
    intro A _ _ x
    rw [coeffEqAeval_3, matrixGtPderiv]
  by_cases hΔ : (valuationLtOne_15 p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [hHexists, hΔ, map_zero, zero_pow (by have := valuePos_77 (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  set d : F := algebraMap R F Δ with hd
  have hCastPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := detLeCard_2 (valuationLtOne_15 p f) (fun _ => g) (totalDegreeLeG f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hWdef : ∀ v : Fin (t + 1) × Fin m,
      ((analyticAtMatrix p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := fun v => by
    simp [analyticAtMatrix]
  let ξ : Fin (t + 1) × Fin m → mvPolyWittVector_2 F (t + 1) m := fun v => arithAux_85 (F := F) p f m v.2 v.1
  let finIdx : Fin (t + 1) × Fin m → mvPolyWittVector_2 F (t + 1) m := fun v => C (d ^ (2 * analyticAtMatrix p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have integerAux_16 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' integerAux_16, pow_add, Nat.add_sub_cancel' integerAux_16]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (finIdx v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * analyticAtMatrix p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := hCastPos v.2
      have hw := hWdef v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → mvPolyWittVector_2 R (t + 1) m := fun v =>
    ∑ b ∈ (finIdx v).support, monomial b (pre ((finIdx v).coeff b))
  have hPowerSeriesEq_3 : ∀ v b, (η v).coeff b = pre ((finIdx v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, preEq_2 hinj]
  have hAlgebraMapEq_72 : ∀ v, map (algebraMap R F) (η v) = finIdx v := fun v => by
    ext b
    rw [coeff_map, hPowerSeriesEq_3, algebraMapEqR (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, hPowerSeriesEq_3] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, preEq_2 hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [hWdef] at h1
    push_cast at h1 ⊢
    linarith
  · rw [hPowerSeriesEq_3]
    have hr := (fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * analyticAtMatrix p v) = algebraMap R F (pre ((finIdx v).coeff b)) := by
      rw [algebraMapEqR (hexists v b)]
      change _ = (C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases totalDegreeEqZero_3 Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((finIdx v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * analyticAtMatrix p v : ℕ) : ℤ) := by
        have hw := hWdef v
        have hq := hCastPos v.2
        have hLe_2 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * analyticAtMatrix p v ≤ 4 * (t + 1 + 1) * (g + 1) * analyticAtMatrix p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [hHexists]
    exact fractionRingMvPoly_5 f m hΔ η hAlgebraMapEq_72 A x v
end Arithmetic.V.SubIffFam
end
end
end

/- P.M61350 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)
/-- 要求Finsupp.weight的上界。 -/
private def BelowA (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w
/-- 要求BelowA。 -/
private def BelowFinsuppCond (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  BelowA ω (Finsupp.weight ω e) (P - monomial e γ)
/-- 由he推出BelowA。 -/
private lemma belowMembership {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, BelowA ω w (f i)) : BelowA ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he
/-- 改写后证明Finsupp.weight的上界。 -/
private lemma finsuppBound_11 {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
/-- 改写后证明Finsupp.single恒等式。 -/
private lemma eEqFinsupp {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)
/-- 整理多项式得Finsupp.weight的上界。 -/
private lemma BelowFinsuppCond.finsuppBd {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact finsuppBound_11 ω h
/-- 改写后证明BelowA。 -/
private lemma belowAux_13 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : BelowA ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : BelowA ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)
/-- 改写后证明BelowA。 -/
private lemma belowAux_16 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : BelowA ω w' Q) :
    BelowA ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)
/-- 整理多项式得BelowFinsuppCond。 -/
private lemma BelowFinsuppCond.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ e P) (hQ : BelowFinsuppCond ω δ f Q) : BelowFinsuppCond ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold BelowFinsuppCond
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact belowAux_13 ω hP (fun _ h' => hQ.finsuppBd ω h') d h
  · exact belowAux_16 ω (fun _ h' => finsuppBound_11 ω h') hQ d h
/-- 化简后证明BelowFinsuppCond。 -/
private lemma mvPolyAux_391 : BelowFinsuppCond ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he
/-- 用归纳法证明BelowFinsuppCond。 -/
private lemma prodMemSum_3 [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, BelowFinsuppCond ω (γ i) (e i) (P i)) :
    BelowFinsuppCond ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyAux_391 ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 用归纳法证明BelowFinsuppCond。 -/
private lemma BelowFinsuppCond.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : BelowFinsuppCond ω γ e P)
    (k : ℕ) : BelowFinsuppCond ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using mvPolyAux_391 ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP
/-- 改写后证明BelowFinsuppCond。 -/
private lemma prodGtMonomial [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, BelowFinsuppCond ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    BelowFinsuppCond ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := prodMemSum_3 ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this
/-- 用反证法证明系数恒等式。 -/
private lemma BelowFinsuppCond.coeffEq_5 [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra hNeA
    exact absurd (hP e (mem_support_iff.2 hNeA)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0
end Weighted
/-- 按条件分段定义lexAux。 -/
private def lexAux (p n m : ℕ) (v : inrE fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0
/-- 逐点验证Finsupp.weight恒等式。 -/
private lemma finsuppEqToLex (p n m : ℕ) (I : ProjH fun _ : Fin n => m + 1) :
    Finsupp.weight (lexAux p n m) I = toLex (domDeg p I) := by
  rw [← toLex_ofLex (Finsupp.weight (lexAux p n m) I)]
  congr 1
  funext l
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (lexAux p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, lexAux]
/-- 改写后证明幂恒等式。 -/
private lemma prodEq_42 (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : ProjH fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ domDeg p I i := by
  classical
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp
/-- 整理多项式得FromBlocksDetCond。 -/
theorem outPrime_9 : FromBlocksDetCond := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (lexAux p n m) (Finsupp.single w 1) = lexAux p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, BelowFinsuppCond (lexAux p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (degNeEval p m a (X v)) := by
    intro v
    have hsplit : degNeEval p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [degNeEval, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold BelowFinsuppCond
    rw [hsplit, hw]
    refine belowMembership _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [eEqFinsupp he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [lexAux, hi.ne', (hi.trans hgt).ne'],
        by simp [lexAux, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (lexAux p n m) d ≤ Finsupp.weight (lexAux p n m) I := by
    intro d hd
    rw [finsuppEqToLex, finsuppEqToLex]
    exact hI d hd
  have hC : ∀ b, degNeEval p m a (C b) = C b := fun b => by simp [degNeEval]
  have htermA : ∀ d ∈ P.support, (degNeEval p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (prodGtMonomial _ (degNeEval p m a) _ hX d).coeffEq_5 _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl htermA, Finset.sum_ite_eq', prodEq_42]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
/-- 由monotoneLeRfl推出MonotoneCondCond。 -/
theorem arithAux_17 : MonotoneCondCond := monotoneLeRfl
/-- 由unfoldLtOrGe推出PrimeENNRealCond。 -/
theorem arithAux_164 : PrimeENNRealCond := unfoldLtOrGe
/-- 由hZtopHtail推出该结论。 -/
theorem heightOneSpectrumValuation_7 : ComputableAddSubgroupCond :=
  hZtopHtail
    (fun p _ => Arithmetic.submoduleMatrix.elim2.arithSubmMatrix_33 p (Arithmetic.submoduleMatrix.elim2.primeArith_2 p)
      (Arithmetic.submoduleMatrix.elim2.primeArith_3 p) (Arithmetic.submoduleMatrix.elim2.primeArith_5 p))
    arithAux_164
/-- 由eqZeroOrPos_3推出PrimeCharPCond_29。 -/
theorem arithAux_101 : PrimeCharPCond_29 := eqZeroOrPos_3
/-- 由arithAux_81推出PrimeCharPCond_24。 -/
theorem arithSubmMatrix_7 : PrimeCharPCond_24 :=
  arithAux_81
    (fun p _ K _ _ => ⟨Arithmetic.submoduleMatrix.elim2.coordBlowupSubst p K,
      Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeCharP_5 p K Arithmetic.submoduleMatrix.SubgroupCoreCondCond.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeCharP_6 p K (Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreCondCond.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeCharP_4 p K (Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreCondCond.rangeNatDegree⟩)
    heightOneSpectrumValuation_7 arithAux_101
/-- 由aevalWittVector推出PrimeShiftCond。 -/
theorem arithAux_143 : PrimeShiftCond := aevalWittVector
/-- 由aevalX推出PrimeCharPCond_4。 -/
theorem aevalX_2 : PrimeCharPCond_4 := aevalX
/-- 由aevalCoeff_2推出PrimeCharPCond_58。 -/
theorem aevalCoeff_4 : PrimeCharPCond_58 := aevalCoeff_2 aevalX_2
/-- 由arithCond_17推出PrimeCharPCond_9。 -/
theorem aevalCoeff : PrimeCharPCond_9 := arithCond_17 aevalCoeff_4
/-- 由subalgebraCharP推出PrimeCharPCond_13。 -/
theorem evalEq_25 : PrimeCharPCond_13 := subalgebraCharP aevalX_2 arithAux_143
/-- 由hlengthCharP推出PrimeCharPCond_61。 -/
theorem aevalCoeff_3 : PrimeCharPCond_61 := hlengthCharP aevalX_2 arithAux_143 aevalCoeff_4
/-- 由outPrime_9推出FromBlocksDetCond。 -/
theorem polyAux_3 : FromBlocksDetCond := outPrime_9
/-- 由univCoeffEq推出PrimeCharPCond_12。 -/
theorem aevalXArith : PrimeCharPCond_12 := univCoeffEq aevalX_2 arithAux_143
/-- 由hspanCharP推出PrimeCharPCond_7。 -/
theorem evalEqAevalCoeff : PrimeCharPCond_7 :=
  hspanCharP evalEq_25 aevalCoeff_3 polyAux_3 aevalXArith
end Arithmetic.V.SubIffFam
end
end

/- P.M10128 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.TaylorExpansionCore
  Arithmetic.submoduleMatrix.CoreNatAbs
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section PairComm
variable {σ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def supportCoeff_2 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, supportCoeff (q.coeff k)
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff_3 {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : supportCoeff_2 q = ∑ k ∈ t, supportCoeff (q.coeff k) := by
  unfold supportCoeff_2
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, supportCoeffEqZero]
/-- 分情形证明系数的上界。 -/
private theorem supportCoeffBound_15 (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    supportCoeff (q.coeff k) ≤ supportCoeff_2 q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => supportCoeff (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, supportCoeffEqZero]
    exact Nat.zero_le _
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_6 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (p + q) ≤ supportCoeff_2 p + supportCoeff_2 q := by
  classical
  rw [supportCoeffEqCoeff_3 (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    supportCoeffEqCoeff_3 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    supportCoeffEqCoeff_3 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact supportCoeffBound_3 _ _
/-- 用归纳法证明和式的上界。 -/
private theorem supportCoeffBound_4 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, supportCoeff_2 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 改写后证明supportCoeff_2的上界。 -/
private theorem supportCoeffLeNatAbs_2 (n : ℕ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (Polynomial.monomial n P) ≤ supportCoeff P := by
  classical
  rw [supportCoeffEqCoeff_3 (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]
/-- 逐步推得乘积的上界。 -/
private theorem supportCoeffBound_8 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportCoeff_2 (p * q) ≤ supportCoeff_2 p * supportCoeff_2 q := by
  calc supportCoeff_2 (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, supportCoeff (p.coeff i) * supportCoeff (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (supportCoeffLeNatAbs_2 _ _).trans (supportCoeffBound_2 _ _)
    _ = supportCoeff_2 p * supportCoeff_2 q := by unfold supportCoeff_2; rw [Finset.sum_mul_sum]
/-- 要求q.natDegree的上界。 -/
private def SizedCore (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ supportCoeff_2 q ≤ 2 ^ w
/-- 由h.1.trans推出SizedCore。 -/
private theorem SizedCore.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : SizedCore d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : SizedCore d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩
/-- 改写后证明SizedCore。 -/
private theorem SizedCore.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : SizedCore d t
    w p)
    (h' : SizedCore d' t' w' q) : SizedCore (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (supportCoeffBound_8 p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)
/-- 改写后证明SizedCore。 -/
private theorem sizedPoly {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : supportCoeff P ≤
    2 ^ w) :
    SizedCore 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (supportCoeffLeNatAbs_2 0 P).trans hw
/-- 用归纳法证明SizedCore。 -/
private theorem SizedCore.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : SizedCore d t w q) (n :
    ℕ) :
    SizedCore (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using sizedPoly (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [supportCoeffEqOne]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge
/-- 逐步推得SizedCore。 -/
private theorem sizedAux_10 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : PolyDegreeBound g
    q) :
    SizedCore g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc supportCoeff_2 q = ∑ k ∈ Finset.range (g + 1), supportCoeff (q.coeff k) :=
        supportCoeffEqCoeff_3 fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]
/-- 由h.1.trans推出PolyDegreeBound。 -/
private theorem SizedCore.powLePowRightTwoPos_2 {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : SizedCore d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : PolyDegreeBound B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((supportCoeffBound_15 q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩
/-- 改写后证明supportCoeff的上界。 -/
private theorem supportCoeffBound_9 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    supportCoeff (rename f P) ≤ supportCoeff P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, supportCoeffLeNatAbs]
/-- 改写后证明SizedCore。 -/
private theorem SizedCore.sizedRename {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : SizedCore d t w q) : SizedCore d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [supportCoeffEqCoeff_3 (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact supportCoeffBound_9 _ _
/-- 改写后证明supportCoeff为一。 -/
private theorem supportCoeffEqOne_2 (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, supportCoeffLeNatAbs]
  rfl
end PairComm
section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}
/-- 取elimInr_28为Sum.map id Sum.inl。 -/
private def elimInr_28 (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl
/-- 由q.map构造mvPolyAux_162。 -/
private def mvPolyAux_162 (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (elimInr_28 η)).toRingHom
/-- 以乘积定义mvPolyAux_432。 -/
private def mvPolyAux_432 (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j
/-- 逐点定义mvPolyAux_387。 -/
private def mvPolyAux_387 (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (elimInr_28 η) dl ^ (g + 2) * mvPolyAux_432 (fun _ => g * g + g + 1)
/-- 逐点定义polynomialMvPoly_4。 -/
private def polynomialMvPoly_4 (𝓜 : BinGauss γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  mvPolyAux_162 η (𝓜.el φ₁) ^ a₁ * mvPolyAux_162 η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (elimInr_28 η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      mvPolyAux_432 fun j => (k j + (g * g + g + 1 : ℕ)).toNat)
/-- 逐点定义mvPolyElim。 -/
private def mvPolyElim (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (b D g : ℕ) :
    UniformlyEncardCond γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := mvPolyAux_387 η 𝓜.dl g
  W := mvPolyAux_162 η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (polynomialMvPoly_4 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => polynomialMvPoly_4 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := polynomialMvPoly_4 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _
section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)
omit [Fintype η] in
/-- 逐点验证evalAt恒等式。 -/
private theorem derivationEq_41 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalAt c x (rename (elimInr_28 η) P) = evalAt c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ elimInr_28 η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [evalAt, coe_eval₂Hom, eval₂_rename, h]
omit [Fintype η] in
/-- 用外延性验证evalOver恒等式。 -/
private theorem evalDerivationEq (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalOver c x Θ (mvPolyAux_162 η q) = evalOver c (fun l => x (.inl l)) Θ q := by
  unfold evalOver mvPolyAux_162
  rw [Polynomial.eval₂_map, show (evalAt c x).comp (rename (elimInr_28 η)).toRingHom =
    evalAt c (fun l => x (.inl l)) from RingHom.ext fun P => derivationEq_41 c x P]
/-- 化简后证明evalAt恒等式。 -/
private theorem derivationEqInr (k : η → ℕ) : evalAt c x (mvPolyAux_432 k) = ∏ j, x (.inr j) ^ k j := by
  simp only [mvPolyAux_432, map_prod, map_pow, evalAt, eval₂Hom_X', Sum.elim_inr]
/-- 改写后证明evalAt恒等式。 -/
private theorem derivationEq_39 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    evalAt c x (mvPolyAux_387 η dl g) =
      evalAt c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [mvPolyAux_387, map_mul, map_pow, derivationEq_41, derivationEqInr]
omit [Fintype η] in
/-- 由eval₂_mul推出乘积恒等式。 -/
private theorem mulEq_228 (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    evalOver c x Θ (p * q) = evalOver c x Θ p * evalOver c x Θ q := Polynomial.eval₂_mul _ _
omit [Fintype η] in
/-- 由eval₂_pow推出幂恒等式。 -/
private theorem powEq_116 (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    evalOver c x Θ (p ^ n) = evalOver c x Θ p ^ n := Polynomial.eval₂_pow _ _ _
omit [Fintype η] in
/-- 由eval₂_C推出evalOver恒等式。 -/
private theorem evalDerivationEqDerivation_2 (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    evalOver c x Θ (Polynomial.C P) = evalAt c x P := Polynomial.eval₂_C _ _
variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx
omit [Fintype η] in
/-- 改写后证明幂恒等式。 -/
private theorem inrEq_13 {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]
/-- 由整数约束推出evalOver恒等式。 -/
private theorem derivationEq_18 (𝓜 : BinGauss γ s Φ Unit) (g : ℕ)
    (hvAux : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f = evalOver c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    evalOver c x Θ (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      evalAt c x (mvPolyAux_387 η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) : S)) := by
  have hprodA : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (inrEq_13 x u hx k hk j).symm
  have hK : evalAt c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      evalAt c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        evalAt c (fun l => x (.inl l)) 𝓜.dl ^ a₁ * evalAt c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [polynomialMvPoly_4, mulEq_228, mulEq_228, powEq_116, powEq_116, evalDerivationEqDerivation_2, evalDerivationEq,
    evalDerivationEq, map_mul, map_pow, derivationEq_41, derivationEqInr, derivationEq_39, ←
        hvAux, ← hvAux,
    hprodA, hK]
  ring
variable [Fintype ψ] [Fintype ζ]
/-- 由整数约束推出evalOver恒等式。 -/
private theorem evalDerivationEqDerivation_3 (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.CardAbs g)
    (algebraMapAux_157 : b + D ≤ g)
    (hvAux : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f = evalOver c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    evalOver c x Θ ((mvPolyElim 𝓜 𝒞 b D g).β f) =
      evalAt c x (mvPolyAux_387 η 𝓜.dl g) * 𝒞.mvPolyAux_81 b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have hpowA : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change evalOver c x Θ (polynomialMvPoly_4 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) hk]
  unfold WittVectorData.mvPolyAux_81 WittVectorData.mvP4 wittVector_13
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hpowA]
  ring
/-- 由整数约束推出evalOver恒等式。 -/
private theorem evalDerivationEqDerivation_4 (𝓜 : BinGauss γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.CardAbs g)
    (hvAux : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f = evalOver c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    evalOver c x Θ ((mvPolyElim 𝓜 𝒞 b D g).z f i) =
      evalAt c x (mvPolyAux_387 η 𝓜.dl g) * 𝒞.elimEvalEq 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change evalOver c x Θ ((𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.evalE2 v u
      f.1 i
    unfold WittVectorData.evalE2
    cases hz : 𝒞.z f.1 i with
    | none => simp [evalOver]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) hk, wittVector_13]
      ring
  · cases o with
    | none =>
      change evalOver c x Θ (polynomialMvPoly_4 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv f.2))
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change evalOver c x Θ (polynomialMvPoly_4 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [derivationEq_18 c x u hx Θ v 𝓜 g hvAux _ _ _ _ _ (by omega) h0]
      simp
end Values
end Construction
section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}
omit [Fintype γ] [Fintype Φ] in
/-- 改写后证明mvPolyAux_432的上界。 -/
private theorem mvPolyAux_405 (k : η → ℕ) :
    (mvPolyAux_432 (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))
omit [Fintype γ] [Fintype Φ] in
/-- 改写后证明supportCoeff至多为一。 -/
private theorem supportCoeffMvPoly (k : η → ℕ) : supportCoeff (mvPolyAux_432 (γ := γ) (s := s) k) ≤ 1 :=
  (supportCoeffBound_5 _ _).trans ((Finset.prod_le_prod fun j _ =>
    (supportCoeffBound_7 _ _).trans (by rw [supportCoeffEqOne_2, one_pow])).trans (by rw [Finset.prod_const_one]))
/-- 逐步推得幂的上界。 -/
private theorem renameLeSupportCoeff (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBoundedDegreeCond g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (elimInr_28 η) 𝓜.dl ^ r * mvPolyAux_432 k).totalDegree ≤ r * g + ∑ j, k j ∧
      supportCoeff (rename (elimInr_28 η) 𝓜.dl ^ r * mvPolyAux_432 k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans constructionAux.2.1.1))) (mvPolyAux_405
        k)), ?_⟩
  calc _ ≤ supportCoeff (rename (elimInr_28 η) 𝓜.dl ^ r) * supportCoeff (mvPolyAux_432 (γ := γ) (s := s) k) :=
      supportCoeffBound_2 _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((supportCoeffBound_7 _ _).trans
        (Nat.pow_le_pow_left ((supportCoeffBound_9 _ _).trans constructionAux.2.1.2) r)) (supportCoeffMvPoly k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]
/-- 由hOneEq_13推出SizedCore。 -/
private theorem sizedToNat (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBoundedDegreeCond g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    SizedCore (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hOneEq_13 : ∀ f, SizedCore g g (2 * g) (mvPolyAux_162 η (𝓜.el f)) := fun f =>
    (sizedAux_10 (constructionAux.2.2.2.1 f)).sizedRename _
  have hC := renameLeSupportCoeff 𝓜 constructionAux (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((hOneEq_13 φ₁).pow a₁).mul ((hOneEq_13 φ₂).pow a₂)).mul (sizedPoly hC.1 hC.2)
/-- 由多项式不等式推出PolyDegreeBound。 -/
private theorem toNatSumLeSum (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBoundedDegreeCond g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    PolyDegreeBound (8 * (g + 2) ^ 3) (polynomialMvPoly_4 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (sizedToNat 𝓜 constructionAux φ₁ a₁ φ₂ a₂ k).powLePowRightTwoPos_2 ?_ ?_ ?_ <;> omega
/-- 由多项式不等式推出BddDegA。 -/
private theorem boundedDegreeMvPoly_31 (𝓜 : BinGauss γ s Φ Unit) {g : ℕ} (constructionAux : CardBoundedDegreeCond g 𝓜)
    (hη : Fintype.card η ≤ g) : BddDegA (8 * (g + 2) ^ 3) (mvPolyAux_387 η 𝓜.dl g) := by
  have h := renameLeSupportCoeff (η := η) 𝓜 constructionAux (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩
end Bounds
/-- 由h.1.trans推出PolyDegreeBound。 -/
private theorem boundedDegree_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    PolyDegreeBound a q)
    (hab : a ≤ b) : PolyDegreeBound b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩
/-- 用归纳法证明幂的上界。 -/
private theorem sqrtLeExp {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, hcastAux⟩, hiterCore⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold arithAux; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (hcastAux y)
  have hitAux : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hself _)
  have h8Aux : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have h6Aux : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ h8Aux
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) h6Aux
    _ ≤ arithAux a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := hcastAux g
    _ ≤ G (G^[8] g) := hmono (hitAux 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hiterCore g
/-- 逐点验证ModelPrimeCond。 -/
theorem hstepCard : IntermediateFieldSubmMatrixData ModelPrimeCond := by
  intro a G G' hstepA γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g constructionAux h𝒞 algebraMapAux_157
  have hN := sqrtLeExp hstepA g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨mvPolyElim 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := boundedDegreeMvPoly_31 𝓜 constructionAux hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((sizedAux_10 constructionAux.2.2.1).sizedRename _).powLePowRightTwoPos_2 (by omega) (by omega) hg
  · refine boundedDegree_7 ?_ hN
    rcases i with i | _ | φ
    · change PolyDegreeBound _ ((𝒞.z f.1 i).elim 0 fun μ => polynomialMvPoly_4 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => by simp
    · exact toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => by simp
  · refine boundedDegree_7 (toNatSumLeSum 𝓜 constructionAux hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : evalAt c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change evalAt c x (mvPolyAux_387 η 𝓜.dl g) = 0
      rw [derivationEq_39, h0, zero_pow (by omega), zero_mul]
    have hW' : evalOver c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (evalDerivationEq c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => evalOver c (fun l => x (.inl l)) Θ (𝓜.el f) /
      evalAt c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change evalOver c x Θ (Polynomial.derivative (mvPolyAux_162 η 𝓜.W)) ≠ 0
    rw [mvPolyAux_162, Polynomial.derivative_map, ← mvPolyAux_162, evalDerivationEq]
    exact h1.ne_zero
  · intro p _ n e c hfam
    obtain ⟨m, A, P, h, hh, hdegAux, setAux_2, hsum⟩ := hfam
    choose R hR hRP using fun i => (setAux_2 i).2
    refine ⟨m, A, R, h, hh, hdegAux, fun i => ⟨(setAux_2 i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
    have hValEqOne : IsUnit (evalAt c' x (mvPolyAux_387 η 𝓜.dl g)) := WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have hIsUnitEq := hValEqOne
    rw [derivationEq_39] at hIsUnitEq
    have hdl : IsUnit (evalAt c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) hIsUnitEq
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) hIsUnitEq
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : Pt p Φ S := fun f => ↑hdl.unit⁻¹ * evalOver c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have hvAux : ∀ f, evalAt c' (fun l => x (.inl l)) 𝓜.dl * v f =
        evalOver c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have hptAux : IsPointWittVectorCond 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (evalDerivationEq c' x Θ 𝓜.W).symm.trans hW, hvAux⟩
    refine ⟨fun i => ev (PFC p) _ v (P i), fun i f => ?_, hsum S _ Θ v hptAux⟩
    change ev (PFC p) _ v (P i) = _
    rw [hRP i f S _ Θ v u hptAux]
    have hAevalEqMultiset : β f = 𝒞.mvPolyAux_81 b D v u f :=
      hValEqOne.mul_left_cancel ((hβ f).trans (evalDerivationEqDerivation_3 c' x u hx Θ v 𝓜 𝒞 h𝒞 algebraMapAux_157 hvAux f))
    have hAlgebraicIndependentGt : ∀ i, Z f i = 𝒞.elimEvalEq 𝓜.inv v u f i := fun i => by
      have h1 : evalAt c' x (mvPolyAux_387 η 𝓜.dl g) * Z f i = evalOver c' x Θ ((mvPolyElim 𝓜 𝒞 b D
          g).z f i) :=
        hZImpl f i
      rw [evalDerivationEqDerivation_4 c' x u hx Θ v 𝓜 𝒞 h𝒞 hvAux f i] at h1
      exact hValEqOne.mul_left_cancel h1
    have hSubsetEq : Z f = 𝒞.elimEvalEq 𝓜.inv v u f := funext hAlgebraicIndependentGt
    rw [hAevalEqMultiset, hSubsetEq]
  · intro F _ c t ϑ v u hP x
    have hdl : evalAt c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have hvAux : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f =
        evalOver c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : evalAt c x (mvPolyAux_387 η 𝓜.dl g) ≠ 0 := by
      rw [derivationEq_39]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (evalDerivationEq c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [evalDerivationEqDerivation_4 c x u hx ϑ v 𝓜 𝒞 h𝒞 hvAux f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [evalDerivationEqDerivation_3 c x u hx ϑ v 𝓜 𝒞 h𝒞 algebraMapAux_157 hvAux f]
      exact mul_div_cancel_left₀ _ hD0
end Arithmetic.V.SubIffFam
end
end
end
