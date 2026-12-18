import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.PrimeResidueTransfer
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ShearFamilies
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc6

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

/- P.M67426 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped NNReal
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits APF.PPM APF.PPM.SideWindows
open Arithmetic.E.LeIffPrimes (srMem lePrimes PrimesResErr)
open APF.Ultralimits.BddDeg (cardLI)
/-- 借助单调性证明所需的ζ'存在。 -/
theorem existsLam_3 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : ResGeo.ExpSr W n η Λ} (h : LamCond_5 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, ResGeo.window η l ⊆ PPM.windowRange p)
    (card : Λ.card * ResGeo.winMass η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, ResGeo.hiEnd η l ≤ lam) :
    ∃ (ζ' : BotCases W n) (ξ : SubmZModCarrier W n),
      PrNeZeroSide η Λ lam ζ' (limNe 𝒥) ∧ FibreTransport ζ' ξ (zetaA η Λ) lam := by
  obtain ⟨ζ', ξ, lam3, cont, opTgt⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨lam3, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((opTgt E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
/-- 由subst推出FibreTransport。 -/
private theorem FibreTransport.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : BotCases W n} {ξ finIdx : SubmZModCarrier W n} (h : FibreTransport ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @finIdx = @ξ) : FibreTransport ζ' finIdx κ lam := by
  subst hζ hξ
  exact h
/-- 逐点验证所需的ζ存在。 -/
theorem primesRes_2 {A : AGG} {d : ArakDeg A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * srMem t < 1 - θ)
    (range : t ^ b ≤ J) (hJA : 2 ≤ J)
    (matNeZero : Arithmetic.Reg.resLog d (fun p _ _ _ 𝒥 => LamCond_5 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, SubmZModCarrier (p := P) (A.res P) n),
      PrimesResErr d b C J t (cardLI θ (srMem t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem t) (cardLI θ (srMem t) (t ^ b)) (lePrimes b t) (ζ' P) (ζ P) ∧
        FibreTransport (ζ' P) (ξ P) (zetaA (srMem t) (cardLI θ (srMem t) (t ^ b))) (lePrimes b t) := by
  set Λ := cardLI θ (srMem t) (t ^ b)
  obtain ⟨hη, existsCongr⟩ := Arithmetic.E.LeIffPrimes.valNonneg19 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := BddDeg.memPosMem h0 h1 hη existsCongr hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matNeZero Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (BddDeg.hlImMem h0 hη existsCongr hL)
  have hlowAux : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have hAddBound_17 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let StepH (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ hComapSubmEq_2 hcont using fun (P : Nat.Primes) (h : StepH P) =>
    existsLam_3 (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowSubset h0 h1 hη existsCongr hlowAux (hAddBound_17.trans h.1)) (cardBd21 h0 h1 hη existsCongr)
      (lam := lePrimes b t) fun l hl => (hmem l hl).2.trans Arithmetic.E.LeIffPrimes.logBd17
  refine ⟨fun P => if h : StepH P then limNe (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : StepH P then ζ' P h else fun _ _ => 0,
    fun P => if h : StepH P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (BddDeg.cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [srMem, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (hComapSubmEq_2 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E
open Arithmetic.E.LeIffPrimes (srMem lePrimes)
/-- 由线性关系推出W.t的上界。 -/
private theorem castNonnegLe {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.containsSpecialLinearLog.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
/-- 由线性关系推出幂的上界。 -/
private theorem powBoundAux_865 {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.containsSpecialLinearLog.hBBd2
  exact (pow_le_pow_right₀ (by linarith [castNonnegLe W]) (by omega)).trans W.containsSpecialLinearLog.hPowLeJ_3
/-- 清分母后证明基数的上界。 -/
private theorem biUnionLePow {n : ℕ} {t J : ℝ} (ht : 0 < t) (hJA : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * BddDeg.idealNeZero J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * BddDeg.idealNeZero J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have hZModEq_12 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hAlgOfSizeEq : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [hAlgOfSizeEq]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (BddDeg.idealNeZero J))
  have extAux_18 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have isCM4 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) hZModEq_12
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * BddDeg.idealNeZero J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 := by linarith
/-- 由多项式不等式推出幂非负。 -/
private theorem powNonneg_12 {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) :
    0 ≤ W.srCard2 ∧ W.srCard2 ≤ ((lePrimes W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBd2
  have hLog12 := castNonnegLe W
  have ht0Aux : 0 ≤ W.t := by linarith
  have ht1Aux : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have hALeL : W.srCard2 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold LeIffPrimes.PairUpper.srCard2
    ring
  rw [hALeL]
  refine ⟨by positivity, ?_⟩
  have hPowEqBy_210 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg ht0Aux 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ ht1Aux (by omega)
  have hPowEqBy_185 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg ht0Aux 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := powBoundAux_865 W (by norm_num)
  exact LeIffPrimes.PairUpper.powBd206 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ ht1Aux hPowEqBy_210
    (pow_nonneg ht0Aux _) hB.hPowLeJ_4 hPowEqBy_185 hc₀ hB.hPowBd14.2.2 LeIffPrimes.logBd17
/-- 分情形证明所需的S存在。 -/
theorem sizesEqSubringMembership (sizesAux_7 : PrimesCardCond_4) (isInt182 : LeIffPrimes.PrimesMonomial6) (sizes6 : LeIffPrimes.Primes3)
    (hZImpl : LeIffPrimes.SrMemSm) (hK : LeIffPrimes.SrMem)
    {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : PrimesPmin d n, PowSqLe S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primeIntervalSet W.J ∧ S.κ' = PPM.zetaA (srMem W.t) W.Λ ∧ S.lam = (lePrimes W.b W.t : ℝ≥0) := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBd2
  have hLog12 := castNonnegLe W
  have ht0Aux : 0 ≤ W.t := by linarith
  have htposA : 0 < W.t := by linarith
  have hIdealEqBy : 0 < W.J := by linarith [hB.hJBound]
  have hJ1 : 1 ≤ W.J := by linarith [hB.hJBound]
  have hPowEqBy_246 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hLog12 4
    have := powBoundAux_865 W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPowEqPowBound_30 : W.t ^ 2 ≤ 2 * W.J := by linarith [powBoundAux_865 W (i := 2) (by norm_num)]
  have hPowEqPowBound_22 : W.t ^ 3 ≤ W.J := powBoundAux_865 W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧
        d.D y ≤ (1 + W.srMem2) * ((j : ℕ) + 1) * LeIffPrimes.zilberHeights W.t W.Λ * z + W.srCard2 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * BddDeg.idealNeZero W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ primeIntervalSet W.J, P ∉ B → ∃ E,
          ZModCond ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := isInt182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isInt182 W j (W.t ^ 2) le_rfl hPowEqPowBound_30
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBAux using hlift
  set suppLeLog : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have hUnivGtGood : (suppLeLog.card : ℝ) ≤ (BddDeg.idealNeZero W.J : ℝ) / 50 + W.J ^ 5 :=
    biUnionLePow htposA hIdealEqBy hPowEqPowBound_22 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := hyBAux z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, hIcoInclusion⟩ := sizesAux_7 W.J hPowEqBy_246 suppLeLog hUnivGtGood
  have hsub : primeIntervalSet W.J \ suppLeLog ⊆ primeIntervalSet W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primeIntervalSet W.J \ suppLeLog
    pmin := ⌈W.J ^ 10⌉₊
    memOfValuationLeOne := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, diffExp⟩ := hIcoInclusion P (hsub hP)
      exact ⟨hceil, diffExp.trans (by linarith [hB.logBd7])⟩
    lam := (lePrimes W.b W.t : ℝ≥0)
    κ := LeIffPrimes.zilberHeights W.t W.Λ
    κ₁ := LeIffPrimes.srMem3 W.t W.Λ
    κ' := PPM.zetaA (srMem W.t) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    eXA := W.srCard3
    ζ := W.ζ
    ζ' := W.ζ'
    lam3 := fun P hP => (hZImpl W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := hZImpl W P (hsub hP)
      exact hunit
    exact := fun P hP => (hZImpl W P (hsub hP)).2.1
    opTgt := fun P hP => by
      obtain ⟨-, -, valuationAlgebraMap_5, -⟩ := hZImpl W P (hsub hP)
      exact valuationAlgebraMap_5
    hLamNonneg := W.srCard4
    cbA := fun P hP => (sizes6 W).1 P (hsub hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg ht0Aux 2) (h𝔖 z hz).1
    naturalAux_4 := W.srMem7
    hL := W.srMem2
    reprAux := W.srCard2
    eL := W.srCard
    realAux_14 := W.J⁻¹ ^ 4
    lift := y
    sizesLift := by
      intro z hz j
      obtain ⟨hfin, hlab, hdegAux, -, valuationAlgebraMap_5⟩ := hyBAux z j (h𝔖 z hz)
      refine ⟨hfin, hlab, hdegAux,
        fun P hP => valuationAlgebraMap_5 P (hsub hP) fun logHt8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHt8⟩⟩
    ratFuncSubmodule := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    TrdegOverCondition := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hIdealEqBy) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      subA := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := hIcoInclusion P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      memOfValuationLeOne := rfl
      c₀ := hB.hPowBd14.2.2
      lam := NNReal.coe_natCast _
      zilberHeights := ?_
      eXA := ?_
      hLamNonneg := ?_
      naturalAux_4 := Nat.floor_le (pow_nonneg ht0Aux _)
      hL := rfl
      reprAux := ?_
      eL := ?_
      realAux_14 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      ratFuncSubmodule := rfl
      TrdegOverCondition := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold LeIffPrimes.PairUpper.srCard3 srMem
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (sizes6 W).2
  · exact powNonneg_12 W
  · unfold LeIffPrimes.PairUpper.srCard
    have hBernoulliEqBernoulli'EqZeroOfOdd : 5 ≤ W.b := by omega
    refine LeIffPrimes.PairUpper.powBd237 W.t _ (W.b - 5) hLog12 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact LeIffPrimes.logBd17
end Arithmetic.AllDegreesForm
end
end

/- P.M46179 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH
/-- 由arithElimInr推出该结论。 -/
theorem arithFilter_2 : HeightTransferSubmCond :=
  transferHeightTransfer_2 arithElimInr arithAux_83
    WinWt.FamA.unfoldFam_2
    WinWt.FamA.unfoldFam_3
    WinWt.FamA.unfoldFam
    WinWt.HtTransferA.transferAux_3
    WinWt.SubmPrimesCond_2.hEHu
    WinWt.EqSelfIffTrueSqrtEqZero.gramKeyUnfold
    WinWt.EqSelfIffTrueSqrtEqZero.keyUnfold_2
    WinWt.ArithInlCondCond_3.arithInlCond_5
    WinWt.SubmSizesCond_2.hCompAux_2
    WinWt.SubmSizesCond.hcardAux_2
    WinWt.DistLeMulMass.liftResDistTriangle_2
    WinWt.DistLeMulMass.liftResDistTriangle
    WinWt.SubmSubgroupEquivCond_6.submEEq
    WinWt.SubmSubgroupEquivCond_6.arithInlCond_6
    WinWt.DistLeMulMass.distTriangle_2
    WinWt.DistLeMulMass.distTriangle_4
    WinWt.DistLeMulMass.distTriangle_3
    WinWt.SubmPrimesCond_3.hBCard_2
    WinWt.SubmCond_34.arithInlCond_9
    WinWt.SubmCond_34.mHy_4
    WinWt.HCompMean.lamMean
    WinWt.HCompMean.hCompHE
    WinWt.UnitSpecIsUnitOfDvdUnit.castAbs
    WinWt.UnitSpecIsUnitOfDvdUnit.castAbs_2
    WinWt.SubmFamCond_2.hyDist
    WinWt.HCompMean.dsimpResEq
    WinWt.SubmFamCond_2.mHy_3
    WinWt.SubmFamCond_2.mAddGt
    WinWt.HCompMean.dsimpDist
    WinWt.SubmPrimesCond_4.arithInlCond_4
    WinWt.SubmMCond.mHy_2
    WinWt.SmH.arithInlCond_8
    WinWt.SmH.arithInlCond_7
/-- 由arithInlCond推出ArithInlCondCond_2。 -/
theorem arithArithFilter : ArithInlCondCond_2 :=
  arithInlCond arithElimInr arithAux_83 arithFilter_2 WinWt.PowSqLe.hclosureHcard WinWt.PowSqLe.arithInlCond_3
end Arithmetic.E.InlH
end

/- P.M17534 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
namespace CardPrimeCond_5
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 逐点验证ev恒等式。 -/
theorem subfieldValues [Fintype ι] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : psIdl (ResGeo.PFC p) fun _ : ι => n) :
    ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (supId (κ := κ) (φ := Unit) (s := s) p n F) = ev (ResGeo.PFC p) (fun _ : ι => n) z F := by
  unfold supId ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [valuesAux, Pt.valBd3, elimTraceEnd_2, elimInrSubgroup, subgroupAux_11]
/-- 化简后证明valuesAux恒等式。 -/
theorem valuesAux_3 [Fintype ι] [Fintype κ] (z : ι → WittField p)
    (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ subgroupAux_10 κ i, valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [elimTraceEnd_2, hl, le_trans hl hij]
    · rfl
  simp only [valuesAux, Pt.valBd3, key]
/-- 由整数约束推出CardAbs.sz的上界。 -/
theorem sizePos (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by
  exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
end CardPrimeCond_5
open CardPrimeCond_5 in
/-- 用反证法证明CardPrimeCond_5。 -/
theorem leIffValLeVal : CardPrimeCond_5 := by
  intro h1 lamAux_79 hloc h2 h9Aux h10Aux ι κ _ _ n s k hι hκ hn0Aux hnk hAddLeL p _ z ρ pl g τ γ x N dp dq hρ
      hp hN hPowBound_4
    hdpCore hMatBd hOneBound_44 elimSym_2 F hF
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p _ τ γ _ z s F hF hNeA
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hAddLeL.le
  have hθ := hAddLeL.pos
  have hCountEq := hAddLeL.count
  have hLeIffValLeVal_2 := oneStrictBound_12 k s hk hsk
  have hPowEqBy_19 : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.exists_ne_zero_ne_one k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (sizePos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set eisensteinSeriesUpperHalfPlane := valuesAux (s := s) (k := k) n z ρ pl with hyv
  have hLeIffValLeVal := h9Aux ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl g τ γ x N elimSym_2 (fun c => (hρ c).1) hp hN hPowBound_4
    i' (fun _ => G) (fun _ => hG)
  have htRank : ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, subfieldValues z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  have hE := lamAux_79 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (.inr (.inl L)) (intermediateFieldAux_2 k s) (sgElim κ n x i')
    (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) htRank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (sm6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldAux_2 k s)) :
      sm6 (IhCases (sgA ι κ Unit s) (elim6 ι s (trEnd ι n s k)))) = submSubgroup_2 κ n L := by
    simp only [submSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Aux h1 hloc h2 ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl x N dp dq hρ hp hN hPowBound_4
    hdpCore hMatBd hOneBound_44 i'
  have hMem_22 : submDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submSubgroup_2 κ n i') ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submSubgroup_2 κ n L) := by
    have hsub : subgroupAux_10 (ι := ι) (φ := Unit) κ i' ⊆ subgroupAux_10 (ι := ι) (φ := Unit) κ L := by
      rw [show subgroupAux_10 (ι := ι) (φ := Unit) κ L = Finset.univ from univMemFilter hs]; exact
          Finset.subset_univ _
    have hc := hloc p (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl i'))) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (subgroupAux_10 (ι := ι) (φ := Unit) κ i') (subgroupAux_10 (ι := ι) (φ := Unit) κ L) (intermediateFieldAux_2 k s * N)
      (fun l hl j _ => by rw [hyv, valuesAux_3 z ρ pl i' L hiL l hl]) hsub
    exact Submodule.comap_mono hc
  have hcomapA := h1 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submSubgroup_2 κ n L) (submSubgroup_2 κ n i') (sgElim κ n x i')
  have hzeroA := hcomapA.2.2.2.2.1 hMem_22
  have htriAux := hcomapA.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (K := ResGeo.PFC p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupAux_11 ι κ Unit n s) hNpos
  have hlowAux : (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) ≤
      (Module.finrank (ResGeo.PFC p) (smDep6 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1
          (intermediateFieldAux_2 k s * N)) : ℝ) /
        Module.finrank (ResGeo.PFC p) (DualCarrier p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have bAux_3 : arithConstantTuple k s (i' : ℕ) / (CardAbs.sz k : ℝ) ≤ arithConstantTuple k s s / (CardAbs.sz k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (sizePos k).le
  linarith
end Arithmetic.ConstTuple.AtomDep.Over
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  DivLeDivOfNonnegLeftHQ modularCard
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
namespace NumberFieldCardCond_5
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明localHeight恒等式。 -/
theorem arithEqLog (a : ℤ) : localHeight (a : 𝓞 F) = intHt a := by
  unfold localHeight intHt
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]
/-- 改写后证明localHeight为零。 -/
theorem valueEqZero_33 : localHeight (0 : 𝓞 F) = 0 := by
  have h := arithEqLog (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, valueEqZero_128]
/-- 改写后证明localHeight的上界。 -/
theorem logBound_133 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    localHeight (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : localHeight (a : 𝓞 F) = intHt (a : ℤ) := by rw [← arithEqLog (F := F), Int.cast_natCast]
  rw [e]; exact logBound_44 k h
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJA : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith
end NumberFieldCardCond_5
open NumberFieldCardCond_5 in
/-- 分情形证明该结论。 -/
theorem cardConstantSizeC : NumberFieldCardCond_5 := by
  intro mulNegOfNegOfPos F _ _ ι κ _ _ n s k c1 c2 c3A ofNatH hAddLeL Q J pl w g τ γ M q y e ρ x hJA hτ hw hyeCore hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Core, hOneDivEq, hL⟩ := valEqZero23 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardAbs.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardAbs.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardAbs.sz k : ℝ) ≤ eCCore k / k := by
    have : 1 / (CardAbs.sz k : ℝ) ≤ 2 / (CardAbs.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardAbs.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := CardAbs.exists_ne_zero_ne_one k; omega)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMCore : ∀ m, 1 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardAbs.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMCore m
    · exact h1
    · exact h1
    · exact htMCore m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBCore (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk : ∀ l, (Q:ℝ) * (localHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeCore l).2
  have hz0Aux : ∀ l : sgA ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * localHeight a ≤ J → (Q:ℝ) * (localHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hNormStrictBound : (Q:ℝ) * localHeight (0 : 𝓞 F) ≤ J := by rw [valueEqZero_33, mul_zero]; exact hJ0Aux
  have hnatCore : ∀ a : ℕ, a ≤ gBCore (Fintype.card ι) n k s → (Q:ℝ) * localHeight (a : 𝓞 F) ≤ J := fun a ha =>
    intermediateFieldBound hAevalGtElim (logBound_133 k ha) hL hOneDivEq hIdealEqPosOfNeZero hJ'
  have hplAux : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyeCore (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJ0Aux
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J ∧
      (Q : ℝ) * (localHeight (elimTraceEnd (s := s) (k := k) n y ρ pl v l) -
        ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hasDerivAtGtAeval hJ0Aux (hyeCore m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨arrEq NNReal.coe_one hJ0Aux (hplAux j) hHQQ_5, htLeRk (pl j)⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hvAux, htRank]; exact ⟨hasDerivAtGtAeval hJ0Aux (hyeCore m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatCore _ (hgp gp m))⟩
    · exact ⟨hz0Aux _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos F ι k _ (gBCore (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatCore _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (hnatCore _ (hgp gp m))⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨
      (subgroupAux_25 κ x i l = 0 ∧ elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact ite_eq_right hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * normFinrank (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J
    obtain ⟨-, hWMemM, hwJ⟩ := hw i i.2
    rw [hQQ_2 i i.2]
    exact ⟨hWMemM, mulBoundAux_16 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩
/-- 化简后证明该结论。 -/
theorem memMapLengthMap : RulesCondSubgroupElimCond := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp
end Arithmetic.ConstTuple.AtomDep.Over
end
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
