import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives7
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations4
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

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

/- P.M46981 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
/-- 要求该结论。 -/
def ArithVariantsCond_15 : Prop := IntermediateFieldSubmMatrixData NumberFieldQuotOfSizeCond
/-- 要求NumberFieldPolyCond。 -/
def LangCond_8 : Prop := IntermediateFieldSubmMatrixData LangCore.NumberFieldPolyCond
/-- 要求MvPolyCardCond_10。 -/
def ArithVariantsCond_6 : Prop := IntermediateFieldSubmMatrixData MvPolyCardCond_10
/-- 要求PolyMvPolyCond_3。 -/
def ArithVariantsCond_14 : Prop := IntermediateFieldSubmMatrixData PolyMvPolyCond_3
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.BddDegA AbcStatement NumberField Height MvPolynomial Module
/-- 以求和定义l1Aux。 -/
private def l1Aux {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|
/-- 改写后证明l1Aux恒等式。 -/
private theorem coeffEq_7 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : l1Aux P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp
/-- 改写后证明和式的上界。 -/
private theorem supportBound {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    l1Aux (P + Q) ≤ l1Aux P + l1Aux Q := by
  classical
  set S := P.support ∪ Q.support
  rw [coeffEq_7 (P + Q) (support_add), coeffEq_7 P Finset.subset_union_left,
    coeffEq_7 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _
/-- 用归纳法证明和式的上界。 -/
private theorem supportBound_2 {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    l1Aux (∑ s ∈ S, f s) ≤ ∑ s ∈ S, l1Aux (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [l1Aux]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (supportBound _ _).trans (by linarith)
/-- 分情形证明l1Aux恒等式。 -/
private theorem monomialEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    l1Aux (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [l1Aux, hc]
  · simp [l1Aux, support_monomial, hc, coeff_monomial]
/-- 改写后证明l1Aux的上界。 -/
private theorem mvPolyBound_15 {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    l1Aux (mvPolyAux_150 D b) ≤ l1Aux b := by
  classical
  refine (supportBound_2 _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, monomialEqNatAbs]
/-- 改写后证明对数高度的上界。 -/
private theorem logHeightBound_7 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (heightBound_2 (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)
/-- 逐点验证对数高度的上界。 -/
private theorem logHeightLeFinrank_5 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : BddDegA g p) (hq : BddDegA g q) (hq0Aux : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => mvPolyAux_150 g (![p, q] j)
  have hb : ∀ j, BddDegA g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (mvPolyHomog_4 fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have hvalAux : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, evalEq_43]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (mvPolyBound_15 g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold l1Aux
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := maxLeFinrank (F := F) h (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have hLogBound_43 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (logHeightBound_7 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff hq0Aux, mul_comm, hx]
  rw [hvalAux] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]
/-- 由整数约束推出arithAux的上界。 -/
private theorem addBound_68 (a b : ℕ) : b ≤ arithAux a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)
/-- 清分母后证明ArithVariantsCond_15。 -/
theorem addBoundIdLeIterateOfIdLe : ArithVariantsCond_15 := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, hq0Aux, hx⟩
  have hidAux : ∀ b, id b ≤ G b := fun b => (addBound_68 a b).trans (hs.1.2 b)
  have hDerivativeEq_2 : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le hidAux 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := logHeightLeFinrank_5 w hp hq hq0Aux hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have hLog3 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hLog3) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right hDerivativeEq_2 (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open AbcStatement NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
namespace NumberFieldPolyCond
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明对数高度为零。 -/
theorem valueEqZero_339 : logHeight (![0, 1, -1] : Fin 3 → F) = 0 := by
  rw [logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_neg,
      logHeight₁_one]
/-- 用外延性验证乘积恒等式。 -/
theorem prodEqPow {M : Type} [CommMonoid M] (a : M) {k g : ℕ} (hk : k ≤ g) :
    ∏ i : Fin g, (if (i : ℕ) < k then a else 1) = a ^ k := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < k then a else 1) g, Finset.prod_ite,
      Finset.prod_const_one,
    mul_one, Finset.prod_const]
  have h : (Finset.range g).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]
/-- 逐点验证对数高度的上界。 -/
theorem logHeightBound_15 {τ ι : Type} [Fintype τ] [Fintype ι] (w : τ → F) (g : ℕ)
    (m : ι → τ →₀ ℕ)
    (hm : ∀ i l, m i l ≤ g) :
    logHeight (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) ≤ g * ∑ l,
        logHeight₁ (w l) := by
  classical
  let x : τ × Fin g → Fin 2 → F := fun a => ![w a.1, 1]
  let f : Option ι → τ × Fin g → Fin 2 :=
    fun o => o.elim (fun _ => 1) fun i a => if (a.2 : ℕ) < m i a.1 then 0 else 1
  have hx : ∀ a, x a ≠ 0 := fun a h => one_ne_zero (congrFun h 1)
  have he : (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) =
      (fun I : τ × Fin g → Fin 2 => ∏ a, x a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [x, f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f, x, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← prodEqPow (w l) (hm i l)]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
  rw [he]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq hx, Fintype.sum_prod_type]
  simp [x, ← logHeight₁_eq_logHeight, Finset.mul_sum]
/-- 逐点验证对数高度的上界。 -/
theorem logHeightLeFinrank_7 {τ : Type} [Fintype τ] (w : τ → F) {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : BddDegA g P) :
    logHeight₁ (aeval w P) ≤ finrank ℚ F * ((g + 1) * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let v : Option (Σ m : P.support, Fin (P.coeff m).natAbs) → F :=
    fun o => o.elim 1 fun i => ∏ l, w l ^ (i.1 : τ →₀ ℕ) l
  let c : Fin 2 × Option (Σ m : P.support, Fin (P.coeff m).natAbs) → Fin 3 := fun mulEq_23 =>
    mulEq_23.2.elim (if mulEq_23.1 = 0 then 0 else 1) fun i => if mulEq_23.1 =
        0 then (if 0 < P.coeff i.1 then 1 else 2) else 0
  let A := (![0, 1, -1] : Fin 3 → F) ∘ c
  have hA : logHeight A ≤ 0 := (logHeight_comp_le _ _).trans (valueEqZero_339 (F := F)).le
  have hdegAux (i : Σ m : P.support, Fin (P.coeff m).natAbs) (l : τ) : (i.1 : τ →₀ ℕ) l ≤ g :=
    ((Finsupp.le_degree l (i.1 : τ →₀ ℕ)).trans (le_totalDegree i.1.2)).trans hP.1
  have hvAux : logHeight v ≤ g * ∑ l, logHeight₁ (w l) := logHeightBound_15 w g _ hdegAux
  have htermA (m : τ →₀ ℕ) (hm : m ∈ P.support) :
      (P.coeff m).natAbs • ((if 0 < P.coeff m then (1 : F) else -1) * ∏ l, w l ^ m l) =
        (P.coeff m : F) * ∏ l, w l ^ m l := by
    rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_natAbs]
    have h0 : P.coeff m ≠ 0 := mem_support_iff.mp hm
    split_ifs with h
    · rw [abs_of_pos h, mul_one]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) h0), Int.cast_neg, neg_mul_neg, mul_one]
  have hsum : aeval w P = ∑ m ∈ P.support, (P.coeff m : F) * ∏ l, w l ^ m l := by
    simp [aeval_def, eval₂_eq']
  have hAv : (fun j => ∑ i, A (j, i) * v i) = ![aeval w P, 1] := by
    funext j
    fin_cases j
    · simp only [Fintype.sum_option, Fintype.sum_sigma, A, c, v, Function.comp_apply]
      simp [hsum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← htermA i i.2]
      split_ifs <;> simp
    · simp [Fintype.sum_option, A, c, v]
  have hcard : Real.log (Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs))) ≤
      (g + 1) * Real.log 2 := by
    have h1 : Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs)) ≤ 2 ^ (g + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort P.support fun m => (P.coeff m).natAbs, pow_succ]
      have := hP.2
      have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      omega
    rw [show ((g : ℝ) + 1) * Real.log 2 =
        Real.log (2 ^ (g + 1)) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast h1)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  rw [logHeight₁_eq_logHeight, ← hAv]
  refine (logHeight_linearMap_apply_le A v).trans ?_
  rw [totalWeight_eq_finrank]
  nlinarith [mul_le_mul_of_nonneg_left hcard hd]
/-- 由整数约束推出幂的上界。 -/
theorem logBd5 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : 2 * (g + 1) ^ 2 + 1 ≤ G' g := by
  have he : 3 ≤ (a + 10) ^ 2 := (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hf (b : ℕ) : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := by
    have := h.1.2 b
    rwa [arithAux] at this
  have hcastAux : (g + 2) ^ 3 ≤ G g :=
    ((Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) he)).trans (hf g)
  have hidAux : id ≤ G := fun b =>
    (Nat.le_add_left b (a + 2)).trans ((Nat.le_self_pow (by positivity) _).trans
        (by simpa [add_assoc, add_comm, add_left_comm] using hf b))
  have hG : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hidAux 8 (G g)
  have hc : 2 * (g + 1) ^ 2 + 1 ≤ (g + 2) ^ 3 := by
    rw [show (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g +
        8 by ring, show (g + 1) ^ 2 = g ^ 2 + 2 * g + 1 by ring]
    omega
  exact hc.trans (hcastAux.trans (hG.trans (h.2 g)))
end NumberFieldPolyCond
open NumberFieldPolyCond in
/-- 清分母后证明LangCond_8。 -/
theorem langCond_3 : LangCond_8 := by
  intro a G G' hstepA g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, hSpanEq⟩ : ∃ p : Polynomial F, p = R.map (aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = aeval w (R.coeff j) := fun j => by
    rw [hSpanEq, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [hSpanEq, Polynomial.eval_map]
    exact hx
  have hdegAux : p.natDegree ≤ g := by
    rw [hSpanEq]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hH : ∑ l, logHeight₁ (w l) = (finrank ℚ F : ℝ) * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ht]
    field_simp
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ =>
      div_nonneg (zero_le_logHeight₁ _) hd.le
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := ∑ l, ht (w l)
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hL1Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set B := d * ((g + 1) * Real.log 2) + g * (d * S)
  have hvalAux : ∀ j, logHeight₁ (p.coeff j) ≤ B := fun j => by
    have h := logHeightLeFinrank_7 w (hR.2 j)
    rw [hH] at h
    rw [hcoeff]
    exact h
  have hquot : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤ 2 * B := fun j => by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    have h2 : logHeight₁ p.leadingCoeff ≤ B := hvalAux p.natDegree
    linarith [hvalAux j]
  have hB : 0 ≤ B := by positivity
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤
      (g + 1) * (2 * B) := by
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), 2 * B := Finset.sum_le_sum fun e _ => hquot e
      _ = (p.natDegree + 1) * (2 * B) := by simp
      _ ≤ (g + 1) * (2 * B) := by
          gcongr
  have oneLeExpExp := Arithmetic.V.BddDegA.leadingCoeffPoly F p x hp hpx
  have hcoAux := Arithmetic.V.BddDegA.ExplicitInequalitiesCore.LangCond.logHeightLeNatDegree p hp
  have hc : (2 * ((g : ℝ) + 1) ^ 2 + 1) ≤ G' g := by exact_mod_cast logBd5 hstepA g
  show logHeight₁ x / d ≤ _
  rw [div_le_iff₀ hd]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have key : (g + 1) * (2 * B) + d * Real.log 2 ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := by
    simp only [B]
    have h1 : (g : ℝ) * S ≤ (g + 1) * S := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL1Aux hd.le, mul_nonneg hd.le hS, mul_nonneg hg hS,
      mul_nonneg (mul_nonneg hd.le hS) hg, mul_nonneg hd.le hL, mul_nonneg (mul_nonneg hd.le hL) hg,
      mul_nonneg (mul_nonneg (mul_nonneg hd.le hL) hg) hg,
          mul_nonneg (mul_nonneg (mul_nonneg hd.le hS) hg) hg]
  calc logHeight₁ x ≤ (g + 1) * (2 * B) + d * Real.log 2 := by linarith
    _ ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := key
    _ ≤ G' g * (1 + S) * d := by gcongr
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond.LiftCond_12
open Fintype (card)
namespace MvPolyCardCond_10
/-- 由整数约束推出大小关系。 -/
theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithAux
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))
/-- 用归纳法证明幂的上界。 -/
theorem bLePow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (addBound_9 hG _)
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_252 (a g : ℕ) : g * (g + g) ≤ arithAux a g := by
  unfold arithAux
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
/-- 改写后证明乘积的上界。 -/
theorem mulBoundAux_105 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h9Aux : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (bLePow h.1 8 g)
  exact (addBound_252 a g).trans ((h.1.2 g).trans (h9Aux.trans (h.2 g)))
end MvPolyCardCond_10
open MvPolyCardCond_10 in
/-- 分情形证明ArithVariantsCond_6。 -/
theorem aevalHspan : ArithVariantsCond_6 := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA aevalElim_16
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hdetAux, hspanA⟩ := CardAbs.MatrixMvPolyCond_2.matrixNeSubm M
  have he := injectiveAux_16 M hdetAux
  obtain ⟨l₀, hl₀⟩ := rangeNotMem M hdetAux aevalElim_16
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    extendSingle e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have hmapAux : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = extendSingle e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [extendSingleEq]
    congr 1
    · funext k
      simp only [Function.comp_apply, hmapAux]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hmapAux]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mulBoundAux_105 hS g)
  have hdetP : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, BddDegA g (N i j)) →
      BddDegA (G' g) N.det := fun N hN =>
    PolyBounds.boundedDegree (by simpa using hsize) (PolyBounds.boundedDegreeCard N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hNeA : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, extendSingle, Pi.add_apply, he.extend_apply, Pi.single_apply, hNeA, ↓reduceIte,
          (add_zero)]
      refine hdetP _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, extendSingle, Pi.add_apply,
          Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact PolyBounds.boundedDegree_5 (hdetP _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact PolyBounds.boundedDegreeMvPoly_3 _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [extendSingle, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact hdetAux
  · have h := extendSingleEqZero M he l₀ hspanA m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
end

/- P.M22686 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.MvPolyPolyRootClsData Arithmetic.V.EffectiveForm.PolyBounds
namespace PolyMvPolyCond_3
variable {σ : Type}
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPoly_4 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
/-- 化简后证明BddDegA。 -/
theorem boundedDegree_58 {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hz : z = 0 ∨ z = 1) :
    BddDegA g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using boundedDegreeMvPoly_3 (σ := σ) g
  · simpa using hP
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeSylvester {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, BddDegA g (f.coeff k))
    (hh : ∀ k, BddDegA g (h.coeff k)) (i j : Fin (m + n)) : BddDegA g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact boundedDegreeMvPoly_3 g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact boundedDegreeMvPoly_3 g
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeCard_3 {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) (i j : τ) :
    BddDegA (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine boundedDegreeCard _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact boundedDegreeMvPoly_2 g
    · exact boundedDegreeMvPoly_3 g
  · exact hM k l
variable {γ ι K : Type} [Field K]
/-- 改写后证明W.natDegree非零。 -/
theorem natDegreeNeZero {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hEvalDerivationEqZero : evalOver c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at hEvalDerivationEqZero
  simp [evalOver] at hEvalDerivationEqZero
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
/-- 用外延性验证evalAt非零。 -/
theorem resultantNeZero {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (hEvalDerivationEqZero : evalOver c t ϑ W = 0) (hminAux : DegreeEvalDerivationCond c t ϑ W)
    (hb : evalOver c t ϑ b ≠ 0) :
    evalAt c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := evalAt c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have hCardEqMulLeMulLeft : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', hvAux]
    rfl
  have aevalEqEvalEval : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have htRank := congrArg (fun p => (p.map s).eval ϑ) aevalEqEvalEval
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hCardEqMulLeMulLeft, eval_add, eval_mul,
      eval_map,
    Polynomial.map_zero, eval_zero] at htRank
  have hEvalEq_28 : W.eval₂ φ ϑ = 0 := hEvalDerivationEqZero
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [hEvalEq_28, zero_mul, zero_add] at htRank
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 htRank).resolve_left hb'
  obtain ⟨a, ha, hasAux⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have hdegAux : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [hasAux]
    exact h1
  have hSingleEqDivisibility : evalOver c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← hCardEqMulLeMulLeft, ← Polynomial.map_map, ha]
    exact hr
  have hHahnSeriesEq : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (hminAux a hdegAux hSingleEqDivisibility k).trans (ZeroMemClass.coe_zero _).symm
  have hOneEq_12 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [hHahnSeriesEq, mul_zero, add_zero] at aevalEqEvalEval
    exact ((hW.map φ').mul_right_eq_zero_iff).1 aevalEqEvalEval
  apply hv0Aux
  have hY0Aux : Y = 0 := Prod.ext (Subtype.ext hHahnSeriesEq) (Subtype.ext hOneEq_12)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, hY0Aux]
  exact LinearEquiv.map_zero B₁.equivFun
/-- 改写后证明所需的p存在。 -/
theorem natDegreeEqResultant {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, BddDegA g (W.coeff k)) (hb : ∀ k, BddDegA g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, BddDegA ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congrArg Subtype.val (LinearMap.congr_fun (sylvesterMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod
      (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, BddDegA ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using boundedDegreeCard_3 _ (boundedDegreeSylvester (m := N) (n := n) hW hb) i j
  have h01Aux : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, BddDegA ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      boundedDegreeMembership_2 Finset.univ _ fun i _ => boundedDegree_58 (hA j i) (h01Aux i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
          (R := MvPolynomial σ ℤ) N n i,
        degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using boundedDegreeMembership_2 Finset.univ _ fun j _ => boundedDegree_58 (hx j) (hz j)
/-- 用归纳法证明幂的上界。 -/
theorem cardLeAnalyticAt {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have hcastAux : (g + 2) ^ 3 ≤ arithAux a g := by
    unfold arithAux
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold arithAux
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have hitAux : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h9Aux : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (hitAux 8)
  exact hcastAux.trans ((h.1.2 g).trans (h9Aux.trans (h.2 g)))
end PolyMvPolyCond_3
open PolyMvPolyCond_3 in
/-- 由多项式不等式推出ArithVariantsCond_14。 -/
theorem hstepNatDegree : ArithVariantsCond_14 := by
  intro a G G' hstepA g K γ ι _ c t ϑ W b hW hTotalDegreeLeG hbg hEvalDerivationEqZero hminAux hb
  have hN := natDegreeNeZero hW hEvalDerivationEqZero
  obtain ⟨p, r, hr, hrc, hidAux⟩ := natDegreeEqResultant hN hTotalDegreeLeG.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := hTotalDegreeLeG.1
    have := hbg.1
    omega
  have toIntegerAux := cardLeAnalyticAt hstepA g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ toIntegerAux
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_, fun k => boundedDegree hsize (hrc k)⟩,
    resultantNeZero hW hEvalDerivationEqZero hminAux hb, ?_⟩
  · refine boundedDegree (le_trans (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using boundedDegreeCard _ (boundedDegreeSylvester (m := W.natDegree)
        (n := b.natDegree) hTotalDegreeLeG.2 hbg.2)
  · have := hTotalDegreeLeG.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (evalAt c t) ϑ) hidAux
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold evalOver at hEvalDerivationEqZero ⊢
    rw [hEvalDerivationEqZero, zero_mul, zero_add] at h
    rw [← h, mul_comm]
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 以求和定义baseChangeToAffine。 -/
def baseChangeToAffine {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)
/-- 以求和定义elimAux_17。 -/
def elimAux_17 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求所需的P存在。 -/
def CharZeroMvPolyCond_21 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, BddDegA g (ρ i)) → AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, BddDegA (G g) P ∧ subst c P ≠ 0 ∧
      aeval (baseChangeToAffine x (x ∘ e)) (subst c P) = 0
/-- 要求所需的V存在。 -/
def CharZeroMvPolyCond_10 : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (baseChangeToAffine x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (elimAux_17 μ x t) V = 0 ∧
    aeval (elimAux_17 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (elimAux_17 μ x t) (pderiv (.inr none) V) =
        -aeval (elimAux_17 μ x t) (pderiv (.inl l) V)
/-- 要求所需的V存在。 -/
def NumberFieldPolyCond_3 : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
      MvPolynomial (Option (Fin s)) F, V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧
        0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0
/-- 要求该结论。 -/
def MonotoneCondCond_3 : Prop := ∀ a G, MonotoneCond a G → CharZeroMvPolyCond_4 a G → CharZeroMvPolyCond_21 a G^[2]
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.PolyBounds
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
namespace CharZeroMvPolyCond_21
/-- 用反证法证明两项为零。 -/
theorem wEqZero_3 {ι K L : Type} [Fintype ι] [Field K] [Field L] (ψ : K →+* L) (T : Finset ι)
    (A : ι → ι → K) (hA : ∀ v : ι → K, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * A i l = 0) → v = 0)
    (w : ι → L) (hT : ∀ l ∈ T, w l = 0) (hw : ∀ i ∉ T, ∑ l, w l * ψ (A i l) = 0) : w = 0 := by
  classical
  have hsum : ∀ {R : Type} [CommRing R] (u c : ι → R), (∀ l ∈ T, u l = 0) →
      ∑ l, u l * c l = ∑ l : {l // l ∉ T}, u l * c l := by
    intro R _ u c hu
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hu l l.2, zero_mul]), zero_add]
  let B : Matrix {l // l ∉ T} {l // l ∉ T} K := fun i l => A i l
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu0
    let v : ι → K := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvAux := hA v hvT fun i hi => by
      rw [hsum v _ hvT]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, B, mul_comm]
    funext l
    have := congrFun hvAux l
    simpa [v, l.2] using this
  have hB' : (B.map ψ).det ≠ 0 := by
    rw [show B.map ψ = ψ.mapMatrix B from rfl, ← RingHom.map_det]
    exact (map_ne_zero ψ).2 hB
  have hu : (fun l : {l // l ∉ T} => w l) = 0 := by
    by_contra hNeA
    refine hB' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNeA, ?_⟩)
    funext i
    have := hw i i.2
    rw [hsum w _ hT] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  funext l
  by_cases hl : l ∈ T
  · exact hT l hl
  · exact congrFun hu ⟨l, hl⟩
/-- 用归纳法证明subst恒等式。 -/
theorem renameEq_6 {π σ τ F : Type} [CommRing F] (p : π → F) (f : σ → τ)
    (P : MvPolynomial (π ⊕ σ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [subst]
  | add P Q hP hQ => simp_all [subst]
  | mul_X P i hP => cases i <;> simp_all [subst]
end CharZeroMvPolyCond_21
open CharZeroMvPolyCond_21 in
/-- 逐点验证MonotoneCondCond_3。 -/
theorem fractionRingMvPoly_2 : MonotoneCondCond_3 := by
  intro a G hG hE g s F K γ ι _ _ _ _ _ _ c e ρ x hι hρ hx
  classical
  let L := FractionRing (MvPolynomial ι K)
  let Φ : MvPolynomial ι K →ₐ[F] L := IsScalarTower.toAlgHom F (MvPolynomial ι K) L
  have hΦ : Function.Injective Φ := IsFractionRing.injective (MvPolynomial ι K) L
  let ψ : K →ₐ[F] L := Φ.comp (IsScalarTower.toAlgHom F K (MvPolynomial ι K))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let E : ι ⊕ Fin s ↪ ι ⊕ ι := Function.Embedding.sumMap (Function.Embedding.refl ι) e
  let T : Finset (ι ⊕ ι) := Finset.univ.map E
  let ρ' : ι ⊕ ι → MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ :=
      Sum.elim 0 fun i => rename (Sum.map id Sum.inr) (ρ i)
  let h : MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := ∑ l, X (Sum.inr (Sum.inl l)) * X (Sum.inr (Sum.inr l))
  let x' : ι ⊕ ι → L := fun y => Φ (Sum.elim X (fun l => C (x l)) y)
  have hcastAux : a + g + 2 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    unfold arithAux
    calc a + g + 2 = (a + g + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
  have hLamBd4 : ∀ i, BddDegA (G g) (ρ' i) := by
    rintro (i | i)
    · exact boundedDegreeMvPoly_3 _
    · exact boundedDegree (by omega) (boundedDegreeRename (hρ i) _)
  have hh : BddDegA (G g) h := by
    refine boundedDegree ?_ (boundedDegreeMembership_2 Finset.univ _ fun l _ =>
        boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegreeMvPoly _))
    rw [Finset.card_univ]
    omega
  have hinl : ∀ l, Sum.inl l ∈ T := fun l => Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inl l))
  have hinr : ∀ i, Sum.inr i ∈ T ↔ i ∈ Finset.univ.map e := by
    intro i
    constructor
    · intro hi
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hi
      rcases y with l | j
      · exact absurd hy (by simp [E])
      · have hj : e j = i := Sum.inr_injective hy
        exact hj ▸ Finset.mem_map_of_mem e (Finset.mem_univ j)
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inr j))
  have hxr : ∀ q : MvPolynomial ι F, aeval (fun l => x' (Sum.inr l)) q = ψ (aeval x q) := by
    intro q
    rw [comp_aeval_apply]
    rfl
  have hx' : AevalPderivCond T (fun i => subst c (ρ' i)) x' := by
    constructor
    · rintro (l | i) hi
      · exact absurd (hinl l) hi
      · simp only [ρ', Sum.elim_inr]
        rw [renameEq_6, aeval_rename]
        change aeval (fun l => x' (Sum.inr l)) _ = 0
        rw [hxr, hx.1 i (fun hm => hi ((hinr i).2 hm)), map_zero]
    · intro v hvT hvAux
      have hw := wEqZero_3 ψ.toRingHom (Finset.univ.map e)
        (fun i l => aeval x (pderiv l (subst c (ρ i)))) hx.2 (fun l => v (Sum.inr l))
        (fun l hl => hvT _ ((hinr l).2 hl)) fun i hi => by
          have := hvAux (Sum.inr i) fun hm => hi ((hinr i).1 hm)
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero
              (fun l _ => by rw [hvT _ (hinl l), zero_mul]),
            zero_add] at this
          rw [← this]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [ρ', Sum.elim_inr]
          rw [renameEq_6, pderiv_rename Sum.inr_injective, aeval_rename]
          change _ = _ * aeval (fun l => x' (Sum.inr l)) _
          rw [hxr]
          rfl
      funext y
      rcases y with l | l
      · exact hvT _ (hinl l)
      · exact congrFun hw l
  obtain ⟨P₀, hP₀, hNeA, hvalAux⟩ := hE (G g) F L γ (ι ⊕ ι) c T ρ' h x' (by simp; omega) hLamBd4 hh hx'
  let σ : T → ι ⊕ Fin s := fun t => (Finset.mem_map.1 t.2).choose
  have hσ : ∀ t : T, E (σ t) = t := fun t => (Finset.mem_map.1 t.2).choose_spec.2
  let φ : Option T → ι ⊕ Option (Fin s) :=
      fun o => o.elim (Sum.inr none) fun t => Sum.map id some (σ t)
  have hφ : Function.Injective φ := by
    rintro (_ | t) (_ | t') hφ
    · rfl
    · rcases onePoint_32 : σ t' with l | j <;> simp [φ, onePoint_32] at hφ
    · rcases onePoint_32 : σ t with l | j <;> simp [φ, onePoint_32] at hφ
    · have : σ t = σ t' := (Sum.map_injective.2 ⟨Function.injective_id, Option.some_injective _⟩) hφ
      have := congrArg E this
      rw [hσ, hσ] at this
      exact congrArg some (Subtype.ext this)
  refine ⟨rename (Sum.map id φ) P₀, boundedDegreeRename hP₀ _, ?_, ?_⟩
  · rw [renameEq_6]
    exact fun h0 => hNeA (rename_injective φ hφ (by rw [h0, map_zero]))
  · rw [renameEq_6, aeval_rename]
    apply hΦ
    rw [map_zero, comp_aeval_apply, ← hvalAux]
    refine congrArg (fun f => aeval f (subst c P₀)) (funext fun o => ?_)
    rcases o with _ | t
    · simp [φ, baseChangeToAffine, subst, h, x', mul_comm]
    · obtain ⟨y, hy⟩ : ∃ y, σ t = y := ⟨_, rfl⟩
      have ht : (t : ι ⊕ ι) = E y := by rw [← hy, hσ]
      simp only [Function.comp_apply, φ, hy, Option.elim]
      rw [ht]
      rcases y with l | j <;> simp [E, baseChangeToAffine, x']
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
end

/- P.M98525 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial
namespace NumberFieldPolyCond_3
/-- 用外延性验证p.natDegree的上界。 -/
theorem natDegreeBound_13 {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (hEvalEqZero_6 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (hEvalEqZero_5 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have hminAux := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact hEvalEqZero_6)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact hEvalEqZero_5)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← hminAux, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this
/-- 改写后证明所需的V存在。 -/
theorem irreducibleEqZero_2 {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩
/-- 化简后证明求值恒等式。 -/
theorem optionEquivLeftEqAeval_4 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key
end NumberFieldPolyCond_3
open NumberFieldPolyCond_3 in
/-- 用反证法证明该结论。 -/
theorem aevalElim_4 : NumberFieldPolyCond_3 := by
  intro s F K _ _ _ W ϑ t hW ht hEvalDerivationEqZero
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, hToRingHom, hDvdOfMulRightDvdEq, locInl⟩ := irreducibleEqZero_2 φ.toRingHom hW hEvalDerivationEqZero
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hToRingHom.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with hVdef
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 hToRingHom
  have hHpdeg : φ V = 0 := by
    rw [hVdef, map_mul]
    exact mul_eq_zero_of_right _ locInl
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have hEvalEqZero_6 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, optionEquivLeftEqAeval_4]; exact hHpdeg
  have hIrreducibleEqMulEquiv : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hEvalEqZero_6
    have hc : p.coeff 0 = 0 := hinj (by simpa using hEvalEqZero_6)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact hIrreducibleEqMulEquiv.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, hHpdeg, hpos, fun b hMinpolyEqBy hEvalEqZero_5 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ hDvdOfMulRightDvdEq
    rw [hVdef, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [hVdef, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := natDegreeBound_13 (aeval t).toRingHom hinj hIrreducibleEqMulEquiv (hpdeg ▸ hpos) hEvalEqZero_6 hb hEvalEqZero_5
    omega
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.TaylorExpansionCore Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.V.CardLeIndep (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 要求所需的K存在。 -/
def NumberFieldMvPolyCond_25 : Prop := CharZeroPointCond →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : Specialization K F), SubmonoidEtaleCoordinatesIsOpenData z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      AevalPderivCond (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)
/-- 要求MvPolyAevalCond_2。 -/
def NumberFieldMvPolyCond_13 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), BddDegA g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    MvPolyAevalCond_2 g ((g + 1) * (1 + ∑ k, ht (c k))) t
/-- 要求所需的Φ存在。 -/
def CharZeroMvPolyCond_30 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → BddDegA g θ →
      PolyDegreeBound g W →
  PolyDegreeBound g B → (∀ l, PolyDegreeBound g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, BddDegA g (num f) ∧ BddDegA g (den f) ∧ evalAt (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    evalAt (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalOver (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) W = 0 →
  DegreeEvalDerivationCond (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) W →
  evalOver (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalOver (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) B * x l =
    evalOver (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : BinGauss γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      IsAdmissible (G^[4] g) 𝓜 (evalEqZero_4 c) ∧ 𝓜.W = W ∧
      IsPointAux 𝓜 (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          AevalCond_2 (evalEqZero_4 c) c'' →
        IsPointAux 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evalAt c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * evalAt c'' (v' ∘ co) (den f) = evalAt c'' (v' ∘ co) (num f)) ∧
          ∀ h, evalAt (algebraMap F K ∘ c) x h = 0 → evalAt c'' (v' ∘ co) h = 0
/-- 要求该结论。 -/
def MonotoneCondCond_2 : Prop := CharZeroIntermediateFieldCond_8 → MvPolyPolyCond → ∀ a G, MonotoneCond a G →
    PolyMvPolyCond_3 G → CharZeroMvPolyCond_30 G
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial Matrix Arithmetic.V Arithmetic.V.EffectiveForm
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.V.CardLeIndep (SubmonoidEtaleCoordinatesIsOpenData)
namespace PrimeWittVectorCond
/-- 逐点定义matrixDependent。 -/
def matrixDependent {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))
/-- 改写后证明和式恒等式。 -/
theorem sumEq_39 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (hvAux : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [hvAux l l.2, zero_mul]),
    zero_add]
/-- 用反证法证明AevalPderivCond的等价刻画。 -/
theorem aevalIff_34 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    AevalPderivCond T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (matrixDependent T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (matrixDependent T ρ x *ᵥ fun l => v l) i := by
    intro v hvAux i
    rw [sumEq_39 T v _ hvAux]
    simp only [matrixDependent, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h hdetAux => ?_, fun hdetAux v hvAux hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAux
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have hvAux : v = 0 := h v hvT fun i hi => by rw [key v hvT ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun hvAux j)
  · have hw : (matrixDependent T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v hvAux i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra hNeA
      exact hdetAux (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNeA, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact hvAux l hl
    · exact congrFun hw0 ⟨l, hl⟩
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp
/-- 用归纳法证明subst恒等式。 -/
theorem algebraMapEqMvPoly {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp
/-- 改写后证明属于z.A。 -/
theorem mvPolyEq_16 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : Specialization K F) (x : ι → F)
    (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have hvalAux : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [Specialization.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← hvalAux]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← hvalAux]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, hvalAux, e2]
  exact ⟨(ev P).2, rfl⟩
/-- 组合各分量定义pointAux_4。 -/
def pointAux_4 (F : Type) [Field F] : Specialization F F := ⟨⊤, (⊤ : Subring F).subtype⟩
/-- 由定义得pointAux_4恒等式。 -/
theorem pointEqF {F : Type} [Field F] (f : F) : (pointAux_4 F).val f = f := by
  unfold Specialization.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim
/-- 化简后证明Subfield.closure恒等式。 -/
theorem subfieldEqTop_2 (F : Type) [Field F] : Subfield.closure ((pointAux_4 F).A : Set F) = ⊤ := by
  simp [pointAux_4]
/-- 用外延性验证AevalPderivCond。 -/
theorem algebraMapGt_3 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : Specialization K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hzeroA : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : AevalPderivCond T (fun i => subst c (ρ i)) x) :
    AevalPderivCond T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [aevalIff_34] at hx ⊢
  refine ⟨fun i hi => by rw [aevalEq_15]; exact hzeroA i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : matrixDependent T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q, algebraMapEqMvPoly, pderiv_map, aeval_map_algebraMap]
  have hJA : matrixDependent T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [hJA, ← AlgHom.map_det, ← (mvPolyEq_16 z x x' hc hx' Q.det).2, h]
  simp only [Specialization.val, zero_mem, dite_true]
  exact z.φ.map_zero
end PrimeWittVectorCond
/-- 逐点验证该结论。 -/
theorem hliftHcomp : NumberFieldMvPolyCond_25 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (PrimeWittVectorCond.pointAux_4 F).val ∘ c = c :=
      funext fun k => PrimeWittVectorCond.pointEqF (c k)
  obtain ⟨K, kappa3Core, hHconstHcoord, x', z, hloc, hconst, hcoord, hzeroA, hind, -⟩ :=
    hlift F F γ ι (PrimeWittVectorCond.pointAux_4 F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (PrimeWittVectorCond.subfieldEqTop_2 F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [PrimeWittVectorCond.pointEqF] using hconst f (Subring.mem_top _)
  have hetale := PrimeWittVectorCond.algebraMapGt_3 z c ρ x x' hconst' hcoord hzeroA hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have linearIndependentAux_55 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have hfunCore : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [hfunCore] at linearIndependentAux_55
  exact ⟨K, kappa3Core, hHconstHcoord, x', z, hloc, hconst', hcoord, hetale, linearIndependentAux_55⟩
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
end

/- P.M11772 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.PolyBounds Arithmetic.V.SubIffFam Arithmetic.V.TaylorExpansionCore
  Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
namespace DegreeDerivativeLtTotalDegreeLeOf
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEqAeval_3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl
/-- 用归纳法证明evalOver恒等式。 -/
theorem evalDerivationEqAeval_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    evalOver c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [evalOver, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [evalAt]
  | add p q hp hq => simp [evalOver, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalOver, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, derivationEqAeval_3]
/-- 整理多项式得求值恒等式。 -/
theorem aevalEqAlgebraMap_3 {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring
/-- 以求和定义mvPolyAux_431。 -/
def mvPolyAux_431 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)
/-- 由整数约束推出求值恒等式。 -/
theorem aevalEq_216 {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (mvPolyAux_431 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [mvPolyAux_431, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aevalEqAlgebraMap_3 (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]
/-- 逐步推得BddDegA。 -/
theorem boundedDegreeHomogeneousComponent {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : BddDegA g Q)
    (k : ℕ) :
    BddDegA g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegreeMvPoly_41 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : BddDegA g Q) :
    BddDegA (3 * g + 1) (mvPolyAux_431 Q g) := by
  have h := boundedDegreeMembership_2 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => boundedDegree (by omega)
      (boundedDegree_3 (boundedDegree_4 (boundedDegreeMvPoly none) (g - k))
          (boundedDegreeRename (boundedDegreeHomogeneousComponent hQ k) some))
  rw [Finset.card_range] at h
  exact boundedDegree (by omega) h
/-- 用外延性验证evalAt为零。 -/
theorem derivationEqZero {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : AevalCond_2 (evalEqZero_4 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evalAt (algebraMap F K ∘ c) t f = 0) : evalAt c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      evalAt a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (evalAt a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [evalAt, ψ]
      · cases i <;> simp [evalAt, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have hmapAux : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have hMvPolyEq_32 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) hmapAux
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) hMvPolyEq_32
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this
/-- 改写后证明求值恒等式。 -/
theorem aevalEqEvalDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = evalOver c x Θ p := by
  rw [← evalDerivationEqAeval_2, AlgEquiv.apply_symm_apply]
/-- 改写后证明求值恒等式。 -/
theorem aevalEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        evalAt c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl
/-- 由rwa推出BddDegA。 -/
theorem boundedDegreeOptionEquivLeft_3 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : PolyDegreeBound N p) :
    BddDegA (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  boundedDegree_16 (by rwa [AlgEquiv.apply_symm_apply])
/-- 分情形证明PolyDegreeBound。 -/
theorem polynomialDerivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : PolyDegreeBound g W) :
    PolyDegreeBound (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact boundedDegreeMvPoly_3 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact boundedDegree_3 (hW.2 (k + 1)) (boundedDegreeMvPoly_4
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
/-- 改写后证明evalOver非零。 -/
theorem evalDerivationNeZero {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (maximalIdealValuation_2 : W.Monic) (hW : evalOver c x ϑ W = 0)
    (hminAux : DegreeEvalDerivationCond c x ϑ W) : evalOver c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [maximalIdealValuation_2.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [evalOver] at hW
  have := hminAux _ (Polynomial.degree_derivative_lt maximalIdealValuation_2.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      maximalIdealValuation_2.coeff_natDegree] at this
  simp [evalAt] at this
  exact_mod_cast this
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ arithAux a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith
/-- 改写后证明所需的D存在。 -/
theorem mvPolyDistinct_2 {G : ℕ → ℕ} (inverse : PolyMvPolyCond_3 G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (maximalIdealValuation_2 : W.Monic)
    (hW : PolyDegreeBound N W)
    (hEvalDerivationEqZero : evalOver c t ϑ W = 0) (hminAux : DegreeEvalDerivationCond c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : BddDegA N b₁) (h₂ : BddDegA N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), BddDegA (G N) D ∧
      BddDegA (2 * G N + 1 + N) P ∧ evalAt c t D ≠ 0 ∧
      evalAt c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', hq0Aux, hqe⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) maximalIdealValuation_2 hW
    (optionEquivLeftAux h₂) hEvalDerivationEqZero hminAux (by rwa [evalDerivationEqAeval_2])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hb') h₁, hq0Aux, ?_⟩
  rw [map_mul, aevalEqEvalDerivation, hqe, evalDerivationEqAeval_2, mul_assoc, hy]
/-- 逐点定义mvPolyAux_80。 -/
def mvPolyAux_80 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))
/-- 逐点验证BddDegA等条件同时成立。 -/
theorem boundedDegreeEqEvalDerivation {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : PolyDegreeBound g B) (hA : ∀ l, PolyDegreeBound g (A l))
    (hBA : ∀ l, evalOver c t ϑ B * x l = evalOver c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : BddDegA g Q) :
    BddDegA (10 * (g + 1) ^ 2) (aeval (mvPolyAux_80 B A) (mvPolyAux_431 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (mvPolyAux_80 B A) (mvPolyAux_431 Q g)) =
        evalOver c t ϑ B ^ g * evalAt c x Q := by
  constructor
  · refine boundedDegree ?_ (aevalLeSupportCoeff (boundedDegreeMvPoly_41 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact boundedDegree (by omega) (boundedDegreeOptionEquivLeft_3 hB)
    · exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hB) (boundedDegreeMvPoly _))
    · exact boundedDegree (by omega) (boundedDegreeOptionEquivLeft_3 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (mvPolyAux_80 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (evalOver c t ϑ B) fun i =>
            evalOver c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aevalEqEvalDerivation c t ϑ B
      · simp only [mvPolyAux_80, Option.elim_some, Sum.elim_inl, map_mul, aevalEqEvalDerivation,
            aeval_X]
      · simp only [mvPolyAux_80, Option.elim_some, Sum.elim_inr, aevalEqEvalDerivation, hBA]
    rw [this, aevalEq_216 hQ.1, derivationEqAeval_3]
/-- 改写后证明求值恒等式。 -/
theorem derivationEq_30 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (elimAux_21 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = evalAt c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl
/-- 用外延性验证求值恒等式。 -/
theorem toRingHomEqEvalDerivation {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (elimAux_21 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      evalOver c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalOver]
  congr 1
  · ext q
    · simp [evalAt]
    · exact derivationEq_30 c x Θ v (X _)
  · simp [elimAux_21]
/-- 逐点验证求值恒等式。 -/
theorem aevalEqDerivation_3 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (elimAux_21 c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      evalAt c (v ∘ co) p := by
  rw [aeval_rename, derivationEqAeval_3]
  congr 2
  funext i
  rcases i with j | l <;> rfl
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLePow_17 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLePow_24 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith
end DegreeDerivativeLtTotalDegreeLeOf
open DegreeDerivativeLtTotalDegreeLeOf in
/-- 分情形证明MonotoneCondCond_2。 -/
theorem coverInverse : MonotoneCondCond_2 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      maximalIdealValuation_2 hind hx0
    hnd hEvalDerivationEqZero hminAux hHrest hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := evalAt c' x θ with hValuePos_4
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, hk0Aux, hNatAbs_2, hk2Aux⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := evalDerivationNeZero c' t ϑ maximalIdealValuation_2 hEvalDerivationEqZero hminAux
  let N₁ := 10 * (g + 1) ^ 2
  let ArithSubmMatrixCond : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, BddDegA N₁ b₁ ∧
      BddDegA N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have honeA : ∀ N, BddDegA N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using boundedDegreeMvPoly_4 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, BddDegA N₁ p → ArithSubmMatrixCond (ev p) := fun p hp => ⟨p, 1, hp, honeA N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = evalOver c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aevalEqEvalDerivation c' t ϑ B)
  have hLogEqBy_3 : BddDegA N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (boundedDegree_4 (boundedDegreeOptionEquivLeft_3 hB) g)
  have aevalEqEvalEval : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, BddDegA g Q → ∃ b, BddDegA N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * evalAt c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := boundedDegreeEqEvalDerivation c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have filter54 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ hHrest
  have hDerivationEq_2 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, BddDegA g Q → ArithSubmMatrixCond (evalAt c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := aevalEqEvalEval Q hQ
    exact ⟨b, _, hb, hLogEqBy_3, filter54, hbe.symm⟩
  have hinv : ∀ y, ArithSubmMatrixCond y → y ≠ 0 → ArithSubmMatrixCond y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let intermediateFieldAux_8 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have elimAux_170 : evalAt c' x intermediateFieldAux_8 = ∏ i, t i := by simp [intermediateFieldAux_8, evalAt]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => evalAt c' x (num f) / evalAt c' x (den f)) ∪
    Finset.univ.image fun f => evalAt c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), evalOver c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ ArithSubmMatrixCond y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (boundedDegreeOptionEquivLeft_3 (hA l)),
        boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (boundedDegreeOptionEquivLeft_3 hB), ?_, ?_⟩
      · exact (aevalEqEvalDerivation c' t ϑ B).trans_ne hHrest
      · exact (congrArg (· * x l) (aevalEqEvalDerivation c' t ϑ B)).trans
          ((hBA l).trans (aevalEqEvalDerivation c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, hn0Aux, hd0Aux⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := aevalEqEvalEval _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := aevalEqEvalEval _ hd
      refine ⟨div_ne_zero hn0Aux hd0Aux, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero filter54 hd0Aux, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, hDerivationEq_2 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← elimAux_170]
      exact hDerivationEq_2 intermediateFieldAux_8 (boundedDegree (by simp; omega)
          (boundedDegreeMembership_3 Finset.univ _ fun i _ => boundedDegreeMvPoly _))
    · refine ⟨hNatAbs_2, ?_⟩
      have := hconst (X none + C k) (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (boundedDegree_6 (boundedDegreeMvPoly none) (boundedDegreeMvPoly_4 (by simpa using hk2Aux))))
      simpa [ev] using this
    · refine ⟨hk0Aux, ?_⟩
      have := hconst (C k) (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (boundedDegreeMvPoly_4 (g := 1) (by simpa using hk2Aux)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (boundedDegreeOptionEquivLeft_3 (polynomialDerivative hW)))
      rwa [aevalEqEvalDerivation] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ ArithSubmMatrixCond y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have hMemUnionLeftEq_5 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have cardAux_138 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have hWDvdN : PolyDegreeBound N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      BddDegA N₂ D ∧ BddDegA N₂ P ∧ evalAt c' t D ≠ 0 ∧ evalAt c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, poly117⟩ := mvPolyDistinct_2 inverse c' t ϑ maximalIdealValuation_2 hWDvdN hEvalDerivationEqZero hminAux h₁
        h₂ h0 hy
    exact ⟨D, P, boundedDegree (by omega) hD, hP, hD0, poly117⟩
  choose D P hD hP hD0 poly117 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have hValueNeZero_26 : evalAt c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {evalAt c' t dl, (evalAt c' t dl)⁻¹}
  have hcasesAux : ∀ y ∈ F, y ∈ F₀ ∨ y = evalAt c' t dl ∨ y = (evalAt c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have hMemUnionLeftEq_2 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases hcasesAux y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact hValueNeZero_26
    · exact inv_ne_zero hValueNeZero_26
  have hContinuousOnEqBy : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases hcasesAux y hy with h | rfl | rfl
    · exact hMemUnionLeftEq_2 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := evalAt c' t dl) (b := (evalAt c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have hOneEq_13 : ∀ f : {y // y ∈ F}, ∃ p, BddDegA N₃ p ∧ evalAt c' t dl * f.1 = ev p := by
    intro f
    rcases hcasesAux f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), boundedDegree ?_
        (boundedDegree_3 (hP _) (boundedDegreeRename (boundedDegreeMembership_3 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← poly117, aevalEqDerivation, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), boundedDegree ?_ (boundedDegreeRename (boundedDegree_3
        (boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f')
            (boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aevalEqDerivation, h, map_mul]
    · refine ⟨1, honeA N₃, ?_⟩
      rw [h, mul_inv_cancel₀ hValueNeZero_26, map_one]
  choose cAux_6 cAux_7 hOneEq_13 using hOneEq_13
  have subalgebraCondGt_2 : ∀ y ∈ F₁, y ∈ F := fun y hy => hMemUnionLeftEq_2 _ (hMemUnionLeftEq_5 _ hy)
  have hCAux_6 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => hContinuousOnEqBy _ (subalgebraCondGt_2 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨evalAt c' x (num f) / evalAt c' x (den f), subalgebraCondGt_2 _ (by simp [F₁])⟩
  let fderivEq_6 : Ψ → Φ := fun f => ⟨(evalAt c' x (den f))⁻¹, hCAux_6 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let mulBd : Φ := ⟨ϑ + k, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let constantCoeffEqAdd : Φ := ⟨(evalAt c' t dl)⁻¹, by simp [F]⟩
  let starEq_2 : Φ := ⟨(evalOver c' t ϑ (Polynomial.derivative W))⁻¹, hCAux_6 (by simp [F₁])⟩
  let 𝓜 : BinGauss γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (cAux_6 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, hContinuousOnEqBy f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      primrecGtUnpair2 := fun _ => pt
      monic := ⟨maximalIdealValuation_2, fun _ => Polynomial.monic_one⟩
      finrankBound_2 := fun _ => Nat.zero_le _
      finiteDimensionalLePow := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, evalAt c' t 𝓜.dl * f.1 = evalOver c' t ϑ (𝓜.el f) := fun f =>
    (hOneEq_13 f).trans (evalDerivationEqAeval_2 c' t ϑ (cAux_6 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCond_2 (evalEqZero_4 c) c'' → IsUnit (evalAt c'' T 𝓜.dl) → evalOver c'' T Θ 𝓜.W = 0 →
      (∀ f, evalAt c'' T 𝓜.dl * v' f = evalOver c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (elimAux_21 c' t ϑ Subtype.val) H = 0 →
        aeval (elimAux_21 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' maximalIdealValuation_2 hminAux hEvalDerivationEqZero hgen
      (fun f hf => derivationEqZero c t hind c'' T hc hf) hu hΘ hvAux H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let sm6 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hcoord : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCond_2 (evalEqZero_4 c) c'' → IsUnit (evalAt c'' T 𝓜.dl) → evalOver c'' T Θ 𝓜.W = 0 →
      (∀ f, evalAt c'' T 𝓜.dl * v' f = evalOver c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux i
    have h := spec S c'' T Θ v' hc hu hΘ hvAux
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [elimAux_21, co, t])
    simpa [elimAux_21, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCond_2 (evalEqZero_4 c) c'' → IsUnit (evalAt c'' T 𝓜.dl) → evalOver c'' T Θ 𝓜.W = 0 →
      (∀ f, evalAt c'' T 𝓜.dl * v' f = evalOver c'' T Θ (𝓜.el f)) →
      v' starEq_2 * evalOver c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux
    have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some starEq_2)) * sm6 - 1) (by
      rw [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X, sub_eq_zero] at h
  have theoremProved : AevalCondIsUnitCond 𝓜 (evalEqZero_4 c) := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ hvAux), fun f => ?_,
      hcoord S c'' T Θ v' hc hu hΘ hvAux, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [elimAux_21, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [elimAux_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [elimAux_21, pt])
      simpa [elimAux_21, sub_eq_zero] using h
  have complete : AevalCondIsUnitCond_2 𝓜 (evalEqZero_4 c) := by
    refine ⟨mulBd, sa', constantCoeffEqAdd, starEq_2, fun S _ c'' T Θ v' hc hu hΘ hvAux =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ hvAux⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux
          (X (Sum.inr (some mulBd)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [elimAux_21, mulBd, sa'])
      simpa [elimAux_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some constantCoeffEqAdd)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, derivationEq_30, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hValueNeZero_26))
      rwa [map_sub, map_mul, map_one, derivationEq_30, aeval_X, sub_eq_zero] at h
  have hPowEqMatrix := powBoundAux_50 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := hPowEqMatrix b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hPowEqMatrix g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have ltTransPolyEqLt : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have hlinAux : 6 * g + 11 ≤ G^[4] g :=
    le_trans (addLePow_17 g) ((hPowEqMatrix g).trans (h12.trans (h23.trans ltTransPolyEqLt)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := addLePow_24 _
    exact e1.trans (e2.trans ((hPowEqMatrix _).trans ltTransPolyEqLt))
  have bounded : CardBoundedDegreeCond (G^[4] g) 𝓜 := by
    refine ⟨?_, boundedDegree ((?_ : _ ≤ N₃).trans hN₃) (boundedDegreeMembership_3 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => boundedDegree (by omega) (hW.2 j)⟩,
      fun f => optionEquivLeftAux (boundedDegree hN₃ (cAux_7 f)), fun _ => boundedDegreeMvPoly_3 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨theoremProved, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 hValueNeZero_26, hEvalDerivationEqZero, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, hvAux⟩
  refine ⟨funext (hcoord S c'' T Θ v' hc hu hΘ hvAux), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some (fderivEq_6 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ hvAux
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ hvAux (rename ρ h)
        (by rw [aevalEqDerivation_3]; exact hh)
    rwa [aevalEqDerivation_3] at h'
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
end

/- P.M68549 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.CompEqZeroIffSumAlgEquivXInl
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.PolyBounds
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
/-- 逐点定义mvPolyAux_211。 -/
def mvPolyAux_211 {τ σ F : Type} [CommRing F] (w : τ → F) :
    MvPolynomial (τ ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F :=
  aeval (Sum.elim (fun k => C (w k)) X)
/-- 由定义得subst恒等式。 -/
theorem mvPolyEq_64 {τ σ F : Type} [CommRing F] (w : τ → F) (R : MvPolynomial (τ ⊕ σ) ℤ) :
    subst w R = mvPolyAux_211 w R := rfl
/-- 以求和定义specIdentity。 -/
def specIdentity {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    MvPolynomial (τ ⊕ σ) ℤ :=
  ∑ α : Q.support, X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) 1
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_236 {τ σ F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    (Q : MvPolynomial σ F)
    (p : Q.support → τ) (φ : τ ⊕ σ → S) (hφ : ∀ α, φ (Sum.inl (p α)) = algebraMap F S (Q.coeff α)) :
    aeval φ (specIdentity Q p) = aeval (φ ∘ Sum.inr) Q := by
  classical
  conv_rhs => rw [Q.as_sum]
  rw [specIdentity, map_sum, map_sum, ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, hφ, aeval_monomial, aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp
/-- 改写后证明mvPolyAux_211恒等式。 -/
theorem mvPolyEqQ {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ)
    (w : τ → F)
    (hw : ∀ α, w (p α) = Q.coeff α) : mvPolyAux_211 w (specIdentity Q p) = Q := by
  have h := aevalEq_236 (S := MvPolynomial σ F) Q p (Sum.elim (fun k => C (w k)) X)
    (fun α => by simp [hw, MvPolynomial.algebraMap_eq])
  simp only [Function.comp_def, Sum.elim_inr, aeval_X_left_apply] at h
  rw [mvPolyAux_211]
  convert h using 3 <;> exact Subsingleton.elim _ _
/-- 改写后证明BddDegA。 -/
theorem specEqBound {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    BddDegA (Q.totalDegree + 1 + Q.support.card) (specIdentity Q p) := by
  classical
  have hm : ∀ α : Q.support, BddDegA Q.totalDegree
      (monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ) : MvPolynomial (τ ⊕ σ) ℤ) := by
    intro α
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact le_totalDegree α.2
    · change supportCoeff _ ≤ _
      rw [supportCoeffLeNatAbs]
      simpa using Nat.one_le_two_pow
  have h := boundedDegreeMembership_2 (σ := τ ⊕ σ) (g := 1 + Q.totalDegree) Finset.univ
    (fun α : Q.support => X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ))
        (1 : ℤ))
    (fun α _ => boundedDegree_3 (boundedDegreeMvPoly _) (hm α))
  simpa [specIdentity, Finset.card_univ, Fintype.card_coe, add_comm] using h
/-- 化简后证明系数恒等式。 -/
theorem mvPolyEqAeval_9 {π σ F : Type} [CommRing F] (w : π → F) (R : MvPolynomial (π ⊕ σ) ℤ)
    (β : σ →₀ ℕ) :
    (mvPolyAux_211 w R).coeff β = aeval w ((sumAlgEquiv ℤ σ π (rename Sum.swap R)).coeff β) := by
  have h : (mvPolyAux_211 w : MvPolynomial (π ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F).toRingHom =
      (map (aeval w).toRingHom).comp ((sumAlgEquiv ℤ σ π).toRingHom.comp
          (rename Sum.swap).toRingHom) := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | i <;> simp [mvPolyAux_211, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  have := congrArg (fun f => (f R).coeff β) h
  simpa [coeff_map] using this
/-- 用归纳法证明求值恒等式。 -/
theorem pderivEqPoly {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (f : σ → MvPolynomial σ' A) (i : σ) (i' : σ')
    (hf : ∀ j, pderiv i' (f j) = if j = i then 1 else 0)
    (P : MvPolynomial σ R) : pderiv i' (aeval f P) = aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp [mul_comm]
/-- 改写后证明求值的上界。 -/
theorem polynomialLeNatDegree {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ → MvPolynomial σ' A) (hf : ∀ j, (f j).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hα
/-- 用外延性验证基数的上界。 -/
theorem supportLeTotalDegree_2 {σ F : Type} [Fintype σ] [CommRing F] (Q : MvPolynomial σ F) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have h : Fintype.card Q.support ≤ Fintype.card (σ → Fin (Q.totalDegree + 1)) :=
    Fintype.card_le_of_injective (fun α i => ⟨(α : σ →₀ ℕ) i,
      Nat.lt_succ_of_le ((monomial_le_degreeOf i α.2).trans (degreeOf_le_totalDegree Q i))⟩)
      (fun α β h => Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i))
  simpa [Fintype.card_fun, Fintype.card_fin] using h
/-- 逐点定义aevalEq_20。 -/
def aevalEq_20 {τ : Type} {s : ℕ} (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ (τ ⊕ Fin s) (rename (Sum.elim (fun k => some (Sum.inl k))
      (Option.map Sum.inr)) R)
/-- 由hR推出PolyDegreeBound。 -/
theorem aevalEq_99 {τ : Type} {s g : ℕ} {R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ}
    (hR : BddDegA g R) :
    PolyDegreeBound g (aevalEq_20 R) :=
  optionEquivLeftAux (boundedDegreeRename hR _)
/-- 化简后证明aevalEq_20恒等式。 -/
theorem aevalEqEqOptionEquivLeft {τ F : Type} [CommRing F] {s : ℕ} (w : τ → F)
    (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    (aevalEq_20 R).map (mvPolyAux_211 w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial
        (Fin s) F).toRingHom =
      optionEquivLeft F (Fin s) (mvPolyAux_211 w R) := by
  have h : (Polynomial.mapRingHom (mvPolyAux_211 w :
      MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom).comp
      ((optionEquivLeft ℤ (τ ⊕ Fin s)).toRingHom.comp (rename (Sum.elim (fun k => some (Sum.inl k))
        (Option.map Sum.inr))).toRingHom) =
      (optionEquivLeft F (Fin s)).toRingHom.comp (mvPolyAux_211 w).toRingHom := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | (_ | i) <;> simp [mvPolyAux_211, optionEquivLeft_X_none, optionEquivLeft_X_some,
        optionEquivLeft_C]
  exact RingHom.congr_fun h R
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.CompEqZeroIffSumAlgEquivXInl
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.CompEqZeroIffSumAlgEquivXInl
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.PolyBounds Arithmetic.V.MvPolyPolyRootClsData
/-- 化简后证明evalAt恒等式。 -/
theorem algebraMapEqAeval_4 {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K) :
    evalAt (algebraMap F K ∘ c') t = (aeval t).toRingHom.comp
      (mvPolyAux_211 c' : MvPolynomial (γ' ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom :=
  ringHom_ext (fun r => by simp [evalAt])
      (fun i => by rcases i with k | i <;> simp [evalAt, mvPolyAux_211])
/-- 化简后证明求值恒等式。 -/
theorem optionEquivLeftEqAeval_4 {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}
    (t : Fin s → K) (y : K)
    (Q : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) Q).eval₂ (aeval t).toRingHom y =
        aeval (fun o : Option (Fin s) => o.elim y t) Q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp
      (optionEquivLeft F (Fin s)).toRingHom =
      (aeval (fun o : Option (Fin s) => o.elim y t)).toRingHom :=
    ringHom_ext (fun r => by simp [optionEquivLeft_C])
      (fun i => by rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some])
  exact RingHom.congr_fun h Q
/-- 以求和定义evalIff。 -/
def evalIff {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (q.coeff k * ℓ ^ (D - k)) * Polynomial.X ^ k
/-- 改写后证明系数恒等式。 -/
theorem aevalEqHomogeneousComponent {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) (k : ℕ) :
    (evalIff ℓ D q).coeff k = if k ≤ D then q.coeff k * ℓ ^ (D - k) else 0 := by
  rw [evalIff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
/-- 由hk推出evalIff的上界。 -/
theorem evalIffLeD {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) :
    (evalIff ℓ D q).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
/-- 整理多项式得乘积恒等式。 -/
theorem evalIffEqRange {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ℓ : R) (D : ℕ)
    (q : Polynomial R)
    (y : S) : (evalIff ℓ D q).eval₂ f (f ℓ * y) = f ℓ ^ D * ∑ k ∈ Finset.range (D + 1),
        f (q.coeff k) * y ^ k := by
  rw [evalIff, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    ← pow_sub_mul_pow (f ℓ) hk]
  ring
/-- 由线性关系推出PolyDegreeBound。 -/
theorem evalIff_15 {σ : Type} {m D : ℕ} {ℓ : MvPolynomial σ ℤ}
    {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolyDegreeBound m q) (hℓ : BddDegA m ℓ) : PolyDegreeBound (D + m + D * m) (evalIff ℓ D q) := by
  refine ⟨(evalIffLeD ℓ D q).trans (by omega), fun k => ?_⟩
  rw [aevalEqHomogeneousComponent]
  split_ifs with hk
  · refine boundedDegree ?_ (boundedDegree_3 (hq.2 k) (boundedDegree_4 hℓ (D - k)))
    have := Nat.mul_le_mul_right m (Nat.sub_le D k)
    linarith
  · exact boundedDegreeMvPoly_3 _
/-- 由整数约束推出PolyDegreeBound。 -/
theorem polynomialAux_20 {σ : Type} {m d : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : PolyDegreeBound m p)
    (hd : d ≤ m) : PolyDegreeBound (m + 1) (Polynomial.X ^ d + p) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := hp.1; omega)), fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  refine boundedDegree_6 ?_ (hp.2 k)
  split_ifs
  · simpa using boundedDegreeMvPoly_4 (σ := σ) (g := m) (m := 1) (by simpa using Nat.one_le_two_pow)
  · exact boundedDegreeMvPoly_3 m
/-- 分情形证明algebraMap。 -/
theorem algebraMapDerivation {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K)
    (germAux_16 : K) (ℓ : MvPolynomial (γ' ⊕ Fin s) ℤ) (d : ℕ)
    (W : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
    (hW : W.degree = d) (hℓ : mvPolyAux_211 c' ℓ ≠ 0)
    (hminAux : ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < d →
      b.eval₂ (aeval t).toRingHom germAux_16 = 0 → b = 0) :
    DegreeEvalDerivationCond (algebraMap F K ∘ c') t (evalAt (algebraMap F K ∘ c') t ℓ * germAux_16) W := by
  intro a ha hav k
  by_cases h0 : a = 0
  · simp [h0]
  have he := algebraMapEqAeval_4 c' t
  have sumBound : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hW ▸ ha)
  have hb : ((a.map (mvPolyAux_211 c').toRingHom).comp
      (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X)).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have h1 : (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : (a.map (mvPolyAux_211 c').toRingHom).natDegree ≤ a.natDegree :=
        Polynomial.natDegree_map_le
    calc (a.map (mvPolyAux_211 c').toRingHom).natDegree *
          (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X).natDegree
        ≤ a.natDegree * 1 := Nat.mul_le_mul h2 h1
      _ < d := by simpa using sumBound
  have htRank : ((a.map (mvPolyAux_211 c').toRingHom).comp
      (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X)).eval₂
      (aeval t).toRingHom germAux_16 = 0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : (aeval t).toRingHom (mvPolyAux_211 c' ℓ) = evalAt (algebraMap F K ∘ c') t ℓ := by
      rw [he]; rfl
    rw [h1, ← he]
    exact hav
  rcases Polynomial.comp_eq_zero_iff.mp (hminAux _ hb htRank) with h | ⟨_, h⟩
  · have h1 := congrArg (fun q => q.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [he]
    change (aeval t) ((mvPolyAux_211 c').toRingHom (a.coeff k)) = 0
    rw [h1, map_zero]
  · have h1 := congrArg (fun q => q.coeff 1) h
    simp at h1
    exact absurd h1 hℓ
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.CompEqZeroIffSumAlgEquivXInl
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.CompEqZeroIffSumAlgEquivXInl
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.PolyBounds
/-- 化简后证明pderiv恒等式。 -/
theorem pderivEqMvPoly {τ σ F : Type} [CommRing F] [DecidableEq σ] (w : τ → F) (i : σ)
    (R : MvPolynomial (τ ⊕ σ) ℤ) : pderiv i (mvPolyAux_211 w R) =
        mvPolyAux_211 w (pderiv (Sum.inr i) R) := by
  classical
  refine pderivEqPoly _ (Sum.inr i) i (fun j => ?_) R
  rcases j with k | j
  · simp
  · simp [pderiv_X, Pi.single_apply]
/-- 逐点定义mvPolyAux_198。 -/
def mvPolyAux_198 {τ ι : Type} {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ →ₐ[ℤ] MvPolynomial (τ ⊕ Option (Fin s)) ℤ :=
  aeval (Sum.elim (fun k => X (Sum.inl k))
      (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o))))
/-- 逐点定义mvPolyAux_228。 -/
def mvPolyAux_228 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (ι ⊕ Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  aeval (Sum.elim (fun l => C (μ l : F)) X)
/-- 用归纳法证明mvPolyAux_211恒等式。 -/
theorem mvPolyEq_60 {τ ι F : Type} [CommRing F] {s : ℕ} (w : τ → F) (μ : ι → ℕ)
    (R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ) :
    mvPolyAux_211 w (mvPolyAux_198 μ R) = mvPolyAux_228 μ (mvPolyAux_211 w R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [mvPolyAux_211, mvPolyAux_198, mvPolyAux_228]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rcases i with k | l | o <;> simp [mvPolyAux_211, mvPolyAux_198, mvPolyAux_228]
/-- 由totalDegree_C推出mvPolyAux_228的上界。 -/
theorem mvPolyLeTotalDegree_3 {ι F : Type} [Field F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    (mvPolyAux_228 μ R).totalDegree ≤ R.totalDegree :=
  polynomialLeNatDegree _ (fun j => by
    rcases j with l | o
    · exact (totalDegree_C _).le.trans zero_le_one
    · exact (totalDegree_X o).le) R
/-- 化简后证明pderiv恒等式。 -/
theorem pderivEqMvPoly_2 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv none (mvPolyAux_228 μ R) = mvPolyAux_228 μ (pderiv (Sum.inr none) R) := by
  classical
  refine pderivEqPoly _ (Sum.inr none) none (fun j => ?_) R
  rcases j with l | o
  · simp
  · simp [pderiv_X, Pi.single_apply]
/-- 由整数约束推出V.totalDegree的上界。 -/
theorem totalDegreeBound_5 {σ F : Type} [Field F] {V W : MvPolynomial σ F} (hW : W ≠ 0)
    (h : V ∣ W) :
    V.totalDegree ≤ W.totalDegree := by
  obtain ⟨q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hW) (right_ne_zero_of_mul hW)]
  omega
/-- 由h.1.trans推出PolyDegreeBound。 -/
theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : PolyDegreeBound g q)
    (hg : g ≤ g') : PolyDegreeBound g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree hg (h.2 k)⟩
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPoly_4 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.CompEqZeroIffSumAlgEquivXInl
end
end
end

/- P.M24732 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF MvPolynomial NumberField Height Module AbcStatement V V.FinitePlaceCore
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 要求所需的C存在。 -/
def NumberFieldFinitePlaceCond_42 : Prop := ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤
      C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
/-- 要求该结论。 -/
def ArithCond_105 : Prop := NumberFieldFinrankCond_45 → NumberFieldFinitePlaceCond_10 → NumberFieldFinitePlaceCond_42
end Arithmetic.LeadInlCarrier
end
end

/- P.M95314 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open NumberField Module
namespace ArithCond_105
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_20 (w : FinitePlace F) (x : 𝓞 F) (k : ℕ)
    (h₁ : x ∈ w.maximalIdeal.asIdeal ^ k)
    (h₂ : x ∉ w.maximalIdeal.asIdeal ^ (k + 1)) :
    w (x : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k)⁻¹ := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h₂ (Ideal.zero_mem _)
  have hm : multiplicity w.maximalIdeal.asIdeal (Ideal.span {x}) = k := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [emultiplicity_eq_coe, Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]
    exact ⟨h₁, h₂⟩
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  rw [hm] at h
  exact eq_inv_of_mul_eq_one_left h
/-- 由Ideal.add_mem推出属于给定集合。 -/
theorem bMemPow {R : Type} [CommRing R] (P : Ideal R) (k : ℕ) {a b : R} (ha : a ∈ P ^ k)
    (ha' : a ∉ P ^ (k + 1)) (hab : b - a ∈ P ^ (k + 1)) : b ∈ P ^ k ∧ b ∉ P ^ (k + 1) := by
  constructor
  · have h := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ k) hab) ha
    rwa [sub_add_cancel] at h
  · intro hb
    apply ha'
    have h := Ideal.sub_mem _ hb hab
    rwa [sub_sub_cancel] at h
/-- 由hlt推出所需的a存在。 -/
theorem aMemMaximalIdeal (w : FinitePlace F) (k : ℕ) :
    ∃ a : 𝓞 F, a ∈ w.maximalIdeal.asIdeal ^ k ∧ a ∉ w.maximalIdeal.asIdeal ^ (k + 1) := by
  have hlt : w.maximalIdeal.asIdeal ^ (k + 1) < w.maximalIdeal.asIdeal ^ k :=
    Ideal.pow_right_strictAnti _ w.maximalIdeal.ne_bot w.maximalIdeal.isPrime.ne_top
        (Nat.lt_succ_self k)
  obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt hlt
  exact ⟨a, ha, ha'⟩
/-- 由one_lt_absNorm推出绝对范数的上界。 -/
theorem idealBound_3 (w : FinitePlace F) : 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
/-- 由Real.log_nonneg推出对数非负。 -/
theorem logNonneg : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h
/-- 由整数约束推出对数为正。 -/
theorem logPos_4 (w : FinitePlace F) :
    0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  apply Real.log_pos
  have h := idealBound_3 w
  exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
/-- 清分母后证明乘积的上界。 -/
theorem oneLeLog_7 {x L : ℝ} {A : ℕ} (hA : 0 < A) (hx : 0 < x) (hL : 0 < L) :
    x ≤ A * (⌈x / (A * L)⌉₊ * L) ∧ (L ≤ x → (⌈x / (A * L)⌉₊ + 1) * L ≤ 3 * x) ∧
      (2 ≤ ⌈x / (A * L)⌉₊ → ⌈x / (A * L)⌉₊ * L ≤ 2 * x / A) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hCoeffMemL : 0 < (A : ℝ) * L := by positivity
  have hle := Nat.le_ceil (x / (A * L))
  have hlt := Nat.ceil_lt_add_one (div_nonneg hx.le hCoeffMemL.le)
  set k : ℕ := ⌈x / (A * L)⌉₊
  have hq : x / (A * L) * L = x / A := by field_simp
  refine ⟨?_, fun hOneLeLog => ?_, fun hk => ?_⟩
  · rw [div_le_iff₀ hCoeffMemL] at hle
    nlinarith
  · have h1 : (k : ℝ) * L < x / A * 1 + L := by nlinarith
    have h2 : x / A ≤ x := div_le_self hx.le hA'
    nlinarith
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (k : ℝ) ≤ 2 * (x / (A * L)) := by linarith
    have h2 : (k : ℝ) * L ≤ 2 * (x / (A * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
    rw [mul_assoc, hq] at h2
    rwa [mul_div_assoc]
end ArithCond_105
end Arithmetic.LeadInlCarrier
end
end

/- P.M63704 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open NumberField Module Arithmetic.modularCard
open scoped nonZeroDivisors
namespace SideCond
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeB_3 (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _
/-- 由div_nonneg推出logRootDiscriminant非负。 -/
theorem valueNonneg_11 : 0 ≤ logRootDiscriminant F :=
  div_nonneg Arithmetic.LeadInlCarrier.ArithCond_105.logNonneg (Nat.cast_nonneg _)
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_131 : Real.log (finrankExp F) ≤ 2 * cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := valueNonneg_11 (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [finrankExp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, cfAux_2]
  push_cast
  nlinarith
/-- 由多项式不等式推出维数的上界。 -/
theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp valueNonneg_11
  have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [finrankExp]
  nlinarith
end SideCond
open Arithmetic.LeadInlCarrier.ArithCond_105 SideCond in
/-- 用反证法证明SideCond。 -/
theorem elimLogPos : SideCond := by
  intro hHcardEq F _ _ n A hA hfin hn
  classical
  have hn0Aux : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (logPos_4 w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have hRangeEqSumNonneg : 0 ≤ ∑ᶠ w, n w := finsum_nonneg hn0Aux
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ cfAux_2 F :=
    (add_nonneg) (by linarith [Real.log_nonneg hd1Core]) (valueNonneg_11 (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases hTe : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : localHeight (1 : 𝓞 F) = 0 := by
        rw [localHeight, max_eq_left (houseLeB_3 _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [hTe] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => aMemMaximalIdeal w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with hJA
  have hJ0Aux : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have hIdealEqBy_2 : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have hOneLeRpowEq : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have hprodA : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have hFractionalIdealDistinct_3 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr hJ0Aux
  obtain ⟨u', hu', hclAux⟩ := hHcardEq F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) hFractionalIdealDistinct_3
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, hprodA, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := bMemPow _ _ (ha w) (ha' w) (hy w hw)
    apply bMemPow _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (hIdealEqBy_2 w hw hj)
  have lastAux_7 : ∀ w : InfinitePlace F, w (z : F) ≤ finrankExp F * N₀ := by
    intro w
    have h := hclAux w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
  have hz0Aux : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have hvalAux : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => idealEq_20 w z _ (hzw w hw).1 (hzw w hw).2
  have diffExp : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [hvalAux w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (hn0Aux w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have hbig : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => oneLeLog_7 hA (hpos w hw) (logPos_4 w)
  have hk1Aux : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := logPos_4 w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, hz0Aux, ?_, ?_, ?_, ?_⟩
  · have hLog9 : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [hJA, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := idealBound_3 w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (hbig w hw)
    have hμ := unfoldFinrankLe (F := F)
    have hlh : localHeight z ≤ Real.log (finrankExp F) + Real.log N₀ := by
      rw [localHeight, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (houseLeB_3 _ _ lastAux_7))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hLog9 hd.le
    linarith [logBound_131 (F := F)]
  · intro w hw
    obtain ⟨hwTCore, hk2Aux⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [hvalAux w hwTCore]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := idealBound_3 w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [diffExp w hwTCore]
      exact (hb w hwTCore).1
  · intro w hw
    by_cases hwTCore : w ∈ T
    · right
      have hk2Aux : k w = 1 := by
        have := hk1Aux w hwTCore
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨hwTCore, by omega⟩)
      refine ⟨by rw [hvalAux w hwTCore, hk2Aux, pow_one], ?_⟩
      have := (hb w hwTCore).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from hk2Aux] at this
      simpa using this
    · left
      by_contra h
      exact hwTCore (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨hwTCore, hk2Aux⟩ := Finset.mem_filter.mp hw
          rw [diffExp w hwTCore]
          exact (hb w hwTCore).2.2 hk2Aux
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [hn0Aux w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
end
