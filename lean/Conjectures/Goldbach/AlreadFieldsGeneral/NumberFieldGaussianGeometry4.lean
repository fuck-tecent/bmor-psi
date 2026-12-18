import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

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

/- P.M70271 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial
/-- 化简后证明MvPolyMvPolyCond_3。 -/
theorem finCasesMvPoly : MvPolyMvPolyCond_3 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvPolyAux_33, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open NumberField Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 由one_pos推出共轭绝对值为正。 -/
private theorem maxPos_7 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos
/-- 由max_le推出乘积的上界。 -/
private theorem maxBound_14 {u v : ℝ} (hvAux : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hvAux (zero_le_one.trans (le_max_left _ _)))
/-- 改写后证明乘积的上界。 -/
private theorem mulLeAdd_3 (x y : 𝓞 F) : localHeight (x * y) ≤ localHeight x + localHeight y := by
  unfold localHeight
  rw [← Real.log_mul (maxPos_7 _).ne' (maxPos_7 _).ne']
  refine Real.log_le_log (maxPos_7 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (maxBound_14 (house_nonneg _))
/-- 逐步推得Algebra.norm的上界。 -/
private theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
/-- 逐步推得秩的上界。 -/
private theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ localHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank intHt localHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]
/-- 由mulLeAdd_3推出NumberFieldExpCond_2。 -/
theorem arithAllDegreesForm_7 : NumberFieldExpCond_2 := fun _ _ _ x y => ⟨mulLeAdd_3 x y, finrankFinrankPosLe x⟩
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial
namespace PrimeIsUnitCond_2
/-- 改写后证明和式恒等式。 -/
theorem coeffEq_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
/-- 由hw.map推出系数非零。 -/
theorem coeffNeZero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero
end PrimeIsUnitCond_2
/-- 由整数约束推出PrimeIsUnitCond_2。 -/
theorem mapPowCoeffEq : PrimeIsUnitCond_2 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, PrimeIsUnitCond_2.coeffEq_8]
  exact pow_ne_zero _ (pow_ne_zero _ (PrimeIsUnitCond_2.coeffNeZero ha))
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 改写后证明该结论。 -/
theorem hcoefMvPoly : NumberFieldMvPolyCond_81 := by
  intro F _ _ q j G B hq hG hsq h01Aux hB hcoefCore
  have hsizeAux_3 : mvPolyAux_46 j G = mvPDvdEval (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hmapAux, -⟩ := arithAux_47 (𝓞 F) (j : 𝓞 F) G
  have hSqrtEqSqrtNonneg : Squarefree (map (algebraMap (𝓞 F) F) (mvPolyAux_46 j G)) := by
    rw [hsizeAux_3, hmapAux, map_natCast]
    exact hbackMulEq arithAux_47 F _ _ hsq
  exact hBHcoef polynomialEqSupport polynomialCoeff_2 hcoefAlgebraMap F q (mvPolyAux_46 j G) B hq
      (hhom q hG) hSqrtEqSqrtNonneg h01Aux hB hcoefCore
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial Arithmetic.HomogSquarefreeCond
namespace NumberFieldPrimeCond_17
/-- 逐点验证求值恒等式。 -/
theorem evalEq_241 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp
end NumberFieldPrimeCond_17
open NumberFieldPrimeCond_17 in
/-- 改写后证明该结论。 -/
theorem rangeCoeffEval : NumberFieldPrimeCond_17 := by
  intro F _ _ p _ σ q G wittVectorSubfield_16 u w hq hG hrel hg hΔ
  have htRank : rangeCoeff (map σ G) 0 1 = σ (eval ![0, 1] G) := evalEq_241 σ G
  have hmapAux : u.map σ * polynomialAux_7 (map σ G) + w.map σ * Polynomial.derivative
      (polynomialAux_7 (map σ G)) =
      Polynomial.C (σ wittVectorSubfield_16) := by
    rw [MvPolyHomogCond_21.polynomialEq_24, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := hfdefWittVector p q (map σ G) hq (hG.map σ) (htRank ▸ hg) (σ wittVectorSubfield_16) (u.map σ)
      (w.map σ) hΔ hmapAux
  exact ⟨θ, hinj, by rw [hfac, htRank]; rfl⟩
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M12065 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore
open APF.PPM.WCP MvPolynomial
section natCastNonneg_2
variable {σ S : Type} [CommRing S]
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) : WVD.MulSubgroups (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}, add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)
/-- 由定义得属于mvPolyAux_29。 -/
theorem mvPolyIffCoeff {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (mvPolyAux_29 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl
/-- 由线性关系推出Monotone。 -/
theorem monotoneMvPoly_2 {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (mvPolyAux_29 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((mvPolyIffCoeff.1 hP) J)
variable (S) in
/-- 按条件分段定义submAux_137。 -/
def submAux_137 : WVD.MulSubgroups S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _
/-- 化简后证明属于submAux_137。 -/
theorem submIff_22 {x : ℤ} {a : S} : a ∈ (submAux_137 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]
/-- 改写后证明Monotone。 -/
theorem monotoneSubm : Monotone (submAux_137 S).F := fun x y h a ha => by
  rw [submIff_22] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha
end natCastNonneg_2
section sm82
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WVD.MulSubgroups R} {m : ℕ}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v))
    (d : σ →₀ ℕ) : WVD.AnalyticAtH F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih
/-- 整理多项式得WVD.AnalyticAtH。 -/
theorem powZeroSubSelf_2 {z z' : WittVector p R} {γ δ : ℤ} (hz : WVD.AnalyticAtH F γ m z)
    (hz' : WVD.AnalyticAtH F γ m z') (hd : WVD.AnalyticAtH F (δ + γ) m (z - z')) (k : ℕ) :
    WVD.AnalyticAtH F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WVD.AnalyticAtH.aevalIff
  rw [← geom_sum₂_mul]
  refine ((WVD.AnalyticAtH.mprA (γ := k * γ) fun i hi => ?_).mul hd).ofeqA (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).ofeqA ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow_2 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v)) (hz' : ∀ v, WVD.AnalyticAtH F (γ v) m (z' v))
    (hd : ∀ v, WVD.AnalyticAtH F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WVD.AnalyticAtH F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).ofeqA (by ring)).add
      (((powZeroSubSelf_2 (hz v) (hz' v) (hd v) k).mul (finsuppGtPow z' γ hz' b)).ofeqA (by ring))
end sm82
section weights
variable {κ : Type} {dep : κ → ℕ}
/-- 逐点定义depAux_2。 -/
def depAux_2 (p : ℕ) (dep : κ → ℕ) : ProjH dep →+ ℤ :=
  Finsupp.weight fun v : inrE dep => (p : ℤ) ^ v.1.2
/-- 用归纳法证明depAux_2恒等式。 -/
theorem depEqSum_3 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : ProjH dep) :
    depAux_2 p dep J = ∑ l, (domDeg p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [domDeg, map_add, Nat.cast_add]
  | single v k =>
    rw [depAux_2, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [domDeg, Finsupp.weight_single]
    · intro l _ hl
      simp [domDeg, Finsupp.weight_single, Ne.symm hl]
    · simp
/-- 改写后证明idlEqP恒等式。 -/
theorem depEq_78 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : ProjH fun _ : κ => m + 1) : idlEqP p 1 J = (depAux_2 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [depE, depEqSum_3]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqInl_2 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]
end weights
section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem mvPolyWittVector_9 {σ : Type} (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : WVD.AnalyticAtH Φ γ m a) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, mvPolyIffCoeff]
  intro J
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA; simpa using ha j hj
  · exact zero_mem _
omit [Fact p.Prime] in
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem submAux_315 {m : ℕ} (a : WittVector p S) : WVD.AnalyticAtH (submAux_137 S) 0 m a := fun j _ => by
  rw [submIff_22]; left; simp
omit [Fact p.Prime] in
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 {σ : Type} {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (mvPolyAux_29 Φ w).F x := by
  classical
  rw [mvPolyIffCoeff]
  intro J
  rw [coeff_X]
  split_ifs with hJA
  · subst hJA; rw [h1]; exact Φ.one
  · exact zero_mem _
omit [Fact p.Prime] in
/-- 化简后证明属于mvPolyAux_29。 -/
theorem depMemMvPoly {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (v : inrE dep) :
    (X v : psIdl S dep) ∈ (mvPolyAux_29 Φ (k • depAux_2 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  mvPolyMembership_3 v (by simp [depAux_2, Finsupp.weight_single])
omit [Fact p.Prime] in
/-- 由dep推出WVD.AnalyticAtH。 -/
theorem depAevalEq {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (m : ℕ) (l : κ) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ (k • depAux_2 p dep)) (-k) m (aevalId p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : inrE dep) : MvPolynomial (inrE dep) S) else 0) ∈
    (mvPolyAux_29 Φ (k • depAux_2 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact depMemMvPoly Φ k ⟨(l, j), h⟩
  · exact zero_mem _
end points
section natCastNonneg_3
variable {ν κ : Type} [Fintype ν] [Fintype κ]
/-- 由线性关系推出和式的上界。 -/
theorem inlBound_8 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith
/-- 由线性关系推出和式的上界。 -/
theorem inlBound_7 {d : ν ⊕ κ →₀ ℕ}
    (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith
end natCastNonneg_3
section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]
/-- 由eval₂构造wittVector_81。 -/
def wittVector_81 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : Pt p ν (psIdl S fun _ : κ => m + 1)) (i : ν) : WittVector p (psIdl S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)
/-- 由多项式不等式推出WVD.AnalyticAtH等条件同时成立。 -/
theorem mvPolyGtWittVector_3 [Fintype ν] [Fintype κ] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : Pt p ν (psIdl S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m
        (wittVector_81 m N η i) ∧
      WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m
          (wittVector_81 m N η i) := by
  rw [wittVector_81, eval₂_eq]
  constructor
  · have hz : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact depAevalEq Φ (2 * c) m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((mvPolyWittVector_9 Φ _ (hN i d)).mul (finsuppGtPow _ _ hz d)).mono (monotoneMvPoly_2 hΦ _) ?_
    rw [finsuppEqInl_2]
    have h2 := (inlBound_8 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using depAevalEq (submAux_137 S) 1 m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((mvPolyWittVector_9 (submAux_137 S) _ (submAux_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow _ _ hz d)).mono (monotoneMvPoly_2 monotoneSubm _) ?_
    rw [finsuppEqInl_2]
    have h1 := (inlBound_8 (hsupp i d hd)).2
    linarith
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem mvPolyGtWittVector_2 [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : Pt p ν (psIdl S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (existsCongr : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (wittVector_81 m N η i - wittVector_81 m N η' i) := by
  rw [wittVector_81, wittVector_81, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WVD.AnalyticAtH.mprA fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aevalId p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aevalId p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hvAux => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hvAux)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WVD.AnalyticAtH.aevalIff
  · push Not at hA
    have hz : ∀ ζ : Pt p ν (psIdl S fun _ : κ => m + 1),
        (∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (aevalId p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using depAevalEq (submAux_137 S) 1 m l
    have hRangeNotMem : ∀ v, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (aevalId p _ S) v - Sum.elim η' (aevalId p _ S) v) := by
      rintro (l | l)
      · exact (hd l).ofeqA (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WVD.AnalyticAtH.aevalIff
    refine ((mvPolyWittVector_9 (submAux_137 S) _ (submAux_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow_2 _ _ _ _ (hz η hη) (hz η' existsCongr) hRangeNotMem d)).mono (monotoneMvPoly_2 monotoneSubm _) ?_
    rw [finsuppEqInl_2]
    have h2 := inlBound_7 (hsupp i d hd') hA
    linarith
end iteration
/-- 用归纳法证明PrimeMvPolyCond。 -/
theorem hsuppWittVector : PrimeMvPolyCond := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (wittVector_81 m N)^[n + 1] 0 = wittVector_81 m N ((wittVector_81 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WVD.AnalyticAtH (mvPolyAux_29 Φ ((2 * c : ℤ) • depAux_2 p fun _ : κ => m + 1)) (-c) m
        ((wittVector_81 m N)^[r] 0 i) ∧
      WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1)) (-1) m
        ((wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WVD.AnalyticAtH.aevalIff, WVD.AnalyticAtH.aevalIff⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact mvPolyGtWittVector_3 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WVD.AnalyticAtH (mvPolyAux_29 (submAux_137 S) (depAux_2 p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((wittVector_81 m N)^[r + 1] 0 i - (wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := mvPolyGtWittVector_2 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.ofeqA (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(wittVector_81 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := mvPolyIffCoeff.1 ((good (t * p ^ m) i).2 j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases submIff_22.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ idlEqP p 1 J
      rw [depEq_78, div_le_div_iff_of_pos_right hpmAux]
      have h1 : (p : ℤ) ^ j ≤ depAux_2 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hJA)
  · intro J
    refine hΦ ?_ (mvPolyIffCoeff.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, depEqSum_3]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((wittVector_81 m N)^[t * p ^ m] 0)
        (aevalId p (fun _ : κ => m + 1) S)) (N i) = (wittVector_81 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := mvPolyIffCoeff.1 ((diff (t * p ^ m) i).exAlgClos j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases submIff_22.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ idlEqP p 1 J
      rw [depEq_78, le_div_iff₀ hpmAux]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ depAux_2 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hJA)
end Arithmetic.V.TaylorExpansionCore
end
end
end

/- P.M33903 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
namespace ArithVariantsCond_12
open Polynomial Arithmetic.One
variable {L : Type} [Field L] [CharZero L]
/-- 由整数约束推出系数为零。 -/
theorem coeffEqZero_25 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)
/-- 由整数约束推出derivativeAux等条件同时成立。 -/
theorem monicEqN {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hle : (derivativeAux n g).natDegree ≤ n := by
    unfold derivativeAux
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (derivativeAux n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [derivativeAux, AddMonoidAlgebra.coeff_smul_apply, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
/-- 改写后证明aevalDerivative等条件同时成立。 -/
theorem monicEqN_2 (n k : ℕ) (g : (PowerSeries L)[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 由整数约束推出rangeCoeff_2等条件同时成立。 -/
theorem sMemRangeCoeff {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ rangeCoeff_2 n (derivativeAux n g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s ∈ rangeCoeff_2 n (aevalDerivative n k g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ rangeCoeff_2 (n + 1) g) := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩
omit [CharZero L] in
/-- 由整数约束推出和式为一。 -/
theorem hasseDerivEqOne {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]
omit [CharZero L] in
/-- 改写后证明求值恒等式。 -/
theorem hasseDerivEqCoeff (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
omit [CharZero L] in
/-- 改写后证明系数恒等式。 -/
theorem powerSeriesEq (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_hom]
omit [CharZero L] in
/-- 由整数约束推出求值恒等式。 -/
theorem derivativeEqRange {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
      Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring
omit [CharZero L] in
/-- 清分母后证明系数恒等式。 -/
theorem powerSeriesEq_13 {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * powerSeriesCoeff s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [powerSeriesCoeff]
  · rw [powerSeriesCoeff]
    field_simp
/-- 由多项式不等式推出幂的上界。 -/
theorem logBd5 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have hToListEqSublist : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have hd1Core : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hCardEqBy_9 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hd1Core) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]
end ArithVariantsCond_12
open Polynomial Arithmetic.One ArithVariantsCond_12 in
/-- 分情形证明ArithVariantsCond_12。 -/
theorem maxFactorial_4 : ArithVariantsCond_12 := by
  intro hCB hUInclusion hIdealEq hNCImpl scaleAux_5 hFLeM_2 L _ _ _ w d n hnd ih g hg hdegAux hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with hMdefA
  set c := 4 * (d : ℝ) * 4 ^ d * M with hCEqAdd
  set B := c ^ n with hBdefCore
  have hM : 1 ≤ M := le_max_left _ _
  have hd1Core : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Core
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have hDerivativeEqBy_2 : PowerSeriesCoeffCond_2 w n (derivativeAux n g) := by
    intro s hs
    exact hsym s (sMemRangeCoeff.1 hs)
  have hAevalDerivativeEqBy : ∀ k ≤ n, PowerSeriesCoeffCond_2 w n (aevalDerivative n k g) := by
    intro k hk s hs
    exact hsym s (sMemRangeCoeff.2.1 k hk hs)
  have hCoeffEq_23 : ∀ k ≤ n, w (powerSeriesCoeff (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (sMemRangeCoeff.2.2 k hk rfl)).2
  obtain ⟨hMaxBound_2, hDd⟩ := monicEqN hg hdegAux
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (coeffEqZero_25 hg hdegAux fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, hcvCore⟩ := scaleAux_5 L w n g x hg hdegAux (fun s hs => (hsym s hs).1) hx
  have hLogNonneg : powerSeriesCoeff (0 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have logAux_152 : powerSeriesCoeff (1 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have hALeB : w (powerSeriesCoeff a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hLogNonneg, map_zero]
      linarith
    · exact ih _ hMaxBound_2 hDd hDerivativeEqBy_2 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (hUInclusion L _ a hMaxBound_2 (coeffEqZero_25 hMaxBound_2 hDd fun s hs => (hDerivativeEqBy_2 s hs).1)
        (ha.resolve_left ha0) ha0)
  have hTotalLePow : ∀ k < n + 1 + 1, w (powerSeriesCoeff ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, hLogNonneg, map_zero]
      linarith
    by_cases hknAux : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasseDerivEqCoeff]
        exact (hCoeffEq_23 k hknAux).trans hB
      · obtain ⟨hCm, carrierAux_16⟩ := monicEqN_2 n k g
        exact ih _ hCm carrierAux_16 (hAevalDerivativeEqBy k hknAux) _ (hcvCore ha0 k hknAux) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasseDerivEqOne hg hdegAux, eval_one, logAux_152, map_zero]
      linarith
  rcases hy with hy0 | hyuAux
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (powerSeriesCoeff x) ≤ B := hALeB
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hNeA : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply hyuAux
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← powerSeriesEq, hx, map_zero]
  have valuationAlgebraMap_5 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨hG1Core, differentiableAtAux_33, hgd, hCoeffMemSubring, hEBd2⟩ := hNCImpl L w _ _ _ hg0 hNeA valuationAlgebraMap_5
  have hRenameEq : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans hdegAux.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at hG1Core differentiableAtAux_33 hCoeffMemSubring hEBd2 hRenameEq
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [hEBd2 k, powerSeriesEq, ← hasseDeriv_map, map_sub]
  obtain ⟨-, hT2Core⟩ := hIdealEq L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) hyuAux hc0
  rw [hdegAux] at hT2Core
  simp only [hz] at hT2Core
  rw [← derivativeEqRange hRenameEq] at hT2Core
  have hDne : (derivative G).eval 1 ≠ 0 := by
    rw [differentiableAtAux_33]
    exact mul_ne_zero (sub_ne_zero.2 hNeA.symm) hgd
  have hBaseMembership : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k hRenameEq hG1Core hCoeffMemSubring).1.trans ?_
    gcongr
    exact hFLeM_2 L w (n + 1) d hnd
  have hjy : w (powerSeriesCoeff (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have hDerivativeEqPos : 0 < w ((derivative G).eval 1) := w.pos hDne
    have h1 : w ((derivative G).eval 1) * w (powerSeriesCoeff (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left hT2Core, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (hBaseMembership k) (hTotalLePow k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hDerivativeEqPos
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * powerSeriesCoeff x =
      PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 (x - a) * powerSeriesCoeff (x - a) := by
    rw [powerSeriesEq_13 (Or.inr hxu), powerSeriesEq_13 hau,
        powerSeriesEq_13 (Or.inr hyuAux),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (powerSeriesCoeff x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 hALeB (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx hjy (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (powerSeriesCoeff x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (logBd5 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
/-- 化简后证明至多为一。 -/
private lemma algebraMapLeOne_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 用反证法证明该量至少为一。 -/
private lemma oneBound_77 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hrootsAux_8 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hrootsAux_8
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hrootsAux_8
    push_cast at h
    exact h
  have hInvLtOneOfOneLtEq : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hInvLtOneOfOneLtEq
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)
/-- 由线性关系推出至多为一。 -/
private lemma oneBound_23 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) :
        w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := oneBound_77 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (algebraMapLeOne_3 hw r.num).trans hden
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_4 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
/-- 由hq.dvd_mul.mp推出den。 -/
private lemma denDivisibility_5 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
/-- 化简后证明den。 -/
private lemma denDivisibility_3 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine denDivisibility_4 hq he (denDivisibility_5 hq ?_ hf)
  simpa using hq.one_lt.ne'
/-- 由hb推出和式的上界。 -/
private lemma sumEqRange_2 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)
/-- 用反证法证明该结论。 -/
theorem rangeHGdef : CharZeroAbsoluteValueCond_2 := by
  intro L _ _ w q N ρ j z padicAlgCl_2 e f hq hw hwq hρ hf hz0Aux hG hPowerSeriesBound hzkCore heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with hGdef
  have hNeA : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) hNeA
  have hGcdB : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hNatDegreeEqLtSuccIff : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hzkCore k₀ hNatDegreeEqLtSuccIff hGcdB
  have hMatrixEq_2 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (padicAlgCl_2 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1),
          z i := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hz0Aux, mul_zero, sub_zero] at hsum
  have hkeyAux : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hkeyAux, w.map_neg]
    refine sumEqRange_2 hw ⟨0, by simp⟩ t fun i hi => ?_
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hMatrixEq_2
    obtain ⟨heiCore, hviCore, hAlgOfSizeEq_3⟩ := hzkCore i hiN hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (padicAlgCl_2 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hAlgOfSizeEq_3) (hPowerSeriesBound i hiN)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hvAux : e i + i * f = μ
      · simpa [hvAux] using hMatrixEq_2
      have hOneLtEq_3 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have hExpEqBy_6 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hweqCore => hvAux ?_
        rw [hviCore, hv₀] at hweqCore
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hOneLtEq_3).mp hweqCore.le)
          ((Real.rpow_le_rpow_left_iff hOneLtEq_3).mp hweqCore.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine oneBound_23 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine denDivisibility_4 hq (denDivisibility_3 hq i heiCore hf) ?_
        rw [Rat.neg_den]
        exact denDivisibility_3 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hExpEqBy_6
        _ ≤ w G := hPowerSeriesBound k₀ hNatDegreeEqLtSuccIff
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hMatrixEq_2).mp hlt
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M03917 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF SMS
section flatAux_17
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}
omit [Fintype n] in
/-- 分情形证明matrixAux_109恒等式。 -/
theorem matrixEq_281 (t : Matrix κ ι R) : matrixAux_109 n t = mat307 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixAux_109, mat307, h]
  · simp [matrixAux_109, mat307, h, Ne.symm h]
omit [Fintype n] in
/-- 分情形证明mat307恒等式。 -/
theorem matrixEq_724 (t : Matrix κ ι R) :
    mat307 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [mat307, Matrix.kroneckerMap_apply]
  · simp [mat307, Matrix.kroneckerMap_apply, h, Ne.symm h]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEq_793 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    mat307 n (s * t) = mat307 n s * mat307 n t := by
  rw [matrixEq_724, matrixEq_724, matrixEq_724, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
omit [Fintype n] in
/-- 改写后证明mat307为一。 -/
theorem matrixEqOne_81 [DecidableEq ι] : mat307 n (1 : Matrix ι ι R) = 1 := by
  rw [matrixEq_724, Matrix.one_kronecker_one]
/-- 改写后证明乘积为一。 -/
theorem matrixEqOne_47 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    mat307 n s * mat307 n t = 1 := by
  rw [← matrixEq_793, h, matrixEqOne_81]
end flatAux_17
section Flat
variable {R : Type} [CommRing R] {M : SMS R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 取subAux_106为flat.symm (U.pow (Unit × n))。 -/
def subAux_106 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.exSubalgAlgIndep n).Sub Unit :=
  flat.symm (U.pow (Unit × n))
/-- 用外延性验证flat恒等式。 -/
theorem flatEq_9 (U : M.Sub Unit) : flat ((subAux_106 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.evalSm3 (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flatIff (B := U.pow (Unit × n))).trans Sub.evalSm3).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.evalSm3.symm
/-- 用外延性验证flat恒等式。 -/
theorem flatEq_4 (A : (M.exSubalgAlgIndep n).Sub ι) (B : (M.exSubalgAlgIndep n).Sub κ) :
    flat (A.directSum B) = ((flat A).directSum (flat B)).comap
        (selA R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.dirIffInl (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.comapSmIff2.trans Sub.dirIffInl)
omit [Fintype ι] in
/-- 改写后证明乘积为一。 -/
theorem selEqOne [DecidableEq ι] (e : κ ≃ ι) : selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
end Flat
end Arithmetic.AllDegreesForm
end
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS
section UFRep
variable {n : Type} [Fintype n] [Nonempty n]
/-- 化简后证明基数非零。 -/
theorem cardNeZero_12 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]
omit [Nonempty n] in
/-- 由natCast_ne_top推出基数不等。 -/
theorem cardDistinct_3 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
omit [Nonempty n] in
/-- 化简后证明基数恒等式。 -/
theorem cardIff_4 {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]
/-- 化简后证明基数不等。 -/
theorem cardIff_5 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, cardNeZero_12 (n := n)]
/-- 由mul_div_cancel推出基数恒等式。 -/
theorem cardEqA_2 (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel cardNeZero_12 cardDistinct_3
/-- 化简后证明Tendsto的等价刻画。 -/
theorem tendstoIff {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [cardEqA_2] using ENNReal.Tendsto.const_mul h
        (Or.inr (cardDistinct_3 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (cardNeZero_12 (n := n)))
end UFRep
section CMS
variable (N : CMS.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]
/-- 由比值定义relFlat。 -/
def relFlat {ι : Type} [Fintype ι] (A B : (N.toSMS.exSubalgAlgIndep n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n
omit [Nonempty n] in
/-- 改写后证明SMSMap2。 -/
theorem relFlat_2 : SMSMap2 (N.toSMS.exSubalgAlgIndep n) (relFlat N n) where
  relEqZero h := by rw [relFlat, N.rel_eq_zero_of_le (flat.monotone h), ENNReal.zero_div]
  hRelE A B := by rw [relFlat, relFlat, OrderIso.map_inf, N.rel_inf]
  rel_add h h' := by
    rw [relFlat, relFlat, relFlat, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [relFlat, relFlat, OrderIso.map_sup, flatmap, flat2, N.rel_map]
/-- 用上确界定义exSubalgAlgIndep。 -/
def CMS.exSubalgAlgIndep : CMS.{0} ℤ where
  toMSys := MSys.srMap (N.toSMS.exSubalgAlgIndep n) (relFlat N n) (relFlat_2 N n)
  strict h := flat.le_iff_le.1 (N.strict (cardIff_4.1 h))
  complete :=
    { up := fun A mono fin => by
        have powLeAck : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB
      down := fun A anti fin => by
        have powLeAck : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB }
end CMS
section Equiv
variable (N : LatSys.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 由N.map_mem'推出属于N.L。 -/
theorem LatSys.comapSubmMembership_2 (e : κ ≃ ι) {X : N.toSMS.Sub κ} (hX : X ∈ N.L κ) :
    X.comap (selA ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selEqOne e)).2 X hX
/-- 由selEqOne推出N.shift恒等式。 -/
theorem LatSys.shiftEq_23 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, LatSys.comapSubmMembership_2 N e X.2⟩).1 =
        (N.shift s κ X).1.comap (selA ℤ e) := by
  classical
  exact (N.shift_map_and_comap s _ _ (selEqOne e) X).2
/-- 由定义得N.shift恒等式。 -/
theorem LatSys.shiftEq_4 (s : ℝ) {X Y : N.toSMS.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv
section LatSys
variable (N : LatSys.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
/-- 由flat构造sublatticeSub_5。 -/
def sublatticeSub_5 (ι : Type) [Fintype ι] : Sublattice ((N.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB
omit [DecidableEq n] [Nonempty n] in
/-- 由定义得属于sublatticeSub_5。 -/
theorem sublatticeSubIffFlat {ι : Type} [Fintype ι] {A : (N.toSMS.exSubalgAlgIndep n).Sub ι} :
    A ∈ sublatticeSub_5 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl
/-- 组合各分量定义sublatticeSub_11。 -/
def sublatticeSub_11 (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le
/-- 由sublatticeSub_11构造sublatticeSub_7。 -/
def sublatticeSub_7 (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o sublatticeSub_5 N n ι :=
  (sublatticeSub_11 N n ι).trans ((N.shift s (ι × n)).trans (sublatticeSub_11 N n ι).symm)
variable {N n}
omit [DecidableEq n] [Nonempty n] in
/-- 验证flat恒等式。 -/
theorem flatEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    flat (sublatticeSub_7 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 验证sublatticeSub_11恒等式。 -/
theorem sublatticeSubEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_11 N n ι (sublatticeSub_7 N n s ι A) = N.shift s (ι × n) (sublatticeSub_11 N n ι A) :=
  (sublatticeSub_11 N n ι).apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 由flatEq_9推出flat恒等式。 -/
theorem flatEq_8 (ι : Type) [Fintype ι] : flat ((subAux_106 n N.o).pow ι) = N.o.pow (ι × n) :=
  flatEq_9 N.o
variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem sublatticeSubMembership_3 (ι : Type) [Fintype ι] : (subAux_106 n N.o).pow ι ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, flatEq_8]
  exact N.pow_mem _
omit [DecidableEq n] in
/-- 改写后证明relFlat不等。 -/
theorem relFlatDistinct (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι) :
    relFlat N.toCMS n A ((subAux_106 n N.o).pow ι) ≠ ∞ ∧
        relFlat N.toCMS n ((subAux_106 n N.o).pow ι) A ≠ ∞ := by
  rw [relFlat, relFlat, flatEq_8, cardIff_5, cardIff_5]
  exact N.fin _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem comapSubmMemSublatticeSub (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A ⊓ B.comap t ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_inf, flat2]
  exact N.inf_comap_mem _ _ hA _ hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem sublatticeSubMembership_5 (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A.map t ⊔ B ∈ sublatticeSub_5 N n κ := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatmap]
  exact N.map_sup_mem _ _ hA _ hB
omit [Nonempty n] in
/-- 改写后证明sublatticeSub_5等条件同时成立。 -/
theorem sublatticeSubMembership_16 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ sublatticeSub_5 N n ι, A.map t ∈ sublatticeSub_5 N n κ) ∧ ∀ A ∈ sublatticeSub_5 N n ι,
        A.comap s ∈ sublatticeSub_5 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [sublatticeSubIffFlat, flatmap]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).1 _ hA
  · rw [sublatticeSubIffFlat, flat2]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).2 _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem directSumSubmsMemSublattice_2 (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_5 N n κ) : A.directSum B ∈ sublatticeSub_5 N n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat, flatEq_4]
  exact LatSys.comapSubmMembership_2 N _ (N.directSum_mem _ hA _ hB)
omit [DecidableEq n] in
/-- 化简后证明属于sublatticeSub_5。 -/
theorem bMemSublatticeSub (A : ℕ → (N.toSMS.exSubalgAlgIndep n).Sub ι) (B : (N.toSMS.exSubalgAlgIndep n).Sub ι)
    (hA : ∀ k, A k ∈ sublatticeSub_5 N n ι)
    (hB : Tendsto (fun k => relFlat N.toCMS n (A k) B + relFlat N.toCMS n B (A k)) atTop (𝓝 0)) :
    B ∈ sublatticeSub_5 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendstoIff (n := n)).1 ?_)
  simpa only [relFlat, ENNReal.add_div] using hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明和式恒等式。 -/
theorem sublatticeSubEq_6 (s t : ℝ) (ι : Type) [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_7 N n (s + t) ι A = sublatticeSub_7 N n s ι (sublatticeSub_7 N n t ι A) :=
  (sublatticeSub_11 N n ι).injective <| by rw [sublatticeSubEqShift, sublatticeSubEqShift, sublatticeSubEqShift,
                                    N.shift_add]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明relFlat恒等式。 -/
theorem relFlatEq (s : ℝ) (ι : Type) [Fintype ι] (A B : sublatticeSub_5 N n ι) :
    relFlat N.toCMS n (sublatticeSub_7 N n s ι A).1 (sublatticeSub_7 N n s ι B).1 =
        relFlat N.toCMS n A.1 B.1 := by
  rw [relFlat, relFlat, flatEqShift, flatEqShift, N.rel_shift_shift]
omit [DecidableEq n] in
/-- 改写后证明subAux_106的上界。 -/
theorem sublatticeSubEqENNReal_2 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (subAux_106 n N.o).pow ι ≤ (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ∧
      relFlat N.toCMS n (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ((subAux_106 n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((subAux_106 n N.o).pow ι), sublatticeSubMembership_3 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.pow_mem (ι × n)⟩).1 :=
          LatSys.shiftEq_4 N s (flatEq_8 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flatEqShift, e, flatEq_8]
    exact (N.pow_le_shift_and_rel_eq s (ι × n) hs).1
  · rw [relFlat, flatEqShift, e, flatEq_8, (N.pow_le_shift_and_rel_eq s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right cardNeZero_12 cardDistinct_3]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_3 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s κ ⟨_, sublatticeSubMembership_5 N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1.map t ⊔ (sublatticeSub_7 N n s κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_sup, flatmap]) _
    (N.map_sup_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_map_sup s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flatmap, flatEqShift, flatEqShift]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_2 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s ι ⟨_, comapSubmMemSublatticeSub N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1 ⊓ (sublatticeSub_7 N n s κ B).1.comap t := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_inf, flat2]) _
    (N.inf_comap_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_inf_comap s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat2, flatEqShift, flatEqShift]
omit [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_4 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : sublatticeSub_5 N n ι) :
    (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).1 A.1 A.2⟩).1 =
        (sublatticeSub_7 N n r ι A).1.map t ∧
      (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).2 A.1 A.2⟩).1 =
          (sublatticeSub_7 N n r ι A).1.comap s := by
  have h' := matrixEqOne_47 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flatmap t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flatmap, flatEqShift]
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flat2 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat2, flatEqShift]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_5 (r : ℝ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n r (ι ⊕ κ) ⟨_, directSumSubmsMemSublattice_2 N n A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n r ι A).1.directSum (sublatticeSub_7 N n r κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N r (flatEq_4 A.1 B.1) _
    (LatSys.comapSubmMembership_2 N _ (N.directSum_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((LatSys.shiftEq_23 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.directSum_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.shift_directSum r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flatEq_4, flatEqShift, flatEqShift]
/-- 逐点定义exSubalgAlgIndep。 -/
def LatSys.exSubalgAlgIndep : LatSys.{0} ℤ where
  toCMS := CMS.exSubalgAlgIndep N.toCMS n
  o := subAux_106 n N.o
  L := sublatticeSub_5 N n
  pow_mem := sublatticeSubMembership_3 N n
  fin := relFlatDistinct N n
  inf_comap_mem := comapSubmMemSublatticeSub N n
  map_sup_mem := sublatticeSubMembership_5 N n
  map_mem' := sublatticeSubMembership_16 N n
  directSum_mem := directSumSubmsMemSublattice_2 N n
  closed := bMemSublatticeSub N n
  shift := sublatticeSub_7 N n
  shift_add := sublatticeSubEq_6 N n
  rel_shift_shift := relFlatEq N n
  pow_le_shift_and_rel_eq := sublatticeSubEqENNReal_2 N n
  shift_map_sup := fun s {_ _} [_] [_] t A B => sublatticeSubEq_3 N n s t A B
  shift_inf_comap := fun s {_ _} [_] [_] t A B => sublatticeSubEq_2 N n s t A B
  shift_map_and_comap := fun r {_ _} [_] [_] [_] t s h A => sublatticeSubEq_4 N n r t s h A
  shift_directSum := fun r {_ _} [_] [_] A B => sublatticeSubEq_5 N n r A B
end LatSys
end Arithmetic.AllDegreesForm
end
end
end

/- P.M08717 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    funcGtCardEq b (matZ S t) = matZ R (matrixAux_109 n t) := by
  ext k i
  simp only [funcGtCardEq, matrixAux_109, matZ, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp
/-- 用外延性验证乘积恒等式。 -/
theorem mulEq_348 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : funcGtCardEq b (t * s) = funcGtCardEq b t * funcGtCardEq b s := by
  ext k i
  simp only [funcGtCardEq, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]
/-- 用外延性验证和式恒等式。 -/
theorem addEq_293 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    funcGtCardEq b (t + t') = funcGtCardEq b t + funcGtCardEq b t' := by
  ext k i
  simp [funcGtCardEq]
omit [Fintype n] in
/-- 分情形证明matrixAux_109恒等式。 -/
theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]
omit [Fintype n] in
/-- 分情形证明matrixAux_109恒等式。 -/
theorem matrixEq_357 [DecidableEq ι] (q : ℤ) : matrixAux_109 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']
/-- 改写后证明b.repr恒等式。 -/
private theorem reprEq_25 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardEq b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← reprEq_25 b_eq]
  rfl
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section mapInf
variable {n ι κ : Type} [Fintype n] [DecidableEq n]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem selAux_5 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [funcGtCardEq, selA, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]
end mapInf
namespace ClosedSubMatrixActData
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]
/-- 改写后证明T'.IsPure的等价刻画。 -/
theorem iffUnfoldClosed (S : T'.Sub ι) : T'.IsPure S ↔ T.IsPure (h.e ι S) := by
  unfold CSys.IsPure
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.scale, ← h.scale, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]
/-- 改写后证明T.locRank恒等式。 -/
theorem cardEq_69 (S : T'.Sub ι) : T.locRank (h.e ι S) = Fintype.card n * T'.locRank S := by
  unfold CSys.locRank
  rw [← h.o ι, ← h.scale, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]
include h in
/-- 改写后证明T'.SMSSub。 -/
theorem sgProd {ℓ : ℕ} (hT : T.SMSSub ℓ) : T'.SMSSub ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrixEq_357, h.scale]
  exact hT _ ((h.mem S).1 hS) q hq
/-- 改写后证明h.e恒等式。 -/
theorem directSumSubmsEqEquiv (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum S') = (h.e ι S).comap (selA ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap (selA ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, (h.e _).map_inf, h.comap, h.comap, selAux, selAux]
/-- 化简后证明h.e恒等式。 -/
theorem submSystemSubEq_3 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SMS.Sub.nId] using h.o Unit
end ClosedSubMatrixActData
namespace BasisBoundedLatticeHomSubActData
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FMS.{0} ℚ}
  {N : FMS.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b M N) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明st.e恒等式。 -/
theorem directSumSubmsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') = (st.e ι S).comap (selA ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap (selA ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, map_inf, st.comap, st.comap, selAux_5, selAux_5]
/-- 改写后证明st.e恒等式。 -/
theorem evalDistinctEq_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matZ 𝔽 t)) = (st.e ι S).map (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.map, matrixOfApplyEq_2]
/-- 改写后证明st.e恒等式。 -/
theorem comapSubmEq_49 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap (matZ 𝔽 t)) = (st.e κ S).comap (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.comap, matrixOfApplyEq_2]
end BasisBoundedLatticeHomSubActData
/-- 用外延性验证S.map恒等式。 -/
theorem matrixEqS_2 {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SMS.Sub.arAct14, arAct22, arActEqMap, Submodule.map_smul _ _ _ ha, Submodule.map_id]
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 由h.e构造subAux_84。 -/
def NumberFieldBasisFinrankActData.subAux_84 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.realize ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))
namespace NumberFieldBasisFinrankActData
/-- 由h.e推出h.e恒等式。 -/
@[simp] theorem grpOverEq_10 (S : E.B.M.Sub ι) : h.e ι (E.subAux_84 ℓ h ι S) = A.realize ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _
/-- 改写后证明T'.IsPure等条件同时成立。 -/
theorem keyCardEq (S : E.B.M.Sub ι) : T'.IsPure (E.subAux_84 ℓ h ι S) ∧ T'.locRank (E.subAux_84 ℓ h ι S) =
    FMS.rank S := by
  refine ⟨(h.iffUnfoldClosed _).2 (by rw [grpOverEq_10]; exact (A.isPurerank ℓ _).1), ?_⟩
  have key := h.cardEq_69 (E.subAux_84 ℓ h ι S)
  rw [grpOverEq_10, (A.isPurerank ℓ _).2, E.st.logAbs] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm
/-- 改写后证明E.subAux_84恒等式。 -/
theorem directSumSubmsEq_10 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h (ι ⊕ κ) (S.directSum S') = (E.subAux_84 ℓ h ι S).directSum (E.subAux_84 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.directSumSubmsEqEquiv, grpOverEq_10, grpOverEq_10, grpOverEq_10, E.st.directSumSubmsEqEquiv, ← top_inf_eq ((E.st.e ι S).comap _),
    ← InfRows.sel2 (R := ℚ), ← InfRows.sel2 (R := ℚ), A.realize_inf_comap, A.realize_inf_comap,
    show A.realize ℓ ⊤ = _ from (A.grpPrimes2 ℓ).subE2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SMS.Sub.iffIffConst]
  intro x hx
  have h1 := (SMS.Sub.comapSmIff2.1 hx.1)
  have h2 := (SMS.Sub.comapSmIff2.1 hx.2)
  rw [SMS.Sub.evalSm3]
  rintro ⟨j | j, m⟩
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e κ S')).1.2.1 h2) (j, m)
/-- 改写后证明交恒等式。 -/
theorem comapSubmEq_26 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h ι (S ⊓ S'.comap (matZ 𝔽 t)) =
        E.subAux_84 ℓ h ι S ⊓ (E.subAux_84 ℓ h κ S').comap t := by
  apply (h.e ι).injective
  rw [grpOverEq_10, map_inf, E.st.comapSubmEq_49, A.realize_inf_comap, map_inf, h.comap, grpOverEq_10, grpOverEq_10]
/-- 改写后证明a.app恒等式。 -/
theorem appEqAct (a : T'.Action (renamingGroup MAI))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAct ℓ).app g (h.e ι S))
    (g : renamingGroup MAI) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subAux_84 ℓ h ι S) =
        E.subAux_84 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, grpOverEq_10, grpOverEq_10, A.localAct_realize, E.act]
/-- 改写后证明维数恒等式。 -/
theorem finrankEq_15 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t)))
        ((E.subAux_84 ℓ h ι S).map t) =
      A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t))) ((E.subAux_84 ℓ h ι S).map t)
  rw [Fintype.card_fin, grpOverEq_10, h.map, grpOverEq_10, E.st.evalDistinctEq_9] at key
  exact key
end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace ClosedSubMatrixActData
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : CSys} (h : ClosedSubMatrixActData T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 由h.e构造subAux_88。 -/
def subAux_88 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (funcGtCardEq ω t))
/-- 用外延性验证h.subAux_88恒等式。 -/
theorem matrixFinrankEq (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.subAux_88 ω (matZ (𝓞 𝔽) t) X =
    X.map t := by
  have hc : matZ ℤ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) = matrixAux_109 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [subAux_88, matrixOfApplyEq_2, hc, ← h.map, OrderIso.symm_apply_apply]
/-- 改写后证明乘积恒等式。 -/
theorem mulEq_248 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t * s) X = h.subAux_88 ω t (h.subAux_88 ω s X) := by
  rw [subAux_88, subAux_88, subAux_88, OrderIso.apply_symm_apply, SMS.Sub.hIdL, mulEq_348]
/-- 改写后证明并恒等式。 -/
theorem mapSupSubmSystemEq (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.subAux_88 ω t (X ⊔ X') = h.subAux_88 ω t X ⊔ h.subAux_88 ω t X' := by
  rw [subAux_88, subAux_88, subAux_88, (h.e ι).map_sup, SMS.Sub.subSubmodules, (h.e κ).symm.map_sup]
/-- 改写后证明和式的上界。 -/
theorem addBound_109 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t + t') X ≤ h.subAux_88 ω t X ⊔ h.subAux_88 ω t' X := by
  rw [subAux_88, subAux_88, subAux_88, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, addEq_293]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SMS.Sub.specIffTop.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arAct5]
  exact add_mem (SMS.Sub.iffIffConst.1 le_sup_left (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
    (SMS.Sub.iffIffConst.1 le_sup_right (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
end ClosedSubMatrixActData
namespace NumberFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明h.subAux_88的上界。 -/
theorem grpOverLeIffLeLe (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.subAux_88 ω t (E.subAux_84 ℓ h ι S) ≤ E.subAux_84 ℓ h κ (S.map (mvPolyFractionRing t)) := by
  change (h.e κ).symm ((h.e ι (E.subAux_84 ℓ h ι S)).map (funcGtCardEq ω t)) ≤
    (h.e κ).symm (A.realize ℓ (E.st.e κ (S.map (mvPolyFractionRing t))))
  rw [grpOverEq_10, (h.e κ).symm.le_iff_le, E.st.map, matrixOfApplyEq E.b_eq]
  exact A.map_realize_le ℓ _ _
end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace NumberFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))
/-- 用外延性验证E.st.e恒等式。 -/
private theorem matrixEq_519 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matZ ℚ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : mvPolyFractionRing (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [mvPolyFractionRing]
  rw [← matrixOfApplyEq E.b_eq, ← E.st.map, ht, matrixEqS_2 hc']
/-- 由key推出A.realize的上界。 -/
private theorem grpOverBound_15 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.realize ℓ (E.st.e Unit S) := by
  have key := A.map_realize_le ℓ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrixEq_519 E c hc S] at key
/-- 用外延性验证维数恒等式。 -/
private theorem grpOverEq_23 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.realize ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) =
      (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set CoeffZero := A.realize ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.isPurerank ℓ (E.st.e Unit S)).1
  have hC : CoeffZero ∈ T.C _ := hpure.1
  have hordBound_2 : O ∈ T.C _ := CSys.hSSIdMem
  refine le_antisymm ?_ (le_inf (grpOverBound_15 E ℓ a ha S) (SMS.Sub.monoE _ hpure.2.1))
  set Y := CoeffZero ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_mem_C R O hordBound_2)
  set Z := O ⊓ Y.comap R
  have hZImpl : Z ∈ T.C _ := T.inf_comap_mem_C R O hordBound_2 Y hY
  have algMap154 : Z.map R = Y := by
    rw [SMS.Sub.comapSm2]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a')
  have hCardLeR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        matZ (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matZ,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show funcGtCardEq ω _ * funcGtCardEq ω _ = _
    rw [← mulEq_348, e1, matrixOfApplyEq_2, matrixEq_357]
    exact Matrix.ext fun i j => by simp only [matZ, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.scale (padicValInt ℓ q) Z := A.sgProd ℓ Z hZImpl q hq
  have h2 : CoeffZero ⊓ O.map (q • 1) = T.scale (padicValInt ℓ q) CoeffZero := by
    rw [A.sgProd ℓ O hordBound_2 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ CoeffZero ⊓ O.map (q • 1) := by
    rw [← hCardLeR, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL, algMap154]
    exact le_inf ((SMS.Sub.monoE _ inf_le_left).trans (grpOverBound_15 E ℓ a' hSubtypeDistinct S))
      (SMS.Sub.monoE _ inf_le_right)
  rw [h1, h2] at h3
  rw [← algMap154]
  exact SMS.Sub.monoE _ ((CSys.monotoneA _ hZImpl hC).1 h3)
/-- 用外延性验证T'.rel恒等式。 -/
theorem relEqENNReal_15 (hs : E.PrimesSubCond_9 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FMS.rank S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [AGG.localReal] at hidx
  rw [matrixEq_519 E a ha S] at hidx
  have hrel := h.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hopAux : h.e Unit (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [ClosedSubMatrixActData.subAux_88, OrderIso.apply_symm_apply, h.submSystemSubEq_3]
  rw [E.grpOverEq_10, hopAux, ← (A.pl ℓ).T.rel_inf,
    grpOverEq_23 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FMS.rank S =
      padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel
end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end
end

/- P.M31520 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
/-- 按条件分段定义mat255。 -/
private def mat255 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0
/-- 由mat234推出funcGtCardEq恒等式。 -/
private theorem algebraMapEqMatrix {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    funcGtCardEq b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  BasisProd.mat234 b t
/-- 用外延性验证SMS.Sub.pi恒等式。 -/
private theorem submSystemEq_50 {M : FMS.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SMS.Sub.pi fun _ : J => B).comap (Matrix.blockDiagonal fun _ : J => t) = SMS.Sub.pi fun _ : J =>
        B.comap t :=
  SMS.Sub.ext fun x => by simp only [SMS.Sub.sysActIff, SMS.Sub.smsIff, BasisProd.arAct46]
namespace NumberFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 改写后证明基数的上界。 -/
private theorem cardPos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos
/-- 改写后证明E.st.e的上界。 -/
private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FMS.rank (S ⊓ T) = FMS.rank S := by
    have h3 := congrArg FMS.rank h1
    rw [E.st.logAbs, E.st.logAbs] at h3
    exact mul_left_cancel₀ cardPos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FMS.strictrank hlt).ne h2)
/-- 由le_antisymm推出Function.Injective。 -/
private theorem injectiveAux_7 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.iffOrderHomClassMono.1 h.le) (E.iffOrderHomClassMono.1 h.ge)
/-- 改写后证明E.ext恒等式。 -/
private theorem botEq_17 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.injectiveAux_7 (by rw [map_bot (E.st.e ι), E.zEqW]; exact SMS.Sub.subEqBot10)
/-- 改写后证明交恒等式。 -/
private theorem algebraMapEq_42 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_inf (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.subE8 (fun _ => U) fun _ => V)
/-- 改写后证明并恒等式。 -/
private theorem injectiveMapSupEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_sup (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.sub10 (fun _ => U) fun _ => V)
/-- 改写后证明E.ext恒等式。 -/
private theorem evalEqEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveAux_7 (by rw [E.st.map, E.zEqW, E.zEqW, algebraMapEqMatrix, BasisProd.subE30])
/-- 改写后证明E.ext恒等式。 -/
private theorem comapSubmEq_51 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap t) = (E.ext κ U).comap (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveAux_7 (by rw [E.st.comap, E.zEqW, E.zEqW, algebraMapEqMatrix, submSystemEq_50])
/-- 用外延性验证秩恒等式。 -/
private theorem keySumConstEq {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FMS.rank (E.ext ι U) =
    FMS.rank U := by
  have h := E.st.logAbs (E.ext ι U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ cardPos.ne' h).symm
/-- 改写后证明RLat.rkDist恒等式。 -/
private theorem reprEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    RLat.rkDist (E.ext ι U) (E.ext ι V) = RLat.rkDist U V := by
  rw [RLat.rkDist, RLat.rkDist, ← E.injectiveMapSupEq, ← E.algebraMapEq_42, FMS.subCardEq, FMS.subCardEq,
      FMS.subCardEq,
    FMS.subCardEq, E.keySumConstEq, E.keySumConstEq]
/-- 改写后证明S.map的上界。 -/
private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact S.1.smul_mem c hx
/-- 化简后证明和式恒等式。 -/
private theorem reprEq_26 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2
/-- 逐点验证E.ext恒等式。 -/
private theorem matrixEqS_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (mat255 E.b ι) = S := by
  refine E.injectiveAux_7 ?_
  rw [E.st.map, E.zEqW]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hvAux, rfl⟩
    have key : APF.arAct A.M.W (funcGtCardEq E.b (mat255 E.b ι)) v =
        ∑ m, APF.arAct A.M.W (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arEqSum, Finset.sum_apply, funcGtCardEq, mat255, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrixLeS_2 _ S)
    exact hle ⟨_, SMS.Sub.smsIff.1 hvAux m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SMS.Sub.smsIff.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arEqSum, funcGtCardEq, mat255, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), reprEq_26, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
/-- 用归纳法证明SMS.GeneratedBy。 -/
private theorem submSystemFinrank {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SMS.GeneratedBy E.B.stepSubsps ι S) :
    SMS.GeneratedBy A.stepSubsps (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.zEqW]
    exact SMS.GeneratedBy.prodSubms fun _ => SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _
/-- 用归纳法证明SMS.GeneratedBy。 -/
private theorem submSystem_3 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SMS.GeneratedBy A.stepSubsps ι U) :
    SMS.GeneratedBy E.B.stepSubsps ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.botEq_17]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [E.algebraMapEq_42]; exact a.inf b
  | sup _ _ a b => rw [E.injectiveMapSupEq]; exact a.sup b
  | map t _ a => rw [E.evalEqEq_2]; exact a.map _
  | comap t _ a => rw [E.comapSubmEq_51]; exact a.comap _
/-- 用外延性验证所需的S'存在。 -/
private theorem smsStrictBd {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SMS.GeneratedBy E.B.stepSubsps ι S' ∧ RLat.rkDist S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (mat255 E.b ι), (E.submSystem_3 hY).map _, ?_⟩
  calc RLat.rkDist S ((E.ext _ Y).map (mat255 E.b ι))
      = RLat.rkDist ((E.ext _ (E.st.e ι S)).map (mat255 E.b ι))
          ((E.ext _ Y).map (mat255 E.b ι)) := by
        rw [E.matrixEqS_3]
    _ ≤ RLat.rkDist (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FMS.subBd7 _ _ _
    _ = RLat.rkDist (E.st.e ι S) Y := E.reprEq _ _
    _ < ε := hd
end NumberFieldBasisFinrankActData
/-- 由E.submSystem_3推出SubCondCond。 -/
theorem submSystem_10 : SubCondCond := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.submSystemFinrank h, fun _ _ _ h => E.submSystem_3 h, fun _ _ S ε hε =>
      E.smsStrictBd S ε hε⟩
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding modularCard
open scoped nonZeroDivisors
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明minkowskiBound恒等式。 -/
private lemma minkowskiBoundEqENNReal (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]
/-- 由minkowskiBound构造minkowskiBoundToReal。 -/
private noncomputable def minkowskiBoundToReal (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1
/-- 由线性关系推出minkowskiBoundToReal至少为一。 -/
private lemma oneBound_144 : 1 ≤ minkowskiBoundToReal 𝔽 := by
  unfold minkowskiBoundToReal
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]
/-- 由Algebra.norm推出Algebra.norm的上界。 -/
private lemma normBoundAux_11 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this
/-- 由多项式不等式推出所需的y存在。 -/
private lemma yNeHouse {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (minkowskiBoundToReal 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with hXEq_2
  have hN : 1 ≤ N := normBoundAux_11 hx
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with htdef
  have ht0Aux : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, hXEq_2]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowskiBoundEqENNReal, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow ht0Aux, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ ht0Aux] at this
    exact this.le
/-- 由线性关系推出幂恒等式。 -/
private lemma powEqMul_28 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, powEqMul_28 χ hmul ha k]
      push_cast
      ring
/-- 改写后证明intHt恒等式。 -/
private lemma logEq_20 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : intHt q = Real.log |(q : ℝ)| := by
  rw [intHt, max_eq_right hq]
/-- 用反证法证明秩的上界。 -/
private lemma normFinrankBound (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (hbdAux : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * localHeight a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * normFinrank a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := normBoundAux_11 ha
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have diffExp : normFinrank a = Real.log N / d := by
    rw [normFinrank, logEq_20 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := yNeHouse (pow_ne_zero k ha)
    have hz0Aux : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) hz0Aux, powEqMul_28 χ hmul ha k]
      linarith [(hbdAux z hz0Aux).1]
    have integerAux_15 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [integerAux_15] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have honeA : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : localHeight y ≤ (Real.log M + k * Real.log N) / d := by
      rw [localHeight]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le honeA hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (hbdAux y hy0).2
    have h4 : c * localHeight y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [diffExp]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith
/-- 清分母后证明该结论。 -/
theorem normNormNeZeroIff : NumberFieldNormFinrankCond_2 := by
  intro 𝔽 _ _ χ c C hc hmul hbdAux hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have hn0Aux : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := normBoundAux_11 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have hDPos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hb0Aux : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact hn0Aux hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hDPos).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ hn0Aux h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha hb0Aux, ← hb, hint n hn0Aux, logEq_20 hN]
  have hMinkowskiBound := normFinrankBound χ c C hc hmul hbdAux hb0Aux
  have hLeRflEq_11 := normFinrankBound χ c C hc hmul hbdAux ha
  have hlb : normFinrank b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [normFinrank, hnb, logEq_20 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : normFinrank a = Real.log |(n : ℝ)| / d := by
    rw [normFinrank, ← hn, logEq_20 hN]
  rw [hlb] at hMinkowskiBound
  rw [hla] at hLeRflEq_11 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hDPos
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hMinkowskiBound
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm hLeRflEq_11
  linarith
end Arithmetic.AllDegreesForm
end

/- P.M39091 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 用归纳法证明幂恒等式。 -/
theorem powEqFinsupp_2 {σ : Type} (c : σ → ℕ) (a : ProjH (fun _ : σ => n)) :
    idlEqP p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    simp only [idlEqP, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [idlEqP, Finsupp.weight_single, natBd, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
/-- 改写后证明属于smDep。 -/
theorem qMemSubmDep_14 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : psIdl K (fun _ : σ => n)}
    (h : Q ∈ (WVD.mvP14 K fun v : inrE (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ smDep p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [WVD.finsupp2] at h1
  have h2 : ((Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), powEqFinsupp_2]
  exact mul_le_mul_of_nonneg_right h2 hp.le
/-- 用归纳法证明乘积恒等式。 -/
theorem finsuppEq_44 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring
/-- 用归纳法证明Finsupp.weight为零。 -/
theorem finsuppEqZero_4 {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]
/-- 用归纳法证明Finsupp.weight恒等式。 -/
theorem finsuppEq_61 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp
variable {ι φ : Type} {s : ℕ}
/-- 定义inrAux_21的取值规则。 -/
def inrAux_21 : ArithCarrier ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem wittVectorCastRingHom (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WVD.AnalyticAtH (p := p) (WVD.mvP14 K u) 0 m (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* psIdl K (fun _ : ArithCarrier ι φ s => n))]
  exact WVD.mvPMem u _
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem aevalEqGtInl (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem wittVector_89 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittVector_26, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
/-- 由整数约束推出WVD.AnalyticAtH。 -/
theorem wittVectorUnfold (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (kkA m : ℕ)
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    WVD.AnalyticAtH (WVD.mvP14 K u) (((n : ℤ) - 1) * γ) m (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA) := by
  unfold wittVector_5
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((wittVectorCastRingHom u m _).mul (hν.pow i)).ofeqA (zero_add _)).mono (WVD.monotoneMvP u)
    (mul_le_mul_of_nonneg_right hi' hγ)
/-- 由hx.mul推出属于WVD.mvP14。 -/
theorem aevalEqInl_8 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (integerAux_31 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (kkA j : ℕ) (hx : WVD.AnalyticAtH (WVD.mvP14 K u) integerAux_31 j (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)))
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ j (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n kkA).coeff j ∈
      (WVD.mvP14 K u).F ((integerAux_31 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (wittVectorUnfold u hγ kkA j hν)) j le_rfl
/-- 由定义得aevalEqInl_3恒等式。 -/
theorem aevalElimInr_2 (k : ℕ) (τ : ι → ℝ) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ = aeval fun v : inrE (fun _ : ι => n) =>
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) * wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff
          v.1.2 := rfl
/-- 由aeval_X推出aevalEqInl_3恒等式。 -/
theorem elimInrAevalEq (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : inrE (fun _ : ι => n))) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n (zilberHeights n k τ l)).coeff j :=
  aeval_X _ _
/-- 改写后证明属于WVD.mvP14。 -/
theorem monomialFinsupp (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (G : inrE (fun _ : ι => n) → ℤ)
    (hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F (G v))
    (a : ProjH (fun _ : ι => n)) (c : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WVD.mvP14 K u).F (Finsupp.weight G a) := by
  rw [aevalElimInr_2]
  have hC : ∀ c : K, algebraMap K (psIdl K (fun _ : ArithCarrier ι φ s => n)) c ∈ (WVD.mvP14 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem u c
  exact WVD.MulSubgroups.mvPLeSupp (WVD.mvP14 K u) (WVD.monotoneMvP u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])
/-- 改写后证明属于WVD.mvP14。 -/
theorem asSumMapSum_2 (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ 0) (P : psIdl K (fun _ : ι => n)) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ (WVD.mvP14 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F ((fun _ => 0) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by simp))
      (aevalEqInl_8 u 0 le_rfl v.1.1 _ v.1.2
        (aevalEqGtInl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (wittVector_89 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := monomialFinsupp k τ u _ hG a (P.coeff a)
  rwa [finsuppEqZero_4] at h
/-- 整理多项式得属于smDep。 -/
theorem monomialSubmDep (k : ℕ) (τ : ι → ℝ) (padicIntDistinct : ArithCarrier ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, padicIntDistinct (Sum.inl l) ≤ c l) (hg : padicIntDistinct evalIff5 ≤ g) (a : ProjH (fun _ : ι => n)) (c₀ : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ smDep p _ K (fun l => (padicIntDistinct l : ℝ))
      (idlEqP p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ := fun v => ((padicIntDistinct v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F
        ((fun v : inrE (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by push_cast; ring))
      (aevalEqInl_8 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aevalEqGtInl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (wittVector_89 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := qMemSubmDep_14 padicIntDistinct (monomialFinsupp k τ u _ hG a c₀)
  rw [finsuppEq_44, WVD.finsupp2, WVD.finsupp2] at h
  refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans (le_of_eq ?_)
  have subalgebraAux_29 := powEqFinsupp_2 (p := p) c a
  have AevalCond_6 := powEqFinsupp_2 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -subalgebraAux_29 - ((n : ℝ) - 1) * AevalCond_6
/-- 由整数约束推出系数为一。 -/
theorem wittVector_79 (hn : 0 < n) (kkA : ℕ) :
    (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = 1 := by
  let c₀ : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) →+* psIdl K (fun _ : ArithCarrier ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (wittVector_26 p K n) = 0 := by simp [c₀, wittVector_26]
  have e : (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = c₀ (wittVector_5 p K n kkA) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, wittVector_5, map_sum, Finset.sum_range_succ']
  simp [hν]
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqElimInr_6 {σ : Type} (hn : 0 < n) (l : σ) :
    (aevalId p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE (fun _ : σ => n)) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos hn
/-- 改写后证明aevalEqInl_3恒等式。 -/
theorem grpOverRename_2 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (aevalEqInl_3 (s := s) (φ := φ) p K n k τ).comp (grpOver p (fun _ : ι => n) K) =
      (grpOver p (fun _ : ArithCarrier ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : aevalEqInl_3 (s := s) (φ := φ) p K n k τ ((aevalId p (fun _ : ι => n) K l).coeff 0) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (aevalEqEqElimInr_6 hn l)).trans (elimInrAevalEq k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, wittVector_79 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, e]
end
open Classical in
/-- 由线性关系推出该结论。 -/
theorem castPosOut : PrimeRestrictSupportCond := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = tendstoAtTop n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WVD.mvPIffSupp.1 h b hb
    rw [finsuppEq_61] at h1
    show b (tendstoAtTop n hn) = 0
    omega
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((inrAux_21 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [inrAux_21])
      (fun j hj => by simp [inrAux_21, evalIff5]) P
    have h' := qMemSubmDep_14 inrAux_21 h
    have hω : ∀ l, algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) l ≤ (inrAux_21 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [algebraicIndependent_2, inrAux_21]
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans
        ((depIffSupp.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, inlInr_3 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (inlInr_14 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [inlInr_3, inlInr_14]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K
        (fun l => (inlInr_14 n k τ l : ℝ))
        (idlEqP p (fun l => (zilberHeights n k τ l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmDep (s := s) (φ := φ) (p := p) (K := K) k τ (inlInr_14 n k τ)
          (zilberHeights n k τ) 1
        (fun l => le_rfl) (by simp [inlInr_14, evalIff5]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans ((depIffSupp.1 h b hb).trans ?_)
    exact add_le_add (depIffSupp.1 he a ha) (mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K 1
        (idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmDep (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans ?_
    calc idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a = n * idlEqP p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (grpOverRename_2 hn k τ) _
end Arithmetic.E.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
namespace IsWeightedHomogeneousOneWeighted
section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)
/-- 用幂运算定义inlInr_46。 -/
def inlInr_46 (v : inrE (fun _ : ArithCarrier ι φ s => n)) : ℤ := ((inlInr_14 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
/-- 由inlInr_46构造dep18。 -/
def dep18 : WVD.MulSubgroups (psIdl K (fun _ : ArithCarrier ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (inlInr_46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : psIdl K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqDep_3 (a : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    Finsupp.weight (inlInr_46 p n k τ) a = (dep3 p n k τ a : ℤ) := by
  rw [dep3, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [inlInr_46]
/-- 改写后证明属于submAux_111。 -/
theorem fMemSubm {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} {N : ℕ}
    (h : F ∈ (dep18 p K n k τ).F N) : F ∈ submAux_111 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submAux_111, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsuppEqDep_3] at h'
  exact_mod_cast h'
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depAevalEq (l : ArithCarrier ι φ s) (m : ℕ) :
    WVD.AnalyticAtH (dep18 p K n k τ) (inlInr_14 n k τ l) m (aevalId p (fun _ : ArithCarrier ι φ s => n) K l) := by
  intro j _
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (inlInr_46 p n k τ) (⟨(l, j), h⟩ : inrE (fun _ : ArithCarrier ι φ s =>
      n)) using 1
    simp [inlInr_46]
  · exact zero_mem _
/-- 由整数约束推出和式恒等式。 -/
theorem finsuppWeight_9 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (zilberHeights n k τ) a ≤ E) :
    Finsupp.weight (inlInr_14 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s)
          (E - Finsupp.weight (zilberHeights n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • zilberHeights n k τ l) + (E - Finsupp.weight (zilberHeights n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega
/-- 改写后证明属于S.support。 -/
theorem supportEqFinsupp_2 (S : ArithCarrier ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (inlInr_14 n k τ v : ℤ) = (Finsupp.weight (inlInr_14 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end
section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WVD.AnalyticAtH Φ (γ v) m (f v)) :
    WVD.AnalyticAtH Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WVD.AnalyticAtH.ackMem
  | insert v t hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end
end IsWeightedHomogeneousOneWeighted
end Arithmetic.E.IsPoslyHomog
end
end
end
