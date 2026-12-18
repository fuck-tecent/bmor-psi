import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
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

/- P.M96186 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA CAT0
namespace PlaceMatrixCond
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem addEqNegAddRevEq {L : Type*} [CRL L] (u w : L2F L) : ((APF.RMA.box (u) (w))).negShift = (APF.RMA.box (u.negShift) (w.negShift)) := by
  symm
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_539 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 由线性关系推出距离的上界。 -/
theorem distBound_248 {x x' : L2F 𝔏} {c : ℝ} (h : v.b x' (v.isUnitIffEval x) - cPair x.negShift x'.negShift ≤ c)
    (h' : v.b x (v.isUnitIffEval x') - cPair x'.negShift x.negShift ≤ c) :
    dist x.negShift x'.negShift ^ 2 - 6 * c - 4 * (radius x.negShift * √c) ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2 := by
  have short : ∀ y z, dist (v.isUnitIffEval y) (v.isUnitIffEval z) ≤ dist y.negShift z.negShift := fun y z => (v.intgIdL y z).1
  have two : ((APF.RMA.box (x) ((2 : ℝ≥0) • x'))).negShift = (APF.RMA.box (x.negShift) ((2 : ℝ≥0) • x'.negShift)) := by
    rw [addEqNegAddRevEq, L2F.eqNeSimpEq]
  have hMatrixEqBy_27 : cPair x.negShift x'.negShift + 2 * radius x'.negShift ^ 2 ≤ cPair x'.negShift ((APF.RMA.box (x.negShift) ((2 : ℝ≥0) • x'.negShift))) := by
    have := matBd x'.negShift x.negShift ((2 : ℝ≥0) • x'.negShift)
    rwa [matE2, matEqPow, matE, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.isUnitIffEval ((APF.RMA.box (x) (x')))) (v.isUnitIffEval x) ≤ radius x'.negShift := E.ValMvP.distBound_93 v x x'
  have d₁₂ : dist (v.isUnitIffEval ((APF.RMA.box (x) (x')))) (v.isUnitIffEval ((APF.RMA.box (x) ((2 : ℝ≥0) • x')))) ≤ radius x'.negShift := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.negShift = (APF.RMA.box (x'.negShift) (x'.negShift)) := by
      simpa only [one_smul, one_add_one_eq_two] using (add5 1 1 x'.negShift).symm
    rw [two, addEqNegAddRevEq, e]
    simpa only [dist_self, zero_add, dist4] using distBd x.negShift x'.negShift x.negShift
        ((APF.RMA.box (x'.negShift) (x'.negShift)))
  have hDistEqBy_21 : radius x'.negShift ^ 2 - 2 * (c / 2) ≤
      (dist (v.isUnitIffEval x) (v.isUnitIffEval ((APF.RMA.box (x) ((2 : ℝ≥0) • x')))) / 2) ^ 2 := by
    refine powBoundAux_539 ?_
    have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v x' (v.isUnitIffEval x) (v.isUnitIffEval ((APF.RMA.box (x) ((2 : ℝ≥0) • x')))))).1
    have low := (v.matEqDist x' ((APF.RMA.box (x) ((2 : ℝ≥0) • x')))).1
    rw [two] at low
    linarith
  have opTgt : dist (v.isUnitIffEval ((APF.RMA.box (x) (x')))) (mid (v.isUnitIffEval x) (v.isUnitIffEval ((APF.RMA.box (x) ((2 : ℝ≥0) • x'))))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((distBd20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have signE : radius x.negShift ^ 2 - 2 * (c + radius x.negShift * √c) ≤
      dist (v.isUnitIffEval x') (mid (v.isUnitIffEval x) (v.isUnitIffEval ((APF.RMA.box (x) ((2 : ℝ≥0) • x'))))) ^ 2 := by
    refine powBoundAux_539 ?_
    have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v x (v.isUnitIffEval x') (v.isUnitIffEval ((APF.RMA.box (x) (x')))))).1
    have low := (v.matEqDist x ((APF.RMA.box (x) (x')))).1
    have sup := matBd x.negShift x.negShift x'.negShift
    have triA := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.isUnitIffEval x') (v.isUnitIffEval ((APF.RMA.box (x) (x')))) _).trans
      (add_le_add le_rfl opTgt)) (valNN x.negShift)
    rw [addEqNegAddRevEq] at low
    rw [matEqPow] at sup
    rw [matE] at h'
    linarith
  have side : dist (v.isUnitIffEval x') (v.isUnitIffEval ((APF.RMA.box (x) ((2 : ℝ≥0) • x')))) ^ 2 ≤
      radius x.negShift ^ 2 + radius x'.negShift ^ 2 + 2 * cPair x.negShift x'.negShift := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, intIoi, powEqMat, val3, matE2, NNReal.coe_ofNat]
    linarith
  have cn := distBd20 (v.isUnitIffEval x) (v.isUnitIffEval ((APF.RMA.box (x) ((2 : ℝ≥0) • x')))) (v.isUnitIffEval x')
  rw [intIoi, dist_comm]
  linarith
end PlaceMatrixCond
/-- 由线性关系推出该结论。 -/
theorem leTransSubNonneg : HeightTransferCond_18 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.matEqDist x x').1)
      (matE x.negShift x'.negShift ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • ((APF.RMA.box (x) (x')))).negShift = mid x.negShift x'.negShift := by
    rw [L2F.eqNeSimpEq, PlaceMatrixCond.addEqNegAddRevEq, midId, one_div]
  have mulReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • ((APF.RMA.box (x) (x'))))) (v.isUnitIffEval x) ≤ 1 / 2 * dist x.negShift x'.negShift := by
    refine (v.intgIdL _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist13 _ _ mulReal]
  have d₂ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • ((APF.RMA.box (x) (x'))))) (v.isUnitIffEval x') ≤ (1 - 1 / 2) * dist x.negShift x'.negShift := by
    refine (v.intgIdL _ _).1.trans_eq ?_
    rw [mean, mid, dist16 _ _ mulReal]
  have opTgt : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • ((APF.RMA.box (x) (x'))))) (mid (v.isUnitIffEval x) (v.isUnitIffEval x')) ≤
      √(2 * c + radius x.negShift * √c) := by
    refine Real.le_sqrt_of_sq_le ((distBd20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := PlaceMatrixCond.distBound_248 v h h'
    linarith
  have mat170 := v.distZero T (v.isUnitIffEval x) (v.isUnitIffEval x') _ mulReal
  have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • ((APF.RMA.box (x) (x')))))
      (mid (v.isUnitIffEval x) (v.isUnitIffEval x')))).1
  have := mul_le_mul_of_nonneg_left opTgt (valNN T.negShift)
  rw [mid] at evalBd this
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits modularCard
open Arithmetic.E (sm16 saMvP submAux_21)
namespace SubmCond_15
variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]
/-- 化简后证明saMvP。 -/
theorem arithAllDegreesForm_14 {τ : Type} (Z : τ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 化简后证明TopBotCond。 -/
theorem elimGt_14 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCond (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (inlInr_4 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [natDeg, Fintype.sum_sum_type, inlInr_4]
/-- 化简后证明TopBotCond。 -/
theorem elimGt_28 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCond (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (inlInr_4 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [natDeg, Fintype.sum_sum_type, inlInr_4]
/-- 逐点验证MatrixCond_2。 -/
theorem matrixCond_42 {A : SmMask} (P : A.prodMes) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl)
    (hw : MatrixCond_2 P w) (hw' : MatrixCond_2 P w') : MatrixCond_2 P (inlInr_4 w w') := by
  unfold MatrixCond_2 OrthonormalCond at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (ResGeo.PFC (P.1 : ℕ))
    (ResGeo.PFC (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, inlInr_4]
end SubmCond_15
/-- 逐点验证该结论。 -/
theorem hZMatrixCond : HeightTransferCond_17 := by
  intro finishAux_4 finishAux_3 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hZImpl hZ' h
    h' ht
  have hF := SubmCond_15.matrixCond_42 P w w' h.1 h'.1
  have existsMatrixPts : ∀ {τ : Type} [Fintype τ] (X : τ → sm16), submAux_21 1 X = X :=
    fun X => funext fun _ => ResGeo.ILeSqLe.locEqZ2 _
  have hl : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inl) a y e p := by
    have := (finishAux_3 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hZImpl
      (by rw [existsMatrixPts]; exact SubmCond_15.arithAllDegreesForm_14 Z) (SubmCond_15.elimGt_14 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inr) a' y' e' p := by
    have := (finishAux_3 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [existsMatrixPts]; exact SubmCond_15.arithAllDegreesForm_14 Z') (SubmCond_15.elimGt_28 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishAux_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishAux_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (finishAux_3 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : inlInr_5 a (0 : σ' × Fin n → ℝ≥0) + inlInr_5 0 a' = inlInr_5 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [inlInr_5]
  rwa [hw] at hsum
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由线性关系推出商的上界。 -/
private theorem logBound_436 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (LiftData.finInf z) ∧
      z - Real.log (LiftData.finInf z) ≤ z / 2 + Real.log 2 := by
  have hm : LiftData.finInf z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ LiftData.finInf z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have subringEq_57 : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have hymCore : Real.exp (z / 2) < LiftData.finInf z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have diffExp : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) subringEq_57
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ LiftData.finInf z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith
/-- 验证基数的上界。 -/
private theorem cardMembershipLePow (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (LiftData.cardMembership x p z).card ≤ 2 ^ p
  | 0, z => by simp [LiftData.cardMembership]
  | p + 1, z => by
    simp only [LiftData.cardMembership]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (cardMembershipLePow x p _) (cardMembershipLePow x p _))
/-- 用归纳法证明幂的上界。 -/
private theorem zLePow {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ LiftData.cardMembership x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [LiftData.cardMembership, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ LiftData.cardMembership x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [LiftData.cardMembership, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := logBound_436 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'
/-- 清分母后证明该结论。 -/
theorem hzDivLeIff : HeightTransferDepCondCond_5 := by
  intro x p z hx hz
  refine ⟨cardMembershipLePow x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := zLePow hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp
end Arithmetic.AllDegreesForm.BigOperatorsLam
section
open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 用外延性验证对数的上界。 -/
private theorem padicValIntLeLog_2 (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'
/-- 由多项式不等式推出该结论。 -/
theorem bGtCont : ArithAllDegreesFormCond_35 := by
  intro finishAux_18 A n S₀ ξ colFun hκ cont
  obtain ⟨-, hcountA, -⟩ := finishAux_18 A.F
  choose s hs using hcountA
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      bGt := colFun
      W := S₀.W.sigma s
      pmin := S₀.pmin
      memOfValuationLeOne := S₀.memOfValuationLeOne
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      hValueNonneg_3 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      ratFuncSubmodule := S₀.ratFuncSubmodule
      TrdegOverCondition := S₀.TrdegOverCondition
      η := S₀.η
      one_le := S₀.one_le
      hValuePos_2 := S₀.hValuePos_2 },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hvAux := padicValIntLeLog_2 S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have hl2Aux := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have hv0Aux : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [SubRead.card, SmMask.dim, logRootDiscriminant]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA CAT0
namespace ElimLogCond
section Weights
variable {n : ℕ} (j : Fin n)
/-- 改写后证明subMemL恒等式。 -/
theorem subMembershipEq_31 (l : ℕ) : subMemL (fun i => arithAllDegreesForm_4 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [subMemL, Finset.sum_eq_single j (fun i _ h => by simp [arithAllDegreesForm_4, h]) (by simp)]
  simp [arithAllDegreesForm_4]
/-- 用外延性验证和式恒等式。 -/
theorem sumEqSub_6 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
/-- 由整数约束推出subMemL恒等式。 -/
theorem subMembershipEqAdd_2 (l : ℕ) : subMemL (fun i => arithAllDegreesForm_4 j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [subMemL, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [arithAllDegreesForm_4, if_true]; split_ifs <;> rfl, sumEqSub_6 j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
/-- 由整数约束推出SubMem。 -/
theorem lamBound_6 : SubMem (fun i => arithAllDegreesForm_4 j (false, i)) fun i =>
    arithAllDegreesForm_4 j (true, i) := fun l => by
  simp only [subMembershipEq_31, subMembershipEqAdd_2]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
/-- 整理多项式得差恒等式。 -/
theorem subEqCard3 (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ
        (fun i => arithAllDegreesForm_4 j (true, i)) = κ := by
  rw [Ultralimits.eNNRealLeMetric, Ultralimits.eNNRealLeMetric, Finset.sum_eq_single j (fun i _ h => by simp [arithAllDegreesForm_4, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [arithAllDegreesForm_4, if_true]; split_ifs <;> simp, sumEqSub_6 j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [arithAllDegreesForm_4]
    ring
  · simp [arithAllDegreesForm_4, Nat.eq_zero_of_not_pos h]
/-- 由线性关系推出S.κ的上界。 -/
theorem sumBound_41 {A : SmMask} (S : SubRead A n) :
    S.κ ≤ valLtOne S (arithAllDegreesForm_4 j) 0 ^ 2 ∧ valLtOne S (arithAllDegreesForm_4 j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (arithAllDegreesForm_4 j q : ℝ)) ^ 2 := by
  have mvPA := S.hValueNonneg_3
  have g0A : ∀ x y, 0 ≤ cardEqT Bool n S.κ x y := fun x y => by unfold cardEqT; split_ifs <;> positivity
  have g1 : ∀ x y, cardEqT Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold cardEqT
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ mvPA
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (arithAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithAllDegreesForm_4 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g0A x y)) (NNReal.coe_nonneg _)
  simp only [valLtOne, sections, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (arithAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithAllDegreesForm_4 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [arithAllDegreesForm_4, cardEqT, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left mvPA (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (arithAllDegreesForm_4 j x).coe_nonneg (arithAllDegreesForm_4 j y).coe_nonneg)
    linarith
end Weights
/-- 逐点定义finsuppEqAdd。 -/
def finsuppEqAdd {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
/-- 逐点定义shift。 -/
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
/-- 按条件分段定义ncardCard。 -/
def ncardCard {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹
/-- 逐点验证TopBotCond。 -/
theorem shiftGt_3 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    TopBotCond (fun v => v + shift N v) (finsuppEqAdd w 0) (finsuppEqAdd w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [natDeg, finsuppEqAdd, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
/-- 用外延性验证Matrix.of恒等式。 -/
theorem matrixEq_285 {A : SmMask} {𝒜 : Type} (P : A.prodMes) (w : 𝒜 → A.psIdl) (s : A.psIdl) :
    (Matrix.of fun α l => P.2 (finsuppEqAdd w s α l)) =
      matrixAux_83 (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (finsuppEqAdd w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [finsuppEqAdd, matrixAux_83]
/-- 整理多项式得和式恒等式。 -/
theorem sumEqAdd_5 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
/-- 整理多项式得和式恒等式。 -/
theorem minEqQ (K : ℕ) : ∑ v : Fin (K + 2), (ncardCard v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold ncardCard; split_ifs <;> simp, sumEqAdd_5]
  ring
/-- 清分母后证明幂的上界。 -/
theorem powLeDist_5 (mulReal : MetricSpaceDistCond) {X : Type} [MetricSpace X] [RMA X] [CAT0 X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, radius (z v) = r) (hy : ∀ v, radius (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sumEqAdd_5]
    field_simp
    ring
  · have triA := dist_triangle (u v) (ncardCard v • y v) (z v)
    have hu := hu v
    unfold ncardCard at triA hu
    split_ifs at triA hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at triA hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) tendstoGtAtTop.le
    · have := mulReal (y v) (z v) r e (hz v) (hd v) tendstoGtAtTop he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) tendstoGtAtTop.le
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBd15 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (mvPA : 0 ≤ k) (e0 : 0 ≤ e) (valueNeZero_21 : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (EvalEvalCondition : 0 ≤ G) (submonoidAux : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg mvPA (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos valueNeZero_21)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) mvPA
end ElimLogCond
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end

/- P.M41164 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
open Arithmetic.AllDegreesForm.BigOperatorsLam.ElimLogCond NumberField modularCard
namespace TopBotCond_2
section Pair
variable {A : SmMask} {P : A.prodMes} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : WittField P.1}
  {u y z : Fin (K + 2) → (A.rkBd P).M.F}
  {x z' : (A.rkBd P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) ≤ 1)
include hd hu hx
/-- 由线性关系推出和式的上界。 -/
theorem distLeAdd_22 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => ncardCard v • z v) (onePointSubfield_2 t))
      ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have evalBd := (distBd22 P.1 (N := fun v => oneCl (N v : ZMod P.1))
      (PrimesMass.injGtMod.comp inj) u
    (fun v => ncardCard v • z v) (onePointSubfield_2 t)).1
  have sum : ∑ v, dist (u v) (ncardCard v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triA := dist_triangle (u v) (ncardCard v • y v) (ncardCard v • z v)
      rw [RMA.distE] at triA
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBd.trans sum)) exact).trans_eq
      (by ring))
/-- 由线性关系推出幂的上界。 -/
theorem powLeMul_20 (mulReal : MetricSpaceDistCond) {r ρ μ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, radius (y v) = ρ)
    (hz : ∀ v, radius (z v) = r) (hr : radius z' = r) (mean : z'.mom1 = 0)
    (evalEqMap : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ radius x.negShift * r := by
  have hm : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have oneInf := powLeDist_5 mulReal tendstoGtAtTop he hz hy hd hu
  have opTgt := matLeDist z' (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) x
  have cs := (abs_le.1 (matLeMul x.negShift z'.negShift)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2F.rBd2 hm _).trans_eq hr) (valNN x.negShift)
  rw [L2F.matE23 hm, mean, mul_zero, sub_zero, matE] at cs
  rw [hr, dist_comm, matE] at opTgt
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end Pair
variable {A : SmMask}
/-- 改写后证明A.reduceFil恒等式。 -/
theorem res6 (P : A.prodMes) (y : A.M.F) : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
  rw [L2F.negShift, L2F.negShift, SmMask.resE2, SmMask.res9]
/-- 由线性关系推出cPair的上界。 -/
theorem matrixBound_66 (P : A.prodMes) {y y' : A.M.F} {z z' : (A.rkBd P).M.F} {e : ℝ}
    (h : dist (A.reduceFil P y) z ≤ e)
    (h' : dist (A.reduceFil P y') z' ≤ e) (mean : z.mom1 = 0) : cPair y.negShift y'.negShift ≤
        cPair z' z + (radius y.negShift + radius z') * e := by
  have hm : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have red := SmMask.matBd4 P y.negShift y'.negShift
  have a := matLeDist (A.reduceFil P y.negShift) (A.reduceFil P y'.negShift) z'.negShift
  have b := matLeDist z'.negShift (A.reduceFil P y.negShift) z.negShift
  rw [SmMask.res3, matE _ z'.negShift] at a
  rw [L2F.matE23 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((L2F.distBd2 hm _ _).trans h') (valNN y.negShift)
  have b' := mul_le_mul (L2F.rBd2 hm z') ((L2F.distBd2 hm _ _).trans h) dist_nonneg
      (valNN z')
  rw [← res6] at a' b'
  linarith
/-- 由线性关系推出所需的y'存在。 -/
theorem isIrreducibleGt {y : A.M.F} {ρ : ℕ} (fin : A.IsFinGenerated y) (lab : BinFm.IntStep y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.FamInter ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤ 2 := by
  unfold ncardCard
  split_ifs
  · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, opTgt⟩ := A.suppLeDist fin lab.exComputableCase 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, opTgt⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
/-- 由线性关系推出所需的m存在。 -/
theorem powPos_2 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]
/-- 用外延性验证Function.Injective。 -/
theorem injectiveGtZMod_2 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)
/-- 由多项式不等式推出乘积不等。 -/
theorem castAux_17 {s : A.psIdl} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.psIdl) * (Q : A.psIdl) : A.psIdl) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end TopBotCond_2
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
variable {A : SmMask} {n : ℕ} (L : LiftData A n)
/-- 由Nat.cast_nonneg推出L.x非负。 -/
private theorem valueNonneg_247 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2
/-- 由线性关系推出L.J非负。 -/
private theorem valueNonneg_113 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]
/-- 由线性关系推出乘积的上界。 -/
private theorem mulBoundAux_145 (hU : L.FieldEqSubmatrixCond) : 3 * L.x ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hmarkedCore : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]
/-- 由线性关系推出L.κ₁非负。 -/
private theorem valueNonneg_225 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold LiftData.κ₁
  linarith
/-- 由valueNonneg_113推出L.logA非负。 -/
private theorem logNonneg_7 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  have := valueNonneg_113 L hU
  unfold LiftData.logA
  positivity
/-- 由线性关系推出L.Lift。 -/
private theorem monotoneLift (hB : BaseLiftCond) (hU : L.FieldEqSubmatrixCond) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := valueNonneg_113 L hU
    unfold LiftData.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc
/-- 改写后证明MatrixCond_2。 -/
private theorem unfoldLinearIndependentUniqueIffGt (P : A.prodMes) : MatrixCond_2 P fun _ _ : Unit => (1 : A.psIdl) := by
  unfold MatrixCond_2 OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this
/-- 由整数约束推出乘积的上界。 -/
private theorem addLeMul_10 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega
/-- 由整数约束推出幂的上界。 -/
private theorem powBd35 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring
/-- 由整数约束推出幂的上界。 -/
private theorem finsuppLeCard (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring
/-- 用归纳法证明L.Lift。 -/
private theorem cardMembershipGtSingle (hB : BaseLiftCond) (hD : LiftSingleCond) (hU : L.FieldEqSubmatrixCond) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := valueNonneg_247 L hU
  have hκ := valueNonneg_225 L hU
  induction p with
  | zero =>
    intro _ z j hz _ coreAux_95
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ LiftData.cardMembership L.x 0 z := by simp [LiftData.cardMembership]
    have hb := (hB L hU).1 z (by linarith) (coreAux_95 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact monotoneLift L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ coreAux_95
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have hValuationEqBy_5 := mulBoundAux_145 L hU
    have hpowA : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) hpowA
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((LiftData.finInf z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have diffExp : Real.log (LiftData.finInf z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (LiftData.finInf z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hLogNonneg : 0 ≤ Real.log (LiftData.finInf z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      coreAux_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z)) (fun _ _ : Unit => (1 : A.psIdl))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (LiftData.finInf z)) i (by linarith) (by linarith)
        fun z' hz' =>
          coreAux_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have hstepA := addLeMul_10 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (powBd35 p j)
    have hUc := le_trans (finsuppLeCard (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans hstepA hUc) ih₁ ih₂
    exact monotoneLift L hB hU le_rfl hstepA hd
/-- 逐点验证cardIffValuationEq为零。 -/
private theorem arithAllDegreesForm_65 : cardIffValuationEq (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [cardIffValuationEq]
/-- 逐点验证和式恒等式。 -/
private theorem singleSingleApply (k : ℕ) (hk : k < n) :
    cardIffValuationEq (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [cardIffValuationEq, Pi.single_apply, Fin.ext_iff]
/-- 由线性关系推出该结论。 -/
theorem valueNonnegLeTrans : CardCondHeightTransferCond_3 := by
  intro hB hD A n L hU p z hN hp hz hzJ coreAux_95 j hj
  have hx := valueNonneg_247 L hU
  have hJA := valueNonneg_113 L hU
  have hz0Aux : 0 ≤ z := le_trans (by positivity) hz
  have hPowLeJ_5 := logNonneg_7 L hU
  unfold LiftData.CosDist
  rcases Nat.eq_zero_or_pos j with rfl | hjposCore
  · rw [arithAllDegreesForm_65]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl))).1
      fun P => unfoldLinearIndependentUniqueIffGt P
    refine monotoneLift L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logA := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [singleSingleApply k hk]
    have h := cardMembershipGtSingle L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ coreAux_95
    refine monotoneLift L hB hU ?_ (finsuppLeCard p ⟨k, hk⟩) h
    have hknAux : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have short3 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast short3
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul hknAux hzJ hz0Aux (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC hJA
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have keyA := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logA =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.logA
      ring
    rw [e1, e2]
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
namespace ArithCond_8
variable {A : SmMask} {n : ℕ}
/-- 改写后证明BinFm.IntStep。 -/
theorem supportMonomial_30 (U : A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num),
    L2F.stepEqBot3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
/-- 改写后证明A.D恒等式。 -/
theorem mulEq_426 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.natAbsEqMul2 (N : ℝ≥0) 0 y
  rw [L2F.natAbsEqX] at e
  rw [e, NNReal.coe_natCast]
/-- 改写后证明radius恒等式。 -/
theorem isoEqEq3 (g : APF.Ultralimits.sgEquiv) (y : A.M.F) : radius (A.toGsGeo.actFil g y).negShift = radius y.negShift := by
  have e : (A.toGsGeo.actFil g y).negShift = A.toGsGeo.actFil g y.negShift := by
    rw [L2F.negShift, A.toGsGeo.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (A.toGsGeo.isoAux2 g).dist_eq y.negShift 0,
    A.toGsGeo.exFilter]
end ArithCond_8
namespace RealDep.LamLowDepData
variable {A : SmMask} {n : ℕ} {K : RealDep A n} (h : K.LamLowDepData)
include h
/-- 由trans推出K.S.lamBinEnt的上界。 -/
private theorem divLeSelfValuePosLe_2 : K.S.lamBinEnt ≤ K.D₀ :=
  h.lamBinEnt.trans ((div_le_self h.valuePos_3.le (h.oneLeLam 60)).trans h.low.2.2.1)
set_option maxRecDepth 4096 in
/-- 逐步推得K.S.SmH。 -/
private theorem hcMono {c : ℕ} {y : A.M.F} (hy : K.SubmCond_8 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.SmH y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have realAux_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.valuePos_12.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 200).le realAux_37) h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1
/-- 由整数约束推出K.S.SmH。 -/
private theorem ackBoundCastNonneg {y : A.M.F} (hy : K.SubmSubmCondCond y) : K.S.SmH y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have ackBound_4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4)
          h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1
/-- 由线性关系推出LowMidMonoBotData。 -/
private theorem valuePosAckBound (transfer : HtTransferA) : LowMidMonoBotData K := by
  have D0Aux := h.valuePos_12
  have ackBound_4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have realAux_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  have lamBinEnt := h.divLeSelfValuePosLe_2
  refine ⟨fun c y hy hc => h.hcMono hy hc, ?mid, fun y hy => h.ackBoundCastNonneg hy, ?mono, ?mv, ?box,
    ?smul, ?cardGt2, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0Aux.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 10).le realAux_37) D0Aux.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0Aux.le)⟩
  case mv =>
    intro g y xEqZero
    have hD : A.D (g • y) = A.D y := A.actAbsEq g xEqZero
    refine ⟨hD, ArithCond_8.isoEqEq3 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.hcMono hy hc) (h.hcMono hy' hc')).1
    obtain ⟨xEqZero, hI, hD⟩ := hy
    obtain ⟨closeA, hI', hD'⟩ := hy'
    refine ⟨xEqZero.box closeA, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [ArithCond_8.mulEq_426, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case cardGt2 =>
    intro y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, ArithCond_8.mulEq_426]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero.2 l, (K.S.bGt.box.step y _ l xEqZero hI).trans hD⟩
  case ind =>
    intro N T x hT hdegAux hN hx
    have hOneLeLog := h.hcMono hx (h.oneLePow 200)
    obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
    have prA : A.IsFinGenerated ((N : ℝ≥0) • L2F.ofLatEl T) := (SmMask.IsFinGenerated.adjTop hT).smul _
    have hSupportMonomialEq : BinFm.IntStep ((N : ℝ≥0) • L2F.ofLatEl T : A.M.F) (N * 1) :=
      (ArithCond_8.supportMonomial_30 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hSubmonoidEq : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.powBd2 9).le D0Aux.le
    have hValEqOne : A.D ((N : ℝ≥0) • L2F.ofLatEl T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [ArithCond_8.mulEq_426, A.degE]
      calc (N : ℝ) * -A.idlEqP T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left hdegAux (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hSubmonoidEq
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hMulEqZeroEq : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4) D0Aux.le
    have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.powBoundAux_13 (i := 0) (j := 10) (by norm_num))
    have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have boundedDegree_139 : K.SubmSubmCondCond ((N : ℝ≥0) • L2F.ofLatEl T) :=
      ⟨prA, hSupportMonomialEq.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2), hValEqOne.trans hMulEqZeroEq⟩
    refine ⟨boundedDegree_139, ?_⟩
    have hB := (transfer K.S x _ hOneLeLog (h.ackBoundCastNonneg boundedDegree_139)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
    refine ⟨fx.box prA, (hIdealDistinct.box hSupportMonomialEq).mono (by omega), ?_⟩
    have colEqMemValRing : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left D0Aux.le (one_le_mul_of_one_le_of_one_le (h.oneLeLam 9) realAux_37)
    have hPowEqBy_90 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.powLeF (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ackBound_4) D0Aux.le
    rw [Nat.cast_one, one_mul] at hDx
    linarith
  case zero =>
    refine ⟨SmMask.IsFinGenerated.aevalIff, by rw [zero_mul]; exact BinFm.IntStep.aevalIff, ?_⟩
    rw [A.depEqOne, Nat.cast_zero, zero_mul]
end RealDep.LamLowDepData
/-- 由transfer推出该结论。 -/
theorem transferAux : HeightTransferDepCondCond_4 := fun transfer _ _ _ h => h.valuePosAckBound transfer
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M44360 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA CAT0
namespace ElimLogCond
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 汇集range、height等数据。 -/
structure FieldEqSubmatrixCond (L : LiftData A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.ratFuncSubmodule ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  arithmeticOrder : 2 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + logAux_6 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  lamBinEntropy_2 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  placeForm : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  mvP4 : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁
end ElimLogCond
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA CAT0
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
namespace ElimLogCond
variable {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.prodMes} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.psIdl} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.psIdl} {E : FilterPrimesPrimes A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.rkBd P).M.F} {x : (A.rkBd P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (valE2 : LocU fun ω α => E α ω) (frame : MatrixCond_2 P (finsuppEqAdd w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : WittField P.1)))
  (hd : ∀ v, dist (y v) (S.mvPEqEval (finsuppEqAdd w (N v)) (arithAllDegreesForm_4 j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) ≤ 1)
include hP valE2 frame inj unit hd hu hx
/-- 由线性关系推出和式的上界。 -/
theorem distLeAdd_20 : dist x ((∑ v : Fin (K + 2), ncardCard v) • S.mvPEqEval (finsuppEqAdd w s)
    (arithAllDegreesForm_4 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N ncardCard (P.2 s) valE2 frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold ncardCard; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrixEq_285] at exact
  have evalBd := (distBd22 P.1 (N := fun v => oneCl (N v : ZMod P.1))
      (PrimesMass.injGtMod.comp inj) u
    (fun v => ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithAllDegreesForm_4 j) P E) (onePointSubfield_2 (P.2 s))).1
  have sum : ∑ v, dist (u v) (ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithAllDegreesForm_4 j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triA := dist_triangle (u v) (ncardCard v • y v)
          (ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithAllDegreesForm_4 j) P E)
      rw [RMA.distE] at triA
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBd.trans sum)) exact).trans_eq
      (by ring))
/-- 由线性关系推出幂的上界。 -/
theorem powLeMul_13 (mulReal : MetricSpaceDistCond) {r ρ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, radius (y v) = ρ)
    (hr : ∀ t, radius (S.mvPEqEval (finsuppEqAdd w t) (arithAllDegreesForm_4 j) P E) = r ∧
        (S.mvPEqEval (finsuppEqAdd w t) (arithAllDegreesForm_4 j) P E).mom1 = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ radius x.negShift * r := by
  have hm : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have evalEqMap := (S.cont P hP).evalEqMap E _ (arithAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) valE2 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => lamBound_6 j) inj unit
  simp only [← map_intCast P.2, ← matrixEq_285, subEqCard3, Finset.univ_unique,
      Finset.sum_singleton] at evalEqMap
  have hDistBound_18 : ∑ v, r * (r - dist (u v) (S.mvPEqEval (finsuppEqAdd w (N v)) (arithAllDegreesForm_4 j) P E)) - S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s)))
               (S.mvPEqEval (finsuppEqAdd w s) (arithAllDegreesForm_4 j) P E) :=
    (hr 0).1 ▸ evalEqMap
  have oneInf := powLeDist_5 mulReal tendstoGtAtTop he (fun v => (hr (N v)).1) hy hd hu
  have opTgt := matLeDist (S.mvPEqEval (finsuppEqAdd w s) (arithAllDegreesForm_4 j) P E)
    (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) x
  have cs := (abs_le.1 (matLeMul x.negShift (S.mvPEqEval (finsuppEqAdd w s) (arithAllDegreesForm_4 j) P E).negShift)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2F.rBd2 hm _).trans_eq (hr s).1) (valNN x.negShift)
  rw [L2F.matE23 hm, (hr s).2, mul_zero, sub_zero, matE] at cs
  rw [(hr s).1, dist_comm, matE] at opTgt
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end ElimLogCond
open ElimLogCond
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end

/- P.M08784 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
open Arithmetic.AllDegreesForm.BigOperatorsLam.ElimLogCond NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
namespace TopBotCond_2
/-- 由整数约束推出univFilter_9的上界。 -/
theorem topLeSum_2 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    univFilter_9 top o ≤ ∑ α, o α := by
  classical
  rw [univFilter_9, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
/-- 由线性关系推出所需的t存在。 -/
theorem isUnitEq_3 (algMapGt : NumberFieldCond_3) (house : NumberFieldExpCond_2) {A : SmMask} {n : ℕ} {L : LiftData A n}
    (hN : L.FieldEqSubmatrixCond) {K k : ℕ}
    (un : NumHt L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.SaturatedFil (K + 2) L.ρ (K + 2) N u) {s : A.psIdl}
    {q m : ℕ} (hq : 0 < q) (evalDerivative_2 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : localHeight s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.EvalGtNcard L.μ₁ fun P => ∃ t : WittField P.1, IsUnit ((q ^ m : ℕ) : WittField P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : WittField P.1))) ∧ dist (A.reduceFil P (arFm2 C s (q ^ m)))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (u v))
                 (onePointSubfield_2 t)) ≤ 1 := by
  have M := algMapGt L.S
  have LamAlgebraicNumbersCondition := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.elimA3.1.red C
  have int := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.psIdl) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.psIdl) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (evalDerivative_2.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.hMulGt below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.hValuePos_2)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.lamBinEntropy_2.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : WittField P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : WittField P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : WittField P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.placeForm.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end TopBotCond_2
open TopBotCond_2
set_option maxHeartbeats 600000 in
/-- 逐点验证TypCondCond_5。 -/
theorem housePoint_2 : TypCondCond_5 := by
  intro algMapGt house point move boxFrame metric gram mulReal finish order finsuppEqAdd full aux liouvilleAux_31 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c logBd ackGt_2 move_coordinatePartition hs hY off lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, NumHt L K k := ⟨_, _, addLtCard hN⟩
  have M := algMapGt L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o logBd.order
  obtain ⟨h0, hBelowErrs, hT, below, errs, -, TrdegOverCondition, ArithActionSpanBoundCond⟩ := un.height
  obtain ⟨-, hPowEq_41, hObj, space⟩ := un.lamBinEntropy_2
  obtain ⟨coeffIffRange, reindexElimGt, computableGt_16, x1, hLeTransEq_7⟩ := un.range
  have sep : SmLiftH top bot := ⟨fun β β' h =>
      Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have cUA : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast logBd.logLeRk
  have sqrtAux : ∑ α, o α ≤ L.U := le_of_add_le_left logBd.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left logBd.card
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have valueNeZero_2 : 0 ≤ L.μ₁ := by linarith
  have hAddEqAddMul : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA (by linarith))
  have twoAux : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA valueNeZero_2)
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.GradedFam Z p :=
      fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBd.exists_ne_zero_ne_one P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.arithmeticOrder).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, MatrixCond_2 P w → ∀ t, MatrixCond_2 P (matrixAux_31 top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := evalEqZero_3 _ le_rfl P hP
    ((point L.S P w E hP f hE.1).mvPDvdEval top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, lab, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).mvPDvdEval top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have mvPA := L.S.hValueNonneg_3
  have hSumEqCastLe : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 sqrtAux
  have hTopEq_18 : univFilter_9 top o * L.S.κ ≤ valLtOne L.S (cardIffValuationEq o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (topLeSum_2 sep.1 o)) mvPA
  have submAux_160 : valLtOne L.S (cardIffValuationEq o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPA
  obtain ⟨small, hSmallNorm, hkjA, multiplicityLeMul⟩ := un.norm (valLtOne L.S (cardIffValuationEq o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPA (by exact_mod_cast pos)) submAux_160
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have tendstoGtAtTop : 0 < valLtOne L.S (cardIffValuationEq o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have algMap6 := un.weight.1
  have hNcardCardEqNNReal : ∑ v : Fin (K + 2), ncardCard v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, minEqQ, NNReal.coe_natCast, algMap6])
  have obj : A.FamInter L.ρ L.top y := ⟨fin, lab, hD.trans (below D c logBd.ht (by linarith))⟩
  have pSL := h0.trans hT
  have traceEqMul_2 : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.FamInter (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.SmH x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans coeffIffRange),
        h.2.2.trans (hX.trans TrdegOverCondition)⟩
  have statement_eq_proof_type : saMvP (submAux_21 1 (eNNRealId id Z)) Z L.π :=
    le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCond id (matrixAux_31 top bot (fun _ => s) w) (matrixAux_31 top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullH⟩ := move_coordinatePartition Z hElimGt
  have label : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z w (cardIffValuationEq o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N) w) (cardIffValuationEq o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := nullH N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ hElimGt.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ localHeight s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have hMap_79 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast computableGt_16
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ logBd.order sqrtAux ackGt_2 obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (hMap_79.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨hInlDepOff, inlDep⟩ := hC₀ s (by linarith) fun v hvAux => off _ (by exact_mod_cast node hvAux)
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ (cardIffValuationEq o) (C₀.fiber s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) hInlDepOff.1
    (hInlDepOff.2.2.trans_eq (by push_cast; ring)) (M.mono inlDep le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type
    shiftGt_2 card (weights.trans hSumEqCastLe)
  have hLow4 : L.S.SmH y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have hLow5 : L.S.SmH y' := low (R := 1) (by rwa [one_mul]) (by omega) traceEqMul_2
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLow4 hLow4 rep rep
      (by linarith)).2.2.1
  have hMetricEq_4 := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLow5 hLow5 coeffEqAeval coeffEqAeval
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, hTwistAux, qx, isRelBind, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c hElimGt
    ⟨logBd.card, logBd.exists_ne_zero_ne_one, logBd.order, logBd.sum, le_trans (by simp) logBd.ht,
        le_of_add_le_right logBd.logLeRk⟩
    (le_of_add_le_left logBd.logLeRk) ackGt_2 obj rep nullH hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans hMap_79) computableGt_16 (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [hMetricEq_4.2]) sne (by linarith)
  have q1A : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := powPos_2 (a := NumberField.house (s : A.F)) q1A
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have completionGt : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul reindexElimGt (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (localHeight s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have mulEqCard : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans completionGt
  have mvP5 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans completionGt).trans
        (Real.exp_le_exp.2 hY)
  have hLogEqMulNonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨algebraMapPrimrecSucc, opTgt⟩ := twist m m0
  obtain ⟨N, aevalAux_81⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have inlInr_2 : ∀ v, N v ≠ 0 := fun v => by rw [aevalAux_81]; simp only; omega
  have MvPolyAlgebraicNumbers_2 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, aevalAux_81]
    exact mulEqCard v
  choose p iteratedPreimage close using isIrreducibleGt fin lab un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → APF.Ultralimits.sgEquiv, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.bGt.evalEqMap.cardAux_4 (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [aevalAux_81] at h; simp only at h; omega))
        (fun v => by rw [aevalAux_81]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(iteratedPreimage v).1.valStrictBd _, TransIsLtOne.mapTopBot (iteratedPreimage v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.actAbsEq (G v) (iteratedPreimage v).1).trans_le (iteratedPreimage v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, minEqQ, algMap6]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => castAux_17 (pow_pos q.2.pos m) (inlInr_2 v) (by exact_mod_cast lo)
  have primeWittVector := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (isUnitEq_3 algMapGt house hN un C q.2.pos qx (hSumEqBy.trans primeWittVector)
      (by linarith) ne fun v =>
    (MvPolyAlgebraicNumbers_2 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨hElimFin, hElimFin_2⟩ := hN.elimA3.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (ncardCard v • G v • y) ≤ 2 := fun v => by
    rw [show (ncardCard v • G v • y : A.M.F) =
        G v • ncardCard v • y from (A.toGsGeo.sgAbsEq _ _ _).symm, dist_smul]
    exact close v
  have oneInf : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z w (cardIffValuationEq o) y (c * L.ε) (100 * L.π) → ∀ E,
      ZModCond ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.reduceFil P (G v • y))
        (L.S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * ((q : ℕ) ^ m : ℕ)) w) (cardIffValuationEq o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.reduceFil P (G v • p v)) (ncardCard v • A.reduceFil P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨aevalAux_81 ▸ injectiveGtZMod_2 ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (MvPolyAlgebraicNumbers_2 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← SmMask.resE]
      exact ((SmMask.distBd3 P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have hTopGtPow : L.S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • cardIffValuationEq o)
      (arFm2 C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := oneInf P hP h E hE
      have := distLeAdd_22 l₁ l₂ hx inj
          (((finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBd.order).fibre K _ N ncardCard s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold ncardCard; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopEq_18.trans submAux_160) zero_le_two)))
      rw [hNcardCardEqNNReal, ← algMap6] at this
      rw [SubRead.mvPEqEval, (L.S.cont P hP).matNeZero.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.placeForm.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.cardAux_4 (M.and (M.and good coeffEqAeval)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := evalEqZero_3 (90 * L.π) (by linarith) P hP
  have hEImpl : ZModCond ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := oneInf P hP h E hE
  have bGt := finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBd.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (cardIffValuationEq o) (cardIffValuationEq o)).2
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have exMatFull : ∀ (a : sgEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
    (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1
        (by rw [← matEqPow, ← matEqPow]; exact A.toGsGeo.mat34 a x x)
  have lower := powLeMul_20 (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      mulReal tendstoGtAtTop small
    (fun v => (SmMask.res3 P _).trans (exMatFull _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (bGt.evalEqMap _ _ N _ s t unit ht inj nodes)
  rw [← res6, SmMask.res3] at lower
  have upper : radius (arFm2 C s ((q : ℕ) ^ m)).negShift ≤ k * (valLtOne L.S (cardIffValuationEq o) 0 + L.U * L.ε) := by
    have d := distLeAdd_22 l₁ l₂ hx inj
        ((bGt.fibre K _ N ncardCard s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold ncardCard; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopEq_18.trans submAux_160) zero_le_two)))
    have triA : radius (A.reduceFil P (arFm2 C s ((q : ℕ) ^ m))) ≤ _ + RMA.radius
        ((∑ v : Fin (K + 2), ncardCard v) •
      L.S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) := dist_triangle _ _ 0
    rw [SmMask.res3, val3, (hr s).1] at triA
    rw [hNcardCardEqNNReal, ← algMap6] at d
    rw [hNcardCardEqNNReal, NNReal.coe_natCast] at triA
    linarith [L2F.rBd2 hm (arFm2 C s ((q : ℕ) ^ m)), un.placeForm.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have sumBound_17 : ∑ v, radius (G v • p v).negShift ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triA : radius (p v) ≤ _ + RMA.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
      rw [val3] at triA
      linarith [L2F.rBd2 hm (G v • p v), exMatFull (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  have prod := matrixBound_66 P (e := L.U * L.ε) ((h.2 E hEImpl).trans (by linarith))
      ((h'.2 E hEImpl).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (cardIffValuationEq o) (cardIffValuationEq o)).2.2.1
  have hBGtEq_9 := bGt.gram s us
  simp only [show matrixAux_31 top bot (fun _ => (0 : A.psIdl)) w = w by funext α l; simp [matrixAux_31]] at hBGtEq_9
  rw [hBGtEq_9, (hr s).1] at prod
  obtain ⟨hSmall_9, hSmall_8⟩ := un.small
  have μ₀ : 0 ≤ univFilter_9 top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) mvPA
  generalize univFilter_9 top o * L.S.κ = μ at *
  generalize valLtOne L.S (cardIffValuationEq o) 0 = r at hTopEq_18 small hSmallNorm hkjA multiplicityLeMul tendstoGtAtTop ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have hMulLeMulOfNonnegRightEq_15 := mul_le_mul_of_nonneg_right (show radius y.negShift ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg tendstoGtAtTop.le e1
  have mvP4 := mulBd15 (S := ∑ v, radius (G v • p v).negShift)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (valNN _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le, mul_le_mul_of_nonneg_left hSmall_8 tendstoGtAtTop.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.elimA3.1.mvP4 C q m R s x f l
      (by have := un.weight.2.2.1; omega) inlInr_2
    isRelBind.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left mvP4 hLogEqMulNonneg_9) errs))
  have k1A : (1 : ℝ) ≤ k := by linarith
  have hMap := mul_le_mul_of_nonneg_right k1A h0
  have hSubmCondEqBy : L.S.SmH (arFm2 C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (lab.smul 0)
    simp only [SmMask.logAux_2, Nat.cast_zero, RMA.valEqZero3, GeoPlace.intEq, GeoPlace.valEqZero16, mul_zero,
        sub_zero] at flat
    refine low ⟨hElimFin, hElimFin_2, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul mvP5
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans multiplicityLeMul) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left ArithActionSpanBoundCond (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have hLowEq_6 : L.S.SmH ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hSubmCondEqBy hLowEq_6 hTopGtPow
      (M.mono coeffEqAeval le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at mat15
  have total := liouvilleAux_31 q y y' _ _ G ncardCard m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (lab.smul m)) rfl
    close' (fun v => by rw [hG, aevalAux_81, Nat.cast_pow]; exact opTgt v (mulEqCard v)) (by
      rw [hNcardCardEqNNReal, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) algebraMapPrimrecSucc
  rw [hNcardCardEqNNReal, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - radius y.negShift ^ 2 + 2 *
      (5 * (L.U * L.ε)) * radius y.negShift) +
      (K + 2 : ℕ) * 2 * radius y.negShift ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ radius y.negShift by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * radius y.negShift ≤ k * (radius y.negShift * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (valNN _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (valNN _) e1) k1A)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (arFm2 C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.logA + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket hLogEqMulNonneg_9
    have b := mul_le_mul_of_nonneg_right mvP5 (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.logA = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [LiftData.logA]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hBelowErrs]
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ (cardIffValuationEq o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le k1A) hElimFin height
    hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card (weights.trans hSumEqCastLe)
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M84398 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0 Arithmetic.AllDegreesForm.BigOperatorsLam.ElimLogCond
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- 清分母后证明FieldEqSubmatrixCond。 -/
theorem lamLow {A : SmMask} {n : ℕ} {L : LiftData A n} (h : L.FieldEqSubmatrixCond) :
    ElimLogCond.FieldEqSubmatrixCond L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, instIsUltrametricDistMatrix⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, lamBinEnt, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, memOfValuationLeOne, -, -⟩,
      ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Core : (1 : ℝ) ≤ L.U := by linarith
  have rkEqSm : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Core hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Core
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have modelAux_3 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [rkEqSm (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (modelAux_3.trans (pow_le_pow_right₀ U1Core hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans
      (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := (one 36).trans J
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulEq_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have hLeTransEq_14 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith only [rkEqSm (show 0 < 9 by norm_num), lamEqInl]) (Nat.le_ceil _)
  have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have c0 := L.S.bGt.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMulEq_17 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ratFuncSubmodule →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have logAbs : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := by nlinarith only [m0, hLeTransEq_14]
  have hJA : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_right₀ U1Core (show 3 ≤ 30 by norm_num), lam, lamEqInl])
        (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftData.top, LiftData.h]; field_simp
  have valueNeZero_2 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hAevalEq_11 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftData.ε]; field_simp
  have hPowEqLeOfMulLeMulLeft : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hAevalEq_11, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ coeffIffRange, ?_, ?_, by exact_mod_cast hLeTransEq_14⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, valueNeZero_2⟩,
      ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [rkEqSm (show 6 < 7 by norm_num), rkEqSm (show 7 < 8 by norm_num), rkEqSm (show 8 < 9 by norm_num),
        rkEqSm (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _))
          (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) memOfValuationLeOne]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith only [rkEqSm (show 1 < 4 by norm_num), hJA, LamAlgebraicNumbersCondition, U1Core]
  · rw [← hm, log7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12)
        (mul_nonneg (by linarith) (logAbs (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1A)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((logAbs (by linarith)).2.trans (by linarith)) (logAbs (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (logAbs (by linarith)).1
        ((logAbs (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 0 < 12 by norm_num)]) hMulEq_17 (by positivity)
          (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (rkEqSm (show 18 < 60 by norm_num)) xNeZeroIsHomogeneousXNotMem
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, logAux_6, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hMulEqOneLeMulOfOneLeOfOneLe_3
    have t := term (i := 60) (logAbs one').1 ((logAbs one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1Core (show 6 ≤ 60 by norm_num)]) hMulEq_17 (by positivity)
          (by positivity)))
    have hT : L.J ≤ L.top := hJA.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [rkEqSm (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have pSL : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.hValuePos_2.le
    have a₁ := mul_le_mul_of_nonneg_right hMulEq_17 pSL
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 6 < 15 by norm_num)]) (by nlinarith only [LamAlgebraicNumbersCondition]) (by linarith)
          (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Core (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith only [U]) valueNeZero_2) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨valueNeZero_21.le, by linarith only [k₂, sq_nonneg (L.S.lam : ℝ)]⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Core (show 6 ≤ 30 by norm_num)]
  · intro r e tendstoGtAtTop e0 he r₁ r₂
    rw [eK, LiftData.κ₁, ← hε] at *
    have hMulEqBy_9 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1
        (by linarith only [k₁, r₁, sq_nonneg (L.S.lam : ℝ)])
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith only [hMulEqBy_9, U]) (by linarith only [k₂, sq_nonneg (L.S.lam : ℝ)]) L.S.hValueNonneg_3 (by positivity)) (by positivity)
        _ = _ := by rw [hAevalEq_11]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [hAevalEq_11]; ring
    have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Core
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [rkEqSm (show 5 < 25 by norm_num), one 5])
          (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) valueNeZero_21.le).trans_eq
          (by rw [hAevalEq_11]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 :=
        fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (rkEqSm hij) (sq_nonneg ε))
    have hHeight_3 := w (show 6 < 9 by norm_num)
    have hHeight_2 := w (show 7 < 9 by norm_num)
    have hHeight := w (show 8 < 9 by norm_num)
    have hHeight_4 := w (show 9 < 10 by norm_num)
    have hPowEq_196 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (rkEqSm (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨valueNeZero_21, lo, by linarith, by linarith, by linarith⟩
/-- 逐点验证TypCondCardCondCond。 -/
theorem housePoint : TypCondCardCondCond := by
  intro algMapGt house point move boxFrame finishAux_8 mulReal finish A n L hN 𝒜 _ _ z z' w j u D c ok completionE u0 hu
      lift Z hElimGt
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.psIdl) = finsuppEqAdd w 0 := by
    funext b l
    cases b <;> cases l <;> simp [finsuppEqAdd]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, un⟩ : ∃ K, ElimLogCond.FieldEqSubmatrixCond L K := ⟨_, lamLow hN⟩
  have M := algMapGt L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have cUA : (c : ℝ) ≤ L.U := by exact_mod_cast ok.logLeRk
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have evalEqZero_3 : L.S.GradedFam Z L.π := fun P hP => ((boxFrame Z _ L.x hElimGt).1 L.S ok.exists_ne_zero_ne_one P hP).imp fun E h =>
      ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.1)⟩
  obtain ⟨N, aevalAux_81⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [aevalAux_81]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), aevalAux_81]
    omega
  have move_coordinatePartition : ∀ v, ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (eNNRealId (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((boxFrame Z _ L.x hElimGt).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h =>
        le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [completionE α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using move_coordinatePartition
  have msLeVolume : ∀ v : Fin (K + 2), ∃ y', A.FamInter L.ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤
      2 := fun v => by
    unfold ncardCard
    split_ifs
    · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, opTgt⟩ := A.suppLeDist fin lab.exComputableCase 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, opTgt⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj opTgt using msLeVolume
  obtain ⟨C⟩ := L.S.bGt.evalEqMap.cardAux_4 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [aevalAux_81, aevalAux_81] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.valStrictBd _, TransIsLtOne.mapTopBot (obj v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.actAbsEq (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, minEqQ]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.psIdl) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have hByEq_47 : modularCard.localHeight (u : A.psIdl) ≤ L.J := by
    have := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right cUA un.height.1
  have red := finishAux_8 L.S C u _ (2 * L.J) ne un.range.2.1
      (le_trans (add_le_add (hSumEqBy.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2)
        (by linarith [un.lamBinEntropy_2.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁)
      (by rw [Nat.cast_succ c]; linarith [un.lamBinEntropy_2.1]) fun _ _ h => h
  have oneInf : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithAllDegreesForm_4 j) y (c * L.ε)
      (100 * L.π) → ∀ E,
      ZModCond ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFil P (g v • y)) (L.S.mvPEqEval (finsuppEqAdd w (N v)) (arithAllDegreesForm_4 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFil P (g v • p v)) (ncardCard v • A.reduceFil P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ hElimGt.1 (off v)
        (shiftGt_3 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← SmMask.resE, show (ncardCard v • g v • y : A.M.F) =
          g v • ncardCard v • y from (A.toGsGeo.sgAbsEq _ _ _).symm]
      refine ((SmMask.distBd3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_smul]
      exact opTgt v⟩
  have frames : ∀ P ∈ L.S.W, MatrixCond_2 P (finsuppEqAdd w 0) → ∀ t, MatrixCond_2 P (finsuppEqAdd w t) :=
      fun P hP f t => by
    obtain ⟨E, hE⟩ := evalEqZero_3 P hP
    have := ((point L.S P _ E hP f hE.1).mvPDvdEval (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show matrixAux_31 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (finsuppEqAdd w 0) = finsuppEqAdd w t by
      funext b l; cases b <;> cases l <;> simp [finsuppEqAdd, matrixAux_31]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), ncardCard v := ⟨_, rfl⟩
  have algMap6 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, minEqQ]
  have placeForm : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittField P.1))) ∧
          dist (A.reduceFil P (C.fiber u))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (g v • p v))
                 (onePointSubfield_2 (P.2 u))) ≤ 1 → ∀ E, ZModCond ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFil P (C.fiber u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithAllDegreesForm_4 j) P E) ≤
          k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := distLeAdd_20 (x := A.reduceFil P (C.fiber u)) (s := (u : A.psIdl)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (oneInf P hP h.1 E hE).1 (oneInf P hP h.1 E hE).2 h.2.2.2
      rw [algMap6, hk]
      linarith [un.placeForm.2.2]
  have height : A.D (C.fiber u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.cardAux_4 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lamBinEntropy_2.2.2.2)
          un.lamBinEntropy_2.2.2.1)
    obtain ⟨E, dist12⟩ := evalEqZero_3 P hP
    have hE : ZModCond ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨dist12.1, dist12.2.trans (by linarith)⟩
    have hx := hx.trans un.placeForm.2.1
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.placeForm.1.le
    have normLeEval := sumBound_41 j L.S
    obtain ⟨valueNeZero_21, lo, small, G₁, G₂⟩ := un.mvP4 (valLtOne L.S (arithAllDegreesForm_4 j) 0) _ (Real.sqrt_nonneg _) e0
        (mul_le_mul_of_nonneg_right cUA un.placeForm.1.le)
      normLeEval.1 (normLeEval.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.hValueNonneg_3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (arithAllDegreesForm_4 j)
        (arithAllDegreesForm_4 j)).2
    have exMatFull : ∀ (a : sgEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
      (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1
          (by rw [← matEqPow, ← matEqPow]; exact A.toGsGeo.mat34 a x x)
    have tendstoGtAtTop := (half_pos valueNeZero_21).trans_le lo
    have low := powLeMul_13 hP hE.1 h.1 inj unit (oneInf P hP h E hE).1
        (oneInf P hP h E hE).2 hx mulReal tendstoGtAtTop small
      (fun v => (SmMask.res3 P _).trans (exMatFull _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_eq_proof_type : radius (A.reduceFil P (C.fiber u)).negShift = radius (C.fiber u).negShift := by
      rw [L2F.negShift, SmMask.resE2, ← SmMask.res9, SmMask.res3, L2F.negShift]
    have up : radius (C.fiber u).negShift ≤ k * (valLtOne L.S (arithAllDegreesForm_4 j) 0 + (c * L.ε + L.ε / 2)) := by
      have triA : radius (A.reduceFil P (C.fiber u)) ≤ _ + RMA.radius
          (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithAllDegreesForm_4 j) P E) :=
        dist_triangle (A.reduceFil P (C.fiber u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithAllDegreesForm_4 j) P E) 0
      rw [SmMask.res3, val3, (hr u).1] at triA
      linarith [L2F.rBd2 hm (C.fiber u), placeForm P hP ⟨h, inj, unit, hx⟩ E hE]
    have sumBound_17 : ∑ v, radius (g v • p v).negShift ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ =>
          ?_).trans_eq ?_
      · have triA : radius (p v) ≤ _ + RMA.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
        rw [val3] at triA
        linarith [L2F.rBd2 hm (g v • p v), exMatFull (g v) (p v), opTgt v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
        simp
        ring
    rw [statement_eq_proof_type] at low
    have mvPA := L.S.hValueNonneg_3
    have mvP4 := mulBd15 (S := ∑ v, radius (g v • p v).negShift) (valNN _) k.coe_nonneg
        (by linarith [un.placeForm.1]) valueNeZero_21 lo up
      (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le]) (by positivity) G₁ G₂
    have law := L.S.bGt.evalEqMap.mvP4 C u u0 neg
    have := mul_le_mul_of_nonneg_left mvP4 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [algMap6] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id (finsuppEqAdd w u) (finsuppEqAdd w u) (arithAllDegreesForm_4 j)
      (C.fiber u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, algMap6]; positivity) (L.S.bGt.evalEqMap.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubRead.mvPEqEval, (L.S.cont P hP).matNeZero.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact placeForm P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.placeForm.2.1⟩ E hE⟩) evalEqZero_3 hElimGt.1
    (le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeffEqAeval
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M15563 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeExp {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (localHeight x) := by
  unfold localHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _
/-- 改写后证明MatrixCond_2。 -/
private theorem matrixCondGt_3 {A : SmMask} {C : Type} (ω : C → A.psIdl) (h : ∃ b, ω b = 1)
    (P : A.prodMes) : MatrixCond_2 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold MatrixCond_2 OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1
/-- 由多项式不等式推出指数的上界。 -/
private theorem evalLeMax {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (cardFinset : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e3A : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have e4 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have e5 : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [e5, e4]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith
/-- 用归纳法证明L.CosDist。 -/
private theorem elimGt_35 (cardFinset_4 : NumberFieldExpCond_2) (cardFinset_2 : BaseCardCond) {A : SmMask} {n : ℕ}
    (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hJA : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (realAux_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDU : 4 * D ≤ L.U * L.J)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have hByEq_244 : localHeight (1 : A.psIdl) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have isCM4 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k succAux_15 =>
    intro hk
    have hValueEqZero_15 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have hLogEqBy_96 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) isCM4
      linarith
    have hValueEqZero_19 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) isCM4
      linarith
    have h := cardFinset_2 L hU hbase (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hcardS]; omega, hbig, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hLogEqBy_96]; linarith, by omega⟩
      (by rw [hcardS]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hByEq_244 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (succAux_15 (by omega))
    · have hupd : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [hupd] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [smE] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [natDeg, inlInr_4, Pi.single_apply, phaseAux]
/-- 由整数约束推出L.CosDist。 -/
private theorem addGt_178 (cardFinset_3 : MatrixCondCond_2) {A : SmMask} {n : ℕ} (L : LiftData A n)
    (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.psIdl) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.CosDist (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have mulLeAdd := ((cardFinset_3 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((cardFinset_3 L hU _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [natDeg, Fintype.sum_sum_type, inlInr_4])
    hbig (by rw [hcardS]; omega) (by intro; simp; omega) (by simp; omega)
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_652 {A : SmMask} {n : ℕ} (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have h6Aux : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨hSigma, by exact_mod_cast hU.arithAllDegreesFormLe.2.1, by exact_mod_cast hU.arithAllDegreesFormLe.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0
/-- 用归纳法证明该结论。 -/
theorem hcardPowBound : CardCondHeightTransferCond := by
  intro cardFinset_4 argumentAux_35 cardFinset_5 matrixCond_92 cardFinset_2 argumentAux_25 cardFinset_3 A n L hU H T G c₀ hScEqBy C _ _ ω z honeA
    hω hcard hxz hzJ
  obtain ⟨hSigma, hn1, hnU, hUx, hJx, hPowEqBy_27⟩ := powBoundAux_652 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have hJ0Aux : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hFLNePoly : 0 ≤ logFinrank_2 A.F := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.2.1
  have hSizeEq : 4 * H ≤ L.J := hScEqBy.size.1
  have hT0Aux : 0 ≤ T := hScEqBy.size.2.1
  have hMap_7 : 4 * ((n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T) ≤ L.J :=
    hScEqBy.size.2.2.1
  have hdSCore : 0 ≤ (n : ℝ) ^ 5 * logAux_4 A.F := mul_nonneg (by positivity) hScEqBy.size.2.2.2
  have hn0Aux : 0 < n := hU.arithAllDegreesFormLe.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := hScEqBy.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have hMaxEqMaxLe : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [hScEqBy.count.2]
  have hAddEqAddComm : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have e12Core : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have cardAux_137 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have maxNonnegative_9 : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (cardAux_137 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (cardAux_137 I) hx0
    unfold smE
    nlinarith
  have hbig : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [maxNonnegative_9 I, hxz]
  have hByEq_244 : localHeight (1 : A.psIdl) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [hAddEqAddComm]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (cardFinset_3 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (matrixCondGt_3 ω honeA)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hjR : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := argumentAux_25 L hU G c₀ hScEqBy (j + 1) hj
    rw [e12Core] at hX
    have hJLeM : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T with hE
    set logFinrank_13 := L.J - z - logFinrank_2 A.F - T - (4 * (G.r : ℝ) + 3) * L.x with hGerm
    have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have hPowEq_223 : L.U ^ 15 * L.x ≤ logFinrank_13 := by linarith
    have hMulEq_127 : logFinrank_13 ≤ 2 * L.J := by linarith
    have cardFinset : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have hZAux := cardFinset_5 L hU (smE L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => phaseAux G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      logFinrank_13 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.psIdl) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : localHeight ((N : A.psIdl) * ω b) ≤ logFinrank_13 + logFinrank_2 A.F := by
            have h1 := (cardFinset_4 (N : A.psIdl) (ω b)).2.2.1
            have h2 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 N logFinrank_13 (by linarith [hPowEq_223]) hN
            linarith [hω b]
          exact evalLeMax (hwt I) ((houseLeExp _).trans (Real.exp_le_exp.mpr hlh)) hGerm cardFinset
            (by linarith) (cardAux_137 I)
        · have h1 : natDeg (fun _ : Unit => phaseAux G.s ∅) α c = (N : A.psIdl) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have real56 := mul_le_mul_of_nonneg_right hnU hJ0Aux
    have hMulLeMulOfNonnegRightEq_32 := mul_le_mul_of_nonneg_right hn1 hJ0Aux
    have hLogEqBy_288 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right hjR hJ0Aux]
    have hEEq_2 : z + E ≤ L.J / 2 := by linarith
    have hAddEqMulNonneg_10 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have hPowEqLtTwoPowSelf_2 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) hEEq_2 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((cardFinset_3 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, hbig, ?_, ?_, ?_⟩
      · rw [hcardS]
        omega
      · refine ((argumentAux_35 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.logA ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold LiftData.logA
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg hLogEqBy_288 hAddEqMulNonneg_10)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extAux := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold LiftData.top
        linarith
      · omega
    have hLogNonneg_4 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg hLogEqBy_288 hAddEqMulNonneg_10
    have hSphereMem := matrixCond_92 L hU (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) logFinrank_13
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [hcardS]; omega, hbig,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg hLogNonneg_4]; exact hDs, by omega⟩ rfl hZAux hPowEq_223 hMulEq_127 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at hSphereMem
    have hDj : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E) - logFinrank_13 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [hGerm, hE]
      push_cast
      ring
    have hAddEq_304 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      (add_nonneg) (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hlowAux := elimGt_35 cardFinset_4 cardFinset_2 L hU G hScEqBy.base.1 ω z _ _ j (by omega) hbig hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [hDj]; exact hAddEq_304)
      (by linarith) hSphereMem j le_rfl
    have hvar := addGt_178 cardFinset_3 L hU G ω z _ _ j (by omega) hbig hj (by omega) hlowAux
    have hsub := ((cardFinset_3 L hU _ _ _ _ _).2 hvar).2.1
    refine ((cardFinset_3 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have hPowBound_74 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at hDj ⊢
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M31144 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm
/-- 汇集bGt、height等数据。 -/
structure BGtHeightRootFramesData : Prop where
  bGt : MonotoneCondCond
  height : IntermediateFieldSubmMatrixData NumberFieldQuotOfSizeCond
  root : IntermediateFieldSubmMatrixData LangCore.NumberFieldPolyCond
  kernel : IntermediateFieldSubmMatrixData MvPolyCardCond_10
  inverse : IntermediateFieldSubmMatrixData PolyMvPolyCond_3
  parameters : LangCond_4
  factor : LangCond_5
  generator : ArithCond_10
  model : ArithCond_21
variable (s : BGtHeightRootFramesData) (a : ℕ)
include s
/-- 由s.bGt推出degreeError。 -/
theorem bGtSuccPos {P : (ℕ → ℕ) → Prop} (h : IntermediateFieldSubmMatrixData P) (j : ℕ) : P (degreeError a (j + 1)) :=
  h a _ _ (bGtPowLePowRight s.bGt j.succ_pos)
/-- 由整数约束推出CharZeroMvPolyCond_4。 -/
theorem parametersBGt (j : ℕ) : CharZeroMvPolyCond_4 a (degreeError a (j + 2)) :=
  s.parameters a _ _ (bGtPowLePowRight (i := 1) s.bGt (by omega)) (bGtSuccPos s a s.kernel 0)
/-- 由s.generator推出HomogGenCond_2。 -/
theorem generatorBGt : HomogGenCond_2 a (degreeError a 3) :=
  s.generator a _ _ (bGtPowLePowRight (i := 2) s.bGt) (bGtSuccPos s a s.height 1)
      (parametersBGt s a 0)
    (s.factor a _ _ (bGtPowLePowRight (i := 1) s.bGt) (bGtSuccPos s a s.root 0)
        (bGtSuccPos s a s.height 0))
/-- 由s.model推出ChainValid。 -/
theorem arithAux_32 (lift : CardLeIndep.TopologicalSpaceENNRealCond.CharZeroPointCond)
    (free : MvPolyPolyRootClsData.CharZeroIntermediateFieldCond_8)
    (covers : MvPolyPolyRootClsData.MvPolyPolyCond) : ChainValid (degreeError a 4) (NumberFieldMvPolyCond_7 a) := fun _ h =>
  s.model lift free covers a _ _ (stepEqTop_2 s.bGt h) (bGtSuccPos s a s.height 2)
      (parametersBGt s a 1)
    (generatorBGt s a) (bGtSuccPos s a s.inverse 2)
end Arithmetic.V.SubIffFam
end
