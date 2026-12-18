import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.WittExponentials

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 对各素数处的像的亏量求和，验证可和性并给出整体上界。 -/

/- P.M96186 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0

namespace PlaceMatrixCond
theorem addEqNegAddRevEq {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box u w).negShift = (APF.RMA.box u.negShift w.negShift) := by
  symm
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

theorem powBoundAux_539 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 逐步推得半径的比较关系。 -/
theorem distBound_248 {x x' : L2F 𝔏} {c : ℝ} (h : v.b x' (v.isUnitIffEval x) - cPair x.negShift x'.negShift ≤ c)
    (h' : v.b x (v.isUnitIffEval x') - cPair x'.negShift x.negShift ≤ c) :
    dist x.negShift x'.negShift ^ 2 - 6 * c - 4 * (radius x.negShift * √c) ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2 := by
  have short : ∀ y z, dist (v.isUnitIffEval y) (v.isUnitIffEval z) ≤ dist y.negShift z.negShift := fun y z => (v.intgIdL y z).1
  have two : (APF.RMA.box x ((2 : ℝ≥0) • x')).negShift = (APF.RMA.box x.negShift ((2 : ℝ≥0) • x'.negShift)) := by
    rw [addEqNegAddRevEq, L2F.eqNeSimpEq]
  have hMatrixEqBy_27 : cPair x.negShift x'.negShift + 2 * radius x'.negShift ^ 2 ≤ cPair x'.negShift (APF.RMA.box x.negShift ((2 : ℝ≥0) • x'.negShift)) := by
    have := matBd x'.negShift x.negShift ((2 : ℝ≥0) • x'.negShift)
    rwa [matE2, matEqPow, matE, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.isUnitIffEval (APF.RMA.box x x')) (v.isUnitIffEval x) ≤ radius x'.negShift := E.ValMvP.distBound_93 v x x'
  have d₁₂ : dist (v.isUnitIffEval (APF.RMA.box x x')) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) ≤ radius x'.negShift := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.negShift = (APF.RMA.box x'.negShift x'.negShift) := by
      simpa only [one_smul, one_add_one_eq_two] using (add5 1 1 x'.negShift).symm
    rw [two, addEqNegAddRevEq, e]
    simpa only [dist_self, zero_add, dist4] using distBd x.negShift x'.negShift x.negShift
        (APF.RMA.box x'.negShift x'.negShift)
  have hDistEqBy_21 : radius x'.negShift ^ 2 - 2 * (c / 2) ≤
      (dist (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) / 2) ^ 2 := by
    refine powBoundAux_539 ?_
    have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v x' (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))))).1
    have low := (v.matEqDist x' (APF.RMA.box x ((2 : ℝ≥0) • x'))).1
    rw [two] at low
    linarith
  have opTgt : dist (v.isUnitIffEval (APF.RMA.box x x')) (mid (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x')))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((distBd20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have signE : radius x.negShift ^ 2 - 2 * (c + radius x.negShift * √c) ≤
      dist (v.isUnitIffEval x') (mid (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x')))) ^ 2 := by
    refine powBoundAux_539 ?_
    have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v x (v.isUnitIffEval x') (v.isUnitIffEval (APF.RMA.box x x')))).1
    have low := (v.matEqDist x (APF.RMA.box x x')).1
    have sup := matBd x.negShift x.negShift x'.negShift
    have triA := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.isUnitIffEval x') (v.isUnitIffEval (APF.RMA.box x x')) _).trans
      (add_le_add le_rfl opTgt)) (valNN x.negShift)
    rw [addEqNegAddRevEq] at low
    rw [matEqPow] at sup
    rw [matE] at h'
    linarith
  have side : dist (v.isUnitIffEval x') (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) ^ 2 ≤
      radius x.negShift ^ 2 + radius x'.negShift ^ 2 + 2 * cPair x.negShift x'.negShift := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, intIoi, powEqMat, val3, matE2, NNReal.coe_ofNat]
    linarith
  have cn := distBd20 (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) (v.isUnitIffEval x')
  rw [intIoi, dist_comm]
  linarith
end PlaceMatrixCond

/-- 逐步推得条件 HeightTransferCond_18。 -/
theorem leTransSubNonneg : HeightTransferCond_18 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.matEqDist x x').1)
      (matE x.negShift x'.negShift ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x')).negShift = mid x.negShift x'.negShift := by
    rw [L2F.eqNeSimpEq, PlaceMatrixCond.addEqNegAddRevEq, midId, one_div]
  have mulReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x'))) (v.isUnitIffEval x) ≤ 1 / 2 * dist x.negShift x'.negShift := by
    refine (v.intgIdL _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist13 _ _ mulReal]
  have d₂ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x'))) (v.isUnitIffEval x') ≤ (1 - 1 / 2) * dist x.negShift x'.negShift := by
    refine (v.intgIdL _ _).1.trans_eq ?_
    rw [mean, mid, dist16 _ _ mulReal]
  have opTgt : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x'))) (mid (v.isUnitIffEval x) (v.isUnitIffEval x')) ≤
      √(2 * c + radius x.negShift * √c) := by
    refine Real.le_sqrt_of_sq_le ((distBd20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := PlaceMatrixCond.distBound_248 v h h'
    linarith
  have mat170 := v.distZero T (v.isUnitIffEval x) (v.isUnitIffEval x') _ mulReal
  have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x')))
      (mid (v.isUnitIffEval x) (v.isUnitIffEval x')))).1
  have := mul_le_mul_of_nonneg_left opTgt (valNN T.negShift)
  rw [mid] at evalBd this
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits modularCard
open Arithmetic.E (sm16 saMvP submodAux_21)

namespace SubmodCond_15

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem arithmeticAllDegreesForm_14 {τ : Type} (Z : τ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]

theorem elimGt_14 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCond (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (inlInr_4 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [natDeg, Fintype.sum_sum_type, inlInr_4]

theorem elimGt_28 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCond (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (inlInr_4 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [natDeg, Fintype.sum_sum_type, inlInr_4]

theorem matrixCond_42 {A : SmMask} (P : A.PrA) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl)
    (hw : MatrixCond_2 P w) (hw' : MatrixCond_2 P w') : MatrixCond_2 P (inlInr_4 w w') := by
  unfold MatrixCond_2 IsFrame at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (ResGeo.PFC (P.1 : ℕ))
    (ResGeo.PFC (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, inlInr_4]

end SubmodCond_15

/-- 逐点验证条件 HeightTransferCond_17。 -/
theorem hZMatrixCond : HeightTransferCond_17 := by
  intro finishAux_4 finishAux_3 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hZImpl hZ' h
    h' ht
  have hF := SubmodCond_15.matrixCond_42 P w w' h.1 h'.1
  have existsMatrixPts : ∀ {τ : Type} [Fintype τ] (X : τ → sm16), submodAux_21 1 X = X :=
    fun X => funext fun _ => ResGeo.ILeSqLe.locEqZ2 _
  have hl : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inl) a y e p := by
    have := (finishAux_3 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hZImpl
      (by rw [existsMatrixPts]; exact SubmodCond_15.arithmeticAllDegreesForm_14 Z) (SubmodCond_15.elimGt_14 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inr) a' y' e' p := by
    have := (finishAux_3 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [existsMatrixPts]; exact SubmodCond_15.arithmeticAllDegreesForm_14 Z') (SubmodCond_15.elimGt_28 w w')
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod

/-- 用线性估计证明 z / 2 ≤ z - Real.log (LiftData.finInf z) 等条件。 -/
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
  have hymImpl : Real.exp (z / 2) < LiftData.finInf z + 1 := by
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

private theorem cardMembershipLePow (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (LiftData.cardMembership x p z).card ≤ 2 ^ p
  | 0, z => by simp [LiftData.cardMembership]
  | p + 1, z => by
    simp only [LiftData.cardMembership]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (cardMembershipLePow x p _) (cardMembershipLePow x p _))

/-- 用归纳法证明 z ≤ 2 ^ p * z' 等条件。 -/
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

section

open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod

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

/-- 逐步推得条件 ArithAllDegreesFormCond_35。 -/
theorem bGtCont : ArithAllDegreesFormCond_35 := by
  intro finishAux_18 A n S₀ ξ bGt hκ cont
  obtain ⟨-, hcountA, -⟩ := finishAux_18 A.F
  choose s hs using hcountA
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      bGt := bGt
      W := S₀.W.sigma s
      pmin := S₀.pmin
      real18 := S₀.real18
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
  simp only [SubRead.card, SmMask.dim, logRootDiscr]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0

namespace ElimLogCond
section Weights
variable {n : ℕ} (j : Fin n)
theorem subMembershipEq_31 (l : ℕ) : subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [subMemL, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h]) (by simp)]
  simp [arithmeticAllDegreesForm_4]
theorem sumEqSub_6 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
theorem subMembershipEqAdd_2 (l : ℕ) : subMemL (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [subMemL, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [arithmeticAllDegreesForm_4, ite_true]; split_ifs <;> rfl, sumEqSub_6 j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem lamBound_6 : SubMem (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i =>
    arithmeticAllDegreesForm_4 j (true, i) := fun l => by
  simp only [subMembershipEq_31, subMembershipEqAdd_2]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem subEqCard3 (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ
        (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  rw [Ultralimits.eNNRealLeMetric, Ultralimits.eNNRealLeMetric, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [arithmeticAllDegreesForm_4, ite_true]; split_ifs <;> simp, sumEqSub_6 j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [arithmeticAllDegreesForm_4]
    ring
  · simp [arithmeticAllDegreesForm_4, Nat.eq_zero_of_not_pos h]
/-- 分情况证明和式的比较关系。 -/
theorem sumBound_41 {A : SmMask} (S : SubRead A n) :
    S.κ ≤ valLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ∧ valLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (arithmeticAllDegreesForm_4 j q : ℝ)) ^ 2 := by
  have mvPA := S.hValueNonneg_3
  have g0A : ∀ x y, 0 ≤ cardEqT Bool n S.κ x y := fun x y => by unfold cardEqT; split_ifs <;> positivity
  have g1 : ∀ x y, cardEqT Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold cardEqT
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ mvPA
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g0A x y)) (NNReal.coe_nonneg _)
  simp only [valLtOne, singleLe, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [arithmeticAllDegreesForm_4, cardEqT, Bool.false_eq_true, ite_false, ite_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left mvPA (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (arithmeticAllDegreesForm_4 j x).coe_nonneg (arithmeticAllDegreesForm_4 j y).coe_nonneg)
    linarith
end Weights

def finsuppEqAdd {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def ncardCard {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem shiftGt_3 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    TopBotCond (fun v => v + shift N v) (finsuppEqAdd w 0) (finsuppEqAdd w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [natDeg, finsuppEqAdd, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem matrixEq_285 {A : SmMask} {𝒜 : Type} (P : A.PrA) (w : 𝒜 → A.psIdl) (s : A.psIdl) :
    (Matrix.of fun α l => P.2 (finsuppEqAdd w s α l)) =
      matrixAux_83 (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (finsuppEqAdd w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [finsuppEqAdd, matrixAux_83]
theorem sumEqAdd_5 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => ite_eq_right (by simp)]
  simp
  ring
theorem minEqQ (K : ℕ) : ∑ v : Fin (K + 2), (ncardCard v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold ncardCard; split_ifs <;> simp, sumEqAdd_5]
  ring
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
end

/- P.M41164 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCond NumberField modularCard

namespace TopBotCond_2
section Pair
variable {A : SmMask} {P : A.PrA} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : WittVectorSubfieldCarrier P.1}
  {u y z : Fin (K + 2) → (A.rkBd P).M.F}
  {x z' : (A.rkBd P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) ≤ 1)
include hd hu hx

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
theorem res6 (P : A.PrA) (y : A.M.F) : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
  rw [L2F.negShift, L2F.negShift, SmMask.resE2, SmMask.res9]

theorem matrixBound_66 (P : A.PrA) {y y' : A.M.F} {z z' : (A.rkBd P).M.F} {e : ℝ}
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

theorem powPos_2 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem injectiveGtZMod_2 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem castAux_17 {s : A.psIdl} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.psIdl) * (Q : A.psIdl) : A.psIdl) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end TopBotCond_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

variable {A : SmMask} {n : ℕ} (L : LiftData A n)

private theorem valueNonneg_247 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem valueNonneg_113 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem mulBoundAux_145 (hU : L.FieldEqSubmatrixCond) : 3 * L.x ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hmarkedImpl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem valueNonneg_225 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold LiftData.κ₁
  linarith

private theorem logNonneg_7 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  have := valueNonneg_113 L hU
  unfold LiftData.logA
  positivity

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

private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrA) : MatrixCond_2 P fun _ _ : Unit => (1 : A.psIdl) := by
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem addLeMul_10 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem powBd35 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem finsuppLeCard (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

/-- 用归纳法证明乘方的比较关系。 -/
private theorem cardMembershipGtSingle (hB : BaseLiftCond) (hD : LiftSingleCond) (hU : L.FieldEqSubmatrixCond) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := valueNonneg_247 L hU
  have hκ := valueNonneg_225 L hU
  -- 对 p 作归纳，分别处理初始情形与归纳步骤。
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
    have hValEqBy_5 := mulBoundAux_145 L hU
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

private theorem arithmeticAllDegreesForm_65 : cardIffValEq (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [cardIffValEq]

private theorem singleSingleApply (k : ℕ) (hk : k < n) :
    cardIffValEq (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [cardIffValEq, Pi.single_apply, Fin.ext_iff]

/-- 逐步推得条件 CardCondHeightTransferCond_3。 -/
theorem valueNonnegLeTrans : CardCondHeightTransferCond_3 := by
  intro hB hD A n L hU p z hN hp hz hzJ coreAux_95 j hj
  have hx := valueNonneg_247 L hU
  have hJA := valueNonneg_113 L hU
  have hz0Aux : 0 ≤ z := le_trans (by positivity) hz
  have hPowLeJ_5 := logNonneg_7 L hU
  unfold LiftData.CosDist
  rcases Nat.eq_zero_or_pos j with rfl | hjposImpl
  · rw [arithmeticAllDegreesForm_65]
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA

namespace ArithCond_8

variable {A : SmMask} {n : ℕ}

theorem supportMonom_30 (U : A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num),
    L2F.stepEqBot3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]

theorem mulEq_426 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.natAbsEqMul2 (N : ℝ≥0) 0 y
  rw [L2F.natAbsEqX] at e
  rw [e, NNReal.coe_natCast]

theorem isoEqEq3 (g : sgEquiv) (y : A.M.F) : radius (A.toGsGeo.actFil g y).negShift = radius y.negShift := by
  have e : (A.toGsGeo.actFil g y).negShift = A.toGsGeo.actFil g y.negShift := by
    rw [L2F.negShift, A.toGsGeo.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (A.toGsGeo.isoAux2 g).dist_eq y.negShift 0,
    A.toGsGeo.exFilter]

end ArithCond_8

namespace RealDep.LamLowDepData
variable {A : SmMask} {n : ℕ} {K : RealDep A n} (h : K.LamLowDepData)
include h

private theorem divLeSelfValuePosLe_2 : K.S.lamBinEnt ≤ K.D₀ :=
  h.lamBinEnt.trans ((div_le_self h.valuePos_3.le (h.oneLeLam 60)).trans h.low.2.2.1)

set_option maxRecDepth 4000 in
private theorem hcMono {c : ℕ} {y : A.M.F} (hy : K.SubmodCond_8 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.SmH y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have real37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.valuePos_12.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 200).le real37) h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1

private theorem ackBoundCastNonneg {y : A.M.F} (hy : K.SubmodSubmodCondCond y) : K.S.SmH y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have ackBd4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBd4)
          h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1

/-- 逐步推得 LowMidMonoBotData K。 -/
private theorem valuePosAckBound (transfer : HtTransferA) : LowMidMonoBotData K := by
  have D0Aux := h.valuePos_12
  have ackBd4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have real37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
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
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 10).le real37) D0Aux.le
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
    have hSupportMonomEq : BinFm.IntStep ((N : ℝ≥0) • L2F.ofLatEl T : A.M.F) (N * 1) :=
      (ArithCond_8.supportMonom_30 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hSubmonoidEq : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.powBd2 9).le D0Aux.le
    have hValEqOne : A.D ((N : ℝ≥0) • L2F.ofLatEl T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [ArithCond_8.mulEq_426, A.degE]
      calc (N : ℝ) * -A.idlEqP T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left hdegAux (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hSubmonoidEq
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hMulEqZeroE : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBd4) D0Aux.le
    have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.powBoundAux_13 (i := 0) (j := 10) (by norm_num))
    have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have boundedDegree_139 : K.SubmodSubmodCondCond ((N : ℝ≥0) • L2F.ofLatEl T) :=
      ⟨prA, hSupportMonomEq.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2), hValEqOne.trans hMulEqZeroE⟩
    refine ⟨boundedDegree_139, ?_⟩
    have hB := (transfer K.S x _ hOneLeLog (h.ackBoundCastNonneg boundedDegree_139)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
    refine ⟨fx.box prA, (hIdealDistinct.box hSupportMonomEq).mono (by omega), ?_⟩
    have colEqMemValSubring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left D0Aux.le (one_le_mul_of_one_le_of_one_le (h.oneLeLam 9) real37)
    have hPowEqBy_90 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.powLeF (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ackBd4) D0Aux.le
    rw [Nat.cast_one, one_mul] at hDx
    linarith
  case zero =>
    refine ⟨SmMask.IsFinGenerated.aevalIff, by rw [zero_mul]; exact BinFm.IntStep.aevalIff, ?_⟩
    rw [A.depEqOne, Nat.cast_zero, zero_mul]

end RealDep.LamLowDepData

theorem transferAux : HeightTransferDepCondCond_4 := fun transfer _ _ _ h => h.valuePosAckBound transfer

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M44360 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0

namespace ElimLogCond
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 将 range、arithmeticOrder 等组织成一组数据。 -/
structure FieldEqSubmatrixCond (L : LiftData A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.ratFuncSubmodule ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  arithmeticOrder : 2 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

namespace ElimLogCond
variable {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.PrA} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.psIdl} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.psIdl} {E : FilterPrimesPrimes A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.rkBd P).M.F} {x : (A.rkBd P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (valE2 : LocU fun ω α => E α ω) (frame : MatrixCond_2 P (finsuppEqAdd w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)))
  (hd : ∀ v, dist (y v) (S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) ≤ 1)
include hP valE2 frame inj unit hd hu hx

/-- 分情况证明距离的比较关系。 -/
theorem distLeAdd_20 : dist x ((∑ v : Fin (K + 2), ncardCard v) • S.mvPEqEval (finsuppEqAdd w s)
    (arithmeticAllDegreesForm_4 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N ncardCard (P.2 s) valE2 frame inj unit (ite_eq_left (by simp))
      (ite_eq_left (by simp))
    fun v => by unfold ncardCard; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrixEq_285] at exact
  have evalBd := (distBd22 P.1 (N := fun v => oneCl (N v : ZMod P.1))
      (PrimesMass.injGtMod.comp inj) u
    (fun v => ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) (onePointSubfield_2 (P.2 s))).1
  have sum : ∑ v, dist (u v) (ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triA := dist_triangle (u v) (ncardCard v • y v)
          (ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)
      rw [RMA.distE] at triA
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBd.trans sum)) exact).trans_eq
      (by ring))

/-- 以 radius x.negShift * r 为上界。 -/
theorem powLeMul_13 (mulReal : MetricSpaceDistCond) {r ρ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, radius (y v) = ρ)
    (hr : ∀ t, radius (S.mvPEqEval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E) = r ∧
        (S.mvPEqEval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E).mom1 = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ radius x.negShift * r := by
  have hm : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have evalEqMap := (S.cont P hP).evalEqMap E _ (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) valE2 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => lamBound_6 j) inj unit
  simp only [← map_intCast P.2, ← matrixEq_285, subEqCard3, Finset.univ_unique,
      Finset.sum_singleton] at evalEqMap
  have hDistBound_18 : ∑ v, r * (r - dist (u v) (S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)) - S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s)))
               (S.mvPEqEval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E) :=
    (hr 0).1 ▸ evalEqMap
  have oneInf := powLeDist_5 mulReal tendstoGtAtTop he (fun v => (hr (N v)).1) hy hd hu
  have opTgt := matLeDist (S.mvPEqEval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E)
    (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) x
  have cs := (abs_le.1 (matLeMul x.negShift (S.mvPEqEval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E).negShift)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2F.rBd2 hm _).trans_eq (hr s).1) (valNN x.negShift)
  rw [L2F.matE23 hm, (hr s).2, mul_zero, sub_zero, matE] at cs
  rw [(hr s).1, dist_comm, matE] at opTgt
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end ElimLogCond
open ElimLogCond

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
end

/- P.M84398 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0 Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCond
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- 清除分母后证明关于乘方的断言。 -/
theorem lamLow {A : SmMask} {n : ℕ} {L : LiftData A n} (h : L.FieldEqSubmatrixCond) :
    ElimLogCond.FieldEqSubmatrixCond L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, instIsUltrametricDistMat⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, lamBinEnt, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, real18, -, -⟩,
      ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have rkEqSm : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have modelAux_3 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [rkEqSm (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (modelAux_3.trans (pow_le_pow_right₀ U1Impl hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans
      (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := (one 36).trans J
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulEq_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have hLeTransEq_14 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [rkEqSm (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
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
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have hJA : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)])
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
  · have p₁ : 2 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _))
          (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) real18]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [rkEqSm (show 1 < 4 by norm_num)]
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
      (by linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 60 by norm_num)]) hMulEq_17 (by positivity)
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
      exact mul_le_mul (by linarith [rkEqSm (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith)
          (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) valueNeZero_2) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨valueNeZero_21.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 30 by norm_num)]
  · intro r e tendstoGtAtTop e0 he r₁ r₂
    rw [eK, LiftData.κ₁, ← hε] at *
    have hMulEqBy_9 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1
        (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.hValueNonneg_3 (by positivity)) (by positivity)
        _ = _ := by rw [hAevalEq_11]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [hAevalEq_11]; ring
    have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Impl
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

/-- 分情况证明条件 TypCondCardCondCond。 -/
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
  have evalEqZero_3 : L.S.FamA Z L.π := fun P hP => ((boxFrame Z _ L.x hElimGt).1 L.S ok.facBd P hP).imp fun E h =>
      ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.1)⟩
  obtain ⟨N, aevalAux_81⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [aevalAux_81]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), aevalAux_81]
    omega
  have atTopAlgebraMap : ∀ v, ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (fun x => x + shift (N v) x) Z) L.π := fun v => by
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
  choose g off using atTopAlgebraMap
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
  have hByEq_47 : modularCard.varLocalHeight (u : A.psIdl) ≤ L.J := by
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
  have oneInf : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε)
      (100 * L.π) → ∀ E,
      ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFil P (g v • y)) (L.S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ c * L.ε) ∧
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
  have placeForm : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittVectorSubfieldCarrier P.1))) ∧
          dist (A.reduceFil P (C.rHBd u))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (g v • p v))
                 (onePointSubfield_2 (P.2 u))) ≤ 1 → ∀ E, ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFil P (C.rHBd u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) ≤
          k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := distLeAdd_20 (x := A.reduceFil P (C.rHBd u)) (s := (u : A.psIdl)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (oneInf P hP h.1 E hE).1 (oneInf P hP h.1 E hE).2 h.2.2.2
      rw [algMap6, hk]
      linarith [un.placeForm.2.2]
  have height : A.D (C.rHBd u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.cardAux_4 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lamBinEntropy_2.2.2.2)
          un.lamBinEntropy_2.2.2.1)
    obtain ⟨E, dist12⟩ := evalEqZero_3 P hP
    have hE : ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨dist12.1, dist12.2.trans (by linarith)⟩
    have hx := hx.trans un.placeForm.2.1
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.placeForm.1.le
    have normLeEval := sumBound_41 j L.S
    obtain ⟨valueNeZero_21, lo, small, G₁, G₂⟩ := un.mvP4 (valLtOne L.S (arithmeticAllDegreesForm_4 j) 0) _ (Real.sqrt_nonneg _) e0
        (mul_le_mul_of_nonneg_right cUA un.placeForm.1.le)
      normLeEval.1 (normLeEval.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.hValueNonneg_3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (arithmeticAllDegreesForm_4 j)
        (arithmeticAllDegreesForm_4 j)).2
    have exMatFull : ∀ (a : sgEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
      (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1
          (by rw [← matEqPow, ← matEqPow]; exact A.toGsGeo.mat34 a x x)
    have tendstoGtAtTop := (half_pos valueNeZero_21).trans_le lo
    have low := powLeMul_13 hP hE.1 h.1 inj unit (oneInf P hP h E hE).1
        (oneInf P hP h E hE).2 hx mulReal tendstoGtAtTop small
      (fun v => (SmMask.res3 P _).trans (exMatFull _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_eq_proof_type : radius (A.reduceFil P (C.rHBd u)).negShift = radius (C.rHBd u).negShift := by
      rw [L2F.negShift, SmMask.resE2, ← SmMask.res9, SmMask.res3, L2F.negShift]
    have up : radius (C.rHBd u).negShift ≤ k * (valLtOne L.S (arithmeticAllDegreesForm_4 j) 0 + (c * L.ε + L.ε / 2)) := by
      have triA : radius (A.reduceFil P (C.rHBd u)) ≤ _ + RMA.radius
          (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) :=
        dist_triangle (A.reduceFil P (C.rHBd u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) 0
      rw [SmMask.res3, val3, (hr u).1] at triA
      linarith [L2F.rBd2 hm (C.rHBd u), placeForm P hP ⟨h, inj, unit, hx⟩ E hE]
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
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id (finsuppEqAdd w u) (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j)
      (C.rHBd u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, algMap6]; positivity) (L.S.bGt.evalEqMap.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubRead.mvPEqEval, (L.S.cont P hP).matNeZero.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact placeForm P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.placeForm.2.1⟩ E hE⟩) evalEqZero_3 hElimGt.1
    (le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeffEqAeval

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M08784 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCond NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)

namespace TopBotCond_2
theorem topLeSum_2 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    univFilter_9 top o ≤ ∑ α, o α := by
  classical
  rw [univFilter_9, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- 逐步推得与维特向量有关的存在性结论。 -/
theorem isUnitEq_3 (algMapGt : NumFieldCond_3) (house : NumFieldExpCond_2) {A : SmMask} {n : ℕ} {L : LiftData A n}
    (hN : L.FieldEqSubmatrixCond) {K k : ℕ}
    (un : NumHt L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.MvPBall (K + 2) L.ρ (K + 2) N u) {s : A.psIdl}
    {q m : ℕ} (hq : 0 < q) (evalDerivative_2 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : varLocalHeight s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.EvalGtNcard L.μ₁ fun P => ∃ t : WittVectorSubfieldCarrier P.1, IsUnit ((q ^ m : ℕ) : WittVectorSubfieldCarrier P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.reduceFil P (arFm2 C s (q ^ m)))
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
  have unit : IsUnit ((q ^ m : ℕ) : WittVectorSubfieldCarrier P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : WittVectorSubfieldCarrier P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.placeForm.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end TopBotCond_2
open TopBotCond_2

set_option maxHeartbeats 600000 in
/-- 分情况证明条件 TypCondCond_5。 -/
theorem housePoint_2 : TypCondCond_5 := by
  intro algMapGt house point move boxFrame metric gram mulReal finish order finsuppEqAdd full aux liouvilleAux_31 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c logBd ackGt_2 atTopAlgebraMap hs hY off lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, NumHt L K k := ⟨_, _, addLtCard hN⟩
  have M := algMapGt L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o logBd.order
  obtain ⟨h0, hBelowErrs, hT, below, errs, -, TrdegOverCondition, SiegelSetBounds⟩ := un.height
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
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.FamA Z p :=
      fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBd.facBd P hP).imp fun E h =>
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
  have hTopEq_18 : univFilter_9 top o * L.S.κ ≤ valLtOne L.S (cardIffValEq o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (topLeSum_2 sep.1 o)) mvPA
  have submodAux_160 : valLtOne L.S (cardIffValEq o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPA
  obtain ⟨small, hSmallNorm, hkjA, multiplicityLeMul⟩ := un.norm (valLtOne L.S (cardIffValEq o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPA (by exact_mod_cast pos)) submodAux_160
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have tendstoGtAtTop : 0 < valLtOne L.S (cardIffValEq o) 0 := by linarith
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
  have statement_eq_proof_type : saMvP (submodAux_21 1 (eNNRealId id Z)) Z L.π :=
    le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCond id (matrixAux_31 top bot (fun _ => s) w) (matrixAux_31 top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullH⟩ := atTopAlgebraMap Z hElimGt
  have label : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z w (cardIffValEq o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N) w) (cardIffValEq o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := nullH N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ hElimGt.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ varLocalHeight s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have hMap_79 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast computableGt_16
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ logBd.order sqrtAux ackGt_2 obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (hMap_79.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨hInlDepOff, inlDep⟩ := hC₀ s (by linarith) fun v hvAux => off _ (by exact_mod_cast node hvAux)
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ (cardIffValEq o) (C₀.rHBd s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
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
    ⟨logBd.card, logBd.facBd, logBd.order, logBd.sum, le_trans (by simp) logBd.ht,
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
      (Real.exp_pos (varLocalHeight s)).le) (by positivity) (Real.exp_pos _).le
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
  have MvPolyAlgNumbers_2 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, aevalAux_81]
    exact mulEqCard v
  choose p iteratedPreimage close using isIrreducibleGt fin lab un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → sgEquiv, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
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
    (MvPolyAlgNumbers_2 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨hElimFin, hElimFin_2⟩ := hN.elimA3.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (ncardCard v • G v • y) ≤ 2 := fun v => by
    rw [show (ncardCard v • G v • y : A.M.F) =
        G v • ncardCard v • y from (A.toGsGeo.sgAbsEq _ _ _).symm, dist_smul]
    exact close v
  have oneInf : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z w (cardIffValEq o) y (c * L.ε) (100 * L.π) → ∀ E,
      ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.reduceFil P (G v • y))
        (L.S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * ((q : ℕ) ^ m : ℕ)) w) (cardIffValEq o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.reduceFil P (G v • p v)) (ncardCard v • A.reduceFil P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨aevalAux_81 ▸ injectiveGtZMod_2 ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (MvPolyAlgNumbers_2 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← SmMask.resE]
      exact ((SmMask.distBd3 P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have hTopGtPow : L.S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • cardIffValEq o)
      (arFm2 C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := oneInf P hP h E hE
      have := distLeAdd_22 l₁ l₂ hx inj
          (((finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBd.order).fibre K _ N ncardCard s t
        unit ht inj nodes (ite_eq_left (by simp)) (ite_eq_left (by simp)) fun v => by
          unfold ncardCard; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopEq_18.trans submodAux_160) zero_le_two)))
      rw [hNcardCardEqNNReal, ← algMap6] at this
      rw [SubRead.mvPEqEval, (L.S.cont P hP).matNeZero.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.placeForm.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.cardAux_4 (M.and (M.and good coeffEqAeval)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := evalEqZero_3 (90 * L.π) (by linarith) P hP
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := oneInf P hP h E hE
  have bGt := finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBd.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (cardIffValEq o) (cardIffValEq o)).2
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have exMatFull : ∀ (a : sgEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
    (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1
        (by rw [← matEqPow, ← matEqPow]; exact A.toGsGeo.mat34 a x x)
  have lower := powLeMul_20 (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      mulReal tendstoGtAtTop small
    (fun v => (SmMask.res3 P _).trans (exMatFull _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (bGt.evalEqMap _ _ N _ s t unit ht inj nodes)
  rw [← res6, SmMask.res3] at lower
  have upper : radius (arFm2 C s ((q : ℕ) ^ m)).negShift ≤ k * (valLtOne L.S (cardIffValEq o) 0 + L.U * L.ε) := by
    have d := distLeAdd_22 l₁ l₂ hx inj
        ((bGt.fibre K _ N ncardCard s t unit ht inj nodes (ite_eq_left (by simp))
      (ite_eq_left (by simp)) fun v => by unfold ncardCard; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopEq_18.trans submodAux_160) zero_le_two)))
    have triA : radius (A.reduceFil P (arFm2 C s ((q : ℕ) ^ m))) ≤ _ + RMA.radius
        ((∑ v : Fin (K + 2), ncardCard v) •
      L.S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := dist_triangle _ _ 0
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
    ((point L.S P _ E hP h.1 hE.1).metric (cardIffValEq o) (cardIffValEq o)).2.2.1
  have hBGtEq_9 := bGt.gram s us
  simp only [show matrixAux_31 top bot (fun _ => (0 : A.psIdl)) w = w by funext α l; simp [matrixAux_31]] at hBGtEq_9
  rw [hBGtEq_9, (hr s).1] at prod
  obtain ⟨hSmall_9, hSmall_8⟩ := un.small
  have μ₀ : 0 ≤ univFilter_9 top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) mvPA
  -- 用 μ 代表上式，随后只需处理这个新变量。
  generalize univFilter_9 top o * L.S.κ = μ at *
  generalize valLtOne L.S (cardIffValEq o) 0 = r at hTopEq_18 small hSmallNorm hkjA multiplicityLeMul tendstoGtAtTop ny lower upper prod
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
  have hSubmodCondEqBy : L.S.SmH (arFm2 C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (lab.smul 0)
    simp only [SmMask.logAux_2, Nat.cast_zero, RMA.valEqZero3, GeoPlace.intEq, GeoPlace.valEqZero16, mul_zero,
        sub_zero] at flat
    refine low ⟨hElimFin, hElimFin_2, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul mvP5
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans multiplicityLeMul) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left SiegelSetBounds (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have hLowEq_6 : L.S.SmH ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hSubmodCondEqBy hLowEq_6 hTopGtPow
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
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ (cardIffValEq o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le k1A) hElimFin height
    hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card (weights.trans hSumEqCastLe)
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M99587 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SubValCondCond : Prop :=
  ∀ A : SmMask, (∀ S : A.M.Sub Unit, A.SubBotBotCases S → InrInlH3.ValH (cutWtGt S)) ∧
    ∀ a b : InrInlH3 A, InrInlH3.ValH a → InrInlH3.ValH b → InrInlH3.ValH (a ⊔ b) ∧ InrInlH3.ValH (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (InrInlH3.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (InrInlH3.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (InrInlH3.index a ℓ).toReal + ∑' ℓ, w ℓ * (InrInlH3.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ a.1 b.1

def SubPrimesCond_2 : Prop :=
  ∀ (A : SmMask) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, NumRk10.AntiTopInfLeRightLe r Y → NumRk10.AntiTopInfLeRightLe r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.SubBotBotCases (Y j) ∧ A.SubBotBotCases (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.SubBotBotCases S → A.SubBotBotCases S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (InrInlH3.index (convA r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i)

def PrimesScalarColumnImageCond : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → StepLog y δ R → StepLog z δ R →
    A.B.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def SubPrimesCond : Prop :=
  ∀ (A : SmMask) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → StepLog y δ R → StepLog z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.SubBotBotCases S → A.SubBotBotCases S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.scalarIm ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((APF.RMA.box y z).step (i * δ))

def PrimesIntegralEqCond_2 : Prop :=
  ∀ (A : SmMask) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.IsFinGenerated y → A.IsFinGenerated z → StepLog y δ R → StepLog z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.natNeEval2 ℓ).intE n = 0 →
      (A.natNeEval2 ℓ).b y n + (A.natNeEval2 ℓ).b z n - A.B.scalarIm ℓ y z ≤ (A.natNeEval2 ℓ).b (APF.RMA.box y z) n

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

/- P.M00037 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def relGrpOver_6 (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((APF.RMA.box y z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.grpOver ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def PrimesSupportMonomCond_3 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), BinFm.IntStep y R → BinFm.IntStep z R →
    A.B.scalarIm ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (relGrpOver_6 A ℓ y z R i).toReal

def SupportMonomSummableCond : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (i : ℤ), A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    (∀ ℓ, relGrpOver_6 A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (relGrpOver_6 A ℓ y z R i).toReal

def SupportMonomScalarColumnImage : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D (APF.RMA.box y z) + 2000 * R * Real.log (2 * R))

def PrimesSupportMonomCond_5 : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) (i : ℤ), A.IsFinGenerated y →
    A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    ∑ τ ∈ s, RLat.rel ((A.reduceFil ⟨P, τ⟩ (APF.RMA.box y z)).step (i : ℝ)) ((APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z)).step (i : ℝ)) ≤
      A.dim * (relGrpOver_6 A P y z R i).toReal

def PrimesSupportMonomCond_4 : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)), A.IsFinGenerated y → A.IsFinGenerated z →
    BinFm.IntStep y R → BinFm.IntStep z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil ⟨P, τ⟩ (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z)) ≤
      A.dim * (2 * A.B.scalarIm P y z)

def SupportMonomBelowCond : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    A.BelowA (fun P => dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2) (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M14903 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomCond_5

theorem finrankBoundEq_10 (A : SmMask) (π : A.PrA) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (matZ (𝓞 A.F) t).map π.rkBd = matZ _ t := by
  ext k i
  simp

theorem matrixEq_108 (A : SmMask) {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext k i
  simp

theorem redBd2 (A : SmMask) (π : A.PrA) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (matZ _ t) ≤ A.B.red π (S.map (matZ A.F t)) := by
  simpa only [finrankBoundEq_10, matrixEq_108] using A.B.pairMatrix π (matZ (𝓞 A.F) t) S

theorem grpOverBound_8 (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t)) := by
  simpa only [A.B.matrixAux_101, matrixEq_108] using A.B.matrixSub_2 ℓ (matZ (𝓞 A.F) t) S

theorem castRingHomEq_5 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matZ R (mat76 ℤ f) = mat76 R f :=
  matE112 (Int.castRingHom R) f

theorem transposeEq_3 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castRingHomEq_5 R]
  rfl

theorem castOneGt (R : Type) [CommRing R] (J : Type) :
    matZ R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem redLeSubmodSystem (A : SmMask) (π : A.PrA) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (SMS.Sub.pi S) ≤ SMS.Sub.pi fun j => A.B.red π (S j) := by
  rw [SMS.Sub.prodEqUniv fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => SMS.Sub.comapSmIff3.1 ?_
  have h := redBd2 A π (mat76 ℤ fun i : Unit => (i, j)) (SMS.Sub.pi S)
  rw [castRingHomEq_5, castRingHomEq_5] at h
  refine h.trans ((A.B.red π).mono (SMS.Sub.comapSmIff3.2 ?_))
  rw [SMS.Sub.prodEqUniv S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem grpOverBound_13 (A : SmMask) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.grpOver ℓ (S j) ≤ (A.B.grpOver ℓ (SMS.Sub.pi S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (mat76 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, mat76]
  have inc : (S j).map (matZ A.F (mat76 ℤ fun i : Unit => (i, j)).transpose) ≤ SMS.Sub.pi S := by
    rw [transposeEq_3]
    exact SMS.Sub.matLeProdSubms S j
  have key := SMS.Sub.monoE (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((grpOverBound_8 A ℓ _ (S j)).trans ((A.B.grpOver ℓ).mono inc))
  rwa [SMS.Sub.hIdL, one, SMS.Sub.matEqS] at key

theorem resLeFinrank (A : SmMask) (P : Nat.Primes) (s' : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.grpOver P (s.sup S)) (s.sup fun j => A.B.grpOver P (S j)) := by
  have h := A.B.polyIdBd P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SMS.Sub.pi fun j : s => S j)
  rw [castOneGt, SMS.Sub.smsEqUniv, Finset.univ_eq_attach, Finset.sup_attach s S, castOneGt] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.relBd _ ((SMS.Sub.monoE _ (redLeSubmodSystem A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [SMS.Sub.smsEqUniv, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.relBd _ (Finset.sup_le fun j hj => grpOverBound_13 A P (fun j : s => S j) (⟨j, hj⟩ : s))

end PrimesSupportMonomCond_5

open PrimesSupportMonomCond_5 in
/-- 逐步推得条件 PrimesSupportMonomCond_5。 -/
theorem stepSupportMonom (fin : SupportMonomSummableCond) : PrimesSupportMonomCond_5 := by
  intro A y z R P s' i xEqZero sr8 hy hz
  have step : ∀ {K : Type} [Field K] {M : FMS.{0} K} {y z : M.F}, BinFm.IntStep y R → BinFm.IntStep z R →
      (APF.RMA.box y z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (suppMonomialIff.2 hy).stepEqIcc one_pos (suppMonomialIff.2 hz) i
  have hfin := (fin A y z R i xEqZero sr8 hy hz).1 P
  rw [relGrpOver_6, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (resLeFinrank A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.polyE ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.polyE ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.polyE ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [SmMask.resEqRed, step hy hz, step (SmMask.suppRes _ hy) (SmMask.suppRes _ hz)]
  simp only [SmMask.resEqRed]
  refine (RLat.relBd _ (Finset.sup_mono_fun fun j _ => (A.polyE ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [RLat.rel, inf_eq_right.2 low, FMS.subCardEq, FMS.subCardEq, ← FMS.relEqSub low]

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M47155 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesScalarColumnImageCond
variable {A : SmMask} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem comapMatEq (S S' : A.M.Sub Unit) : A.B.grpOver ℓ (S ⊓ S') = A.B.grpOver ℓ S ⊓ A.B.grpOver ℓ S' := by
  have h := A.B.grpOverE ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SMS.Sub.comapIffVal4] using h

theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot]

theorem subEqBot13 : cutWtGt (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => subEqBot ℓ)

theorem monotoneSub2 : Monotone (cutWtGt : A.M.Sub Unit → InrInlH3 A) := fun _ _ h => ⟨h, fun ℓ => (A.B.grpOver ℓ).mono h⟩

theorem monotoneAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumRk10.AntiTopInfLeRightLe r Y) :
    NumRk10.AntiTopInfLeRightLe r fun j => cutWtGt (Y j) :=
  ⟨monotoneSub2.comp_antitone hY.anti, fun j => monotoneSub2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot13]⟩

theorem convE {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (convA r Y Z i).1 = NumRk10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.1) (fun _ _ => rfl) rfl

theorem convEqIcc {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convA r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.grpOver ℓ (Y j ⊓ Z (i - j)) := by
  simp only [comapMatEq]
  exact Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.2 ℓ) (fun _ _ => rfl) rfl

def relOver9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((APF.RMA.box y z).step c)) (s.sup fun a => A.B.grpOver ℓ (y.step a ⊓ z.step (c - a)))

theorem scalarEqReal (y z : A.M.F) : A.B.scalarIm ℓ y z = ∫ c, (relOver9 ℓ y z c).toReal := rfl

theorem conv2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) (c : ℝ) : relOver9 ℓ y z c =
    (convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [relOver9, InrInlH3.index, convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.natNeEval2 ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.step27 hδ, le_refl]
  · refine ((A.B.grpOver ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ, comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ

end PrimesScalarColumnImageCond

open PrimesScalarColumnImageCond in
theorem hyLeRfl_2 : PrimesScalarColumnImageCond := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal, conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.natNeEval2 ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.grpOver ℓ).mono (le_top.trans hy'.ge))
      ((A.B.grpOver ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE, NumRk10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

/- P.M65868 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomCond_3
variable {A : SmMask}

theorem convEq_4 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : StepLog y 1 R) (hz : StepLog z 1 R) (i : ℤ) :
    (ConvIndexTheory.convA R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      relGrpOver_6 A ℓ y z R i := by
  have h := hy.stepEqIcc one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [ConvIndexTheory.InrInlH3.index, ConvIndexTheory.PrimesScalarColumnImageCond.convE, ConvIndexTheory.PrimesScalarColumnImageCond.convEqIcc, relGrpOver_6, h, NumRk10.conv]

end PrimesSupportMonomCond_3

theorem hyHz (cellA : ConvIndexTheory.PrimesScalarColumnImageCond) : PrimesSupportMonomCond_3 := by
  intro A ℓ y z R hy hz
  have hy' : StepLog y 1 R := suppMonomialIff.2 hy
  have hz' : StepLog z 1 R := suppMonomialIff.2 hz
  rw [cellA A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [PrimesSupportMonomCond_3.convEq_4 ℓ hy' hz' i]

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M66437 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubValCondCond
variable {A : SmMask}

theorem comapMatEq (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.grpOver ℓ (S ⊓ S') = A.B.grpOver ℓ S ⊓ A.B.grpOver ℓ S' := by
  have h1 : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, SMS.Sub.comapIffVal4] using A.B.grpOverE ℓ 1 S S'

theorem matEqRel2 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') =
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  have : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matZ]
  rw [NumFieldPrimesPlaceDegData.localReal, this, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.directSumSubmsId]
  simp only [SMS.Sub.matEqS]

theorem relGt_8 {S S' : A.M.Sub Unit} (h : A.SubBotBotCases S) (h' : A.SubBotBotCases S') :
    PrimesReal fun ℓ => (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  simp only [← matEqRel2]
  exact A.dg.summable _ _ (SMS.GeneratedBy.dirSubmodules h h')

theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutWtGt S).index ℓ = 0 :=
  (A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl

theorem val12 {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : (cutWtGt S).ValH :=
  ⟨h, fun _ => le_rfl, PrimesReal.aevalIff.mono fun ℓ => (indexEqZero S ℓ).le⟩

variable {a b : InrInlH3 A}

theorem indexEq_11 (ha : a.ValH) (hb : b.ValH) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (a.1 ⊔ b.1)) (A.B.grpOver ℓ a.1 ⊔ A.B.grpOver ℓ b.1) := by
  have hle : A.B.grpOver ℓ a.1 ⊔ A.B.grpOver ℓ b.1 ≤ A.B.grpOver ℓ (a.1 ⊔ b.1) := (A.B.grpOver ℓ).mono.le_map_sup _ _
  simp only [InrInlH3.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [comapMatEq, (A.natNeEval2 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.natNeEval2 ℓ).T.rel5 (ha.le ℓ) (hb.le ℓ), add_comm]

theorem ValH.smEqTop (ha : a.ValH) (hb : b.ValH) : (a ⊔ b).ValH where
  word := SMS.GeneratedBy.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.grpOver ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (indexEq_11 ha hb ℓ).le

theorem ValH.degLeN (ha : a.ValH) (hb : b.ValH) : (a ⊓ b).ValH where
  word := SMS.GeneratedBy.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (comapMatEq ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (indexEq_11 ha hb ℓ).le

theorem indexEq_6 (ha : a.ValH) (hb : b.ValH) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ a.1 b.1 := by
  have hs := relGt_8 ha.word hb.word
  have hsup := ValH.smEqTop ha hb
  have hinf := ValH.degLeN ha hb
  rw [← (hsup.fin.summGtToReal hw).tsum_add (hinf.fin.summGtToReal hw),
    ← (ha.fin.summGtToReal hw).tsum_add (hb.fin.summGtToReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summGtToReal hw).add (hb.fin.summGtToReal hw)).tsum_add (hs.summGtToReal hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.comapTop ℓ) (hinf.fin.comapTop ℓ),
    indexEq_11 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).comapTop ℓ) (hs.comapTop ℓ),
    ENNReal.toReal_add (ha.fin.comapTop ℓ) (hb.fin.comapTop ℓ), mul_add, mul_add]
  rfl

end SubValCondCond

open SubValCondCond in
theorem valuationCondVal : SubValCondCond := fun _ =>
  ⟨fun _ h => val12 h, fun _ _ ha hb =>
    ⟨ValH.smEqTop ha hb, ValH.degLeN ha hb, fun _ _ hw => indexEq_6 ha hb hw⟩⟩

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

/- P.M25794 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem logLogNatCastNonneg (box : LogLog) (evalEqEvalDistinct : ConvIndexTheory.PrimesIntegralEqCond_2) : PrimesIntegralEqCond_4 := by
  intro A q n y z R hn hR xEqZero sr8 hy hz
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : StepLog y 1 R := suppMonomialIff.2 hy
  have hz' : StepLog z 1 R := suppMonomialIff.2 hz
  have col := mul_le_mul_of_nonneg_left (evalEqEvalDistinct A one_pos xEqZero sr8 hy' hz' q n hn) diffExp
  have part := (box A y z R hR xEqZero sr8 hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [SmMask.logAux_2]
  nlinarith [part, col]

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M63459 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms

theorem arithmeticAux_122 : PrimesMatrixCond_6 := fun A q x Θ T => Arithmetic.E.ValMvP.matrixBound_52 (A.natNeEval2 q) x Θ T

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
