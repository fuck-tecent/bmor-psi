import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry7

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

/- P.M69108 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes)
namespace BlockCopies
/-- 汇集V、R等数据。 -/
structure MetDep (A : SmMask) (n : ℕ) where
  V : Type
  R : Type
  gramA : Fintype V
  gram2 : DecidableEq V
  gram3 : Fintype R
  gramAux_5 : DecidableEq R
  Z : V → sm16
  z : V → ℝ
  w : R → V → A.psIdl
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
/-- 给出Fintype的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : Fintype s.V := s.gramA
/-- 给出DecidableEq的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : DecidableEq s.V := s.gram2
/-- 给出Fintype的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : Fintype s.R := s.gram3
/-- 给出DecidableEq的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : DecidableEq s.R := s.gramAux_5
variable {A : SmMask} {n : ℕ}
/-- 要求LocMes等条件同时成立。 -/
def ElimInlInrCond (K : RealDep A n) (s : MetDep A n) (p : sgEquiv × (s.V → sm16)) : Prop :=
  LocMes (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.ssrMvP (Sum.elim s.Z p.2) (inlInr_4 s.w s.w) (inlInr_5 s.a s.a) ((APF.RMA.box (s.y) (p.1 • s.y)))
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 * valLtOne K.S s.a 0
open Classical in
/-- 按条件分段定义comapEqVal。 -/
def comapEqVal (K : RealDep A n) (s : MetDep A n) : sgEquiv × (s.V → sm16) :=
  if h : ∃ p, ElimInlInrCond K s p then h.choose else (1, s.Z)
/-- 由comapEqVal推出ElimInlInrCond。 -/
theorem unfoldAux_11 {K : RealDep A n} {s : MetDep A n} (h : ∃ p, ElimInlInrCond K s p) :
    ElimInlInrCond K s (comapEqVal K s) := by
  unfold comapEqVal
  split
  · next h' => exact h'.choose_spec
  · contradiction
/-- 由s.V构造next。 -/
def next (K : RealDep A n) (s : MetDep A n) : MetDep A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  gramA := inferInstance
  gram2 := inferInstance
  gram3 := inferInstance
  gramAux_5 := inferInstance
  Z := Sum.elim s.Z (comapEqVal K s).2
  z := Sum.elim s.z s.z
  w := inlInr_4 s.w s.w
  a := inlInr_5 s.a s.a
  y := (APF.RMA.box (s.y) ((comapEqVal K s).1 • s.y))
  e := 2 * s.e + 1
  c := 2 * s.c + 1
/-- 定义dAt的取值规则。 -/
def dAt (K : RealDep A n) (s₀ : MetDep A n) : ℕ → MetDep A n
  | 0 => s₀
  | l + 1 => next K (dAt K s₀ l)
/-- 汇集hElimGt、size等数据。 -/
structure SizeCardRepGramData (K : RealDep A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : MetDep A n) : Prop where
  hElimGt : LocMes s.Z s.z 0
  size : ∀ α, K.realAux_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.ssrMvP s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.tiA 60 + 1)
  logLeRk : s.c + 1 = 2 ^ (l + 1)
  gram : valLtOne K.S s.a 0 = √2 ^ l * g
/-- 由线性关系推出幂的上界。 -/
theorem powLeExp {K : RealDep A n} (hK : K.LamLowDepData) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]
/-- 由线性关系推出SizeCardRepGramData。 -/
theorem powBoundPowSucc {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmSubgroupEquivCond_2) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MetDep A n} (hl : l < K.j₀) (I : SizeCardRepGramData K N g l s) :
    SizeCardRepGramData K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := powLeExp hK hl
    have h₂ := hK.powBoundAux_13 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.logLeRk]
  obtain ⟨g', Z', elimAux_171, hrep, transvectionAux_6⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.hElimGt I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := unfoldAux_11 ⟨(g', Z'), elimAux_171, hrep, transvectionAux_6⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.tiA 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.logLeRk]
  · change valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring
/-- 验证SizeCardRepGramData。 -/
theorem dataAt_3 {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmSubgroupEquivCond_2) {N : ℕ} {g : ℝ} {s₀ : MetDep A n}
    (h₀ : SizeCardRepGramData K N g 0 s₀) : ∀ l ≤ K.j₀, SizeCardRepGramData K N g l (dAt K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => powBoundPowSucc hK hD hl (dataAt_3 hK hD h₀ l (Nat.le_of_succ_le hl))
/-- 由线性关系推出K.SubmCond_8等条件同时成立。 -/
theorem submCondLePow {K : RealDep A n} (hK : K.LamLowDepData) (hM : ArithCond_8) (hB : SubmCardCond_5) (hR : FamDistCond)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : MetDep A n} (hl : l ≤ K.j₀)
    (I : SizeCardRepGramData K N g l s) :
    K.SubmCond_8 (K.Q ^ 43) s.y ∧ radius s.y.negShift ≤ √2 ^ l * g + 2 ^ l * (2 * K.tiA 60) := by
  have h₄ := powLeExp hK hl
  have indepAux_50 := hK.powBoundAux_13 (i := 42) (j := 43) (by norm_num)
  have hPowBoundEq_6 := hK.powBoundAux_13 (i := 42) (j := 59) (by norm_num)
  have hPowBoundEq_4 := hK.powBoundAux_13 (i := 57) (j := 60) (by norm_num)
  have hcnt := I.logLeRk
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hfam := ((hB K hK).1 s.Z s.z 10 I.hElimGt I.size hcard (by norm_num)).1
  have sqrtLog_7 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hfam I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsionPoints_2 := hK.oneBound_7 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsionPoints_2 h2
  have hErrBd := I.err
  rw [I.gram] at sqrtLog_7
  linarith [(abs_sub_le_iff.1 sqrtLog_7).1]
end BlockCopies
open BlockCopies in
/-- 化简后证明DepH。 -/
theorem hsizeHcard : DepH := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y elimAux_171 hsize hcard hrep
  let s₀ : MetDep A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.tiA 60, 1⟩
  have h₀ : SizeCardRepGramData K (K.Q ^ 15 * 2 ^ K.r) (valLtOne K.S a 0) 0 s₀ :=
    ⟨elimAux_171, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (dAt K s₀ l).y, fun l => (comapEqVal K (dAt K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact submCondLePow hK hM hB hR le_rfl hl (dataAt_3 hK hD h₀ l hl)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF RMA
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (mvPA : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2Core : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have mul8 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs mvPA
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have finsuppStrictBd : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg mvPA e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have castHomEq : k * e ≤ k := mul_le_of_le_one_right mvPA e1
  have he2Core : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]
/-- 由线性关系推出该结论。 -/
theorem hdistLog : DepCondHeightTransferCond := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJA hδ hdist hb hX hY
  show (k : ℝ) * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
  have hX' : -A.logAux_2 q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X := hX
  have hY' : A.logAux_2 q Λ x ≤ Y := hY
  have hLogEqHdist : Real.log q * dist p Λ ≤ J * (radius x.negShift + δ) := hdist
  have hb' : Real.log q * (A.natNeEval2 q).b x Λ + J * radius x.negShift ^ 2 - δ * J * radius x.negShift ≤
      Real.log q * (A.natNeEval2 q).b x p := by
    rw [← matEqPow]; exact hb
  have hI : A.IsFinGenerated ((k : ℝ≥0) • L2F.ofLatEl T) := (SmMask.IsFinGenerated.adjTop hT).smul _
  have hIR : BinFm.IntStep ((k : ℝ≥0) • L2F.ofLatEl T) R :=
    ((Ultralimits.InfLeSupIsLat.ceilNonposOne T).smul k).mono (by simpa using hk)
  have hind : A.logAux_2 q p ((k : ℝ≥0) • L2F.ofLatEl T) = -((k : ℝ) * A.poly2 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have prodMulDistribHprod : A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤
      A.logAux_2 q p x + A.logAux_2 q p ((k : ℝ≥0) • L2F.ofLatEl T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • L2F.ofLatEl T) R hp hR hx hI hxR hIR
  have hlip : |A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) - A.logAux_2 q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T)))| ≤
      Real.log q * (radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift * dist p Λ) :=
    (hB.evalBd q p Λ hp hΛ).2.1 _
  have hAbsLeEq := (abs_le.1 hlip).1
  have hxp : A.logAux_2 q p x = A.logAux_2 q Λ x + Real.log q * ((A.natNeEval2 q).b x Λ - (A.natNeEval2 q).b x p) := by
    unfold SmMask.logAux_2; ring
  have e1 : radius (L2F.ofLatEl T).negShift ≤ 1 := by
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
    have exComputableCase := (Ultralimits.InfLeSupIsLat.ceilNonposOne (M := A.M) T).exComputableCase.filterLeB
        (Nat.cast_nonneg _) hm.le
    exact (L2F.rBd2 hm _).trans (by simpa using exComputableCase)
  have hV : ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift = (APF.RMA.box (x.negShift) ((k : ℝ≥0) • (L2F.ofLatEl T).negShift)) := by
    rw [← negAddRevEq_2, L2F.eqNeSimpEq]
  have hv2Core : radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift ^ 2 =
      radius x.negShift ^ 2 + (k : ℝ) ^ 2 * radius (L2F.ofLatEl T).negShift ^ 2 + 2 *
              ((k : ℝ) * cPair (L2F.ofLatEl T).negShift x.negShift) := by
    rw [hV, powEqMat, val3, matE2, matE x.negShift, NNReal.coe_natCast, mul_pow]
  have hcs : cPair (L2F.ofLatEl T).negShift x.negShift ≤ radius x.negShift * radius (L2F.ofLatEl T).negShift :=
    (le_abs_self _).trans ((matLeMul _ _).trans_eq (mul_comm _ _))
  set a := radius x.negShift
  set v := radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift
  set e := radius (L2F.ofLatEl T).negShift
  set s := cPair (L2F.ofLatEl T).negShift x.negShift
  have a0 : 0 ≤ a := valNN _
  have v0 : 0 ≤ v := valNN _
  have e0 : 0 ≤ e := valNN _
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := powBoundAux_301 a0 v0 e0 e1 mvPA hδ hv2Core (by rw [mul_comm]; exact hcs)
  have hMulLeMulOfNonnegLeftEq_17 := mul_le_mul_of_nonneg_left key hJA
  have hRangeNotMem := mul_le_mul_of_nonneg_left hLogEqHdist v0
  have hLamEq_2 : A.logAux_2 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVleCore : -A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X + v * (J * (a + δ)) := by linarith
  have argumentAux_22 : (k : ℝ) * A.poly2 q p T ≤
      A.logAux_2 q p x - A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) + C * R * Real.log (2 * R) := by
        linarith
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits RMA
/-- 逐点验证A.toGsGeo.actFil恒等式。 -/
private theorem cardPosEq_2 {A : SmMask} (g : APF.Ultralimits.sgEquiv) (T : A.M.Sub Unit) :
    A.toGsGeo.actFil g (L2F.ofLatEl T) = L2F.ofLatEl (A.cardPos2 g T) := by
  refine L2F.ext (funext fun a => ?_)
  rw [A.toGsGeo.stepEqAct]
  simp only [L2F.stepEqBot2]
  split_ifs <;> simp [SmMask.cardPos2]
/-- 改写后证明A.toGsGeo.actFil恒等式。 -/
private theorem natAbsEq {A : SmMask} (g : APF.Ultralimits.sgEquiv) (y : A.M.F) :
    A.toGsGeo.actFil g y.negShift = (A.toGsGeo.actFil g y).negShift := by
  show A.toGsGeo.actFil g (y.shift (-y.mom1)) =
    (A.toGsGeo.actFil g y).shift (-(A.toGsGeo.actFil g y).mom1)
  rw [A.toGsGeo.natAbs3, A.toGsGeo.sgMatEq]
/-- 改写后证明基数恒等式。 -/
private theorem sEq_38 {A : SmMask} (g : APF.Ultralimits.sgEquiv) (S : A.M.Sub Unit) : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := by
  simp only [SmMask.cardPos2]
  rw [← A.arActA.mul g g⁻¹ Unit S, mul_inv_cancel, A.arActA.one]
/-- 由线性关系推出该结论。 -/
theorem hxSub : DepCondHeightTransferCond_7 := by
  intro A C J c toFunFinsupp eL eg q Λ p g x x' S K domDeg hS hK hp hJA hc hx' hU hL hg
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have ext4 : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := sEq_38 g S
  have hArithActionEq_2 : A.StepGen (A.cardPos2 g⁻¹ S) := hS.arActA g⁻¹
  have univPiFinset := (domDeg.fromColsBound q p S K hS hK).2
  have hInlEq_22 := hU (S ⊔ K) (Or.inl rfl)
  have hInrEq_27 := hU (S ⊓ K) (Or.inr rfl)
  have hXEq_3 := hL K
  have hCardPosEq := hL (A.cardPos2 g⁻¹ S)
  have hEvalEqEq_3 := (domDeg.inv q g p).1 _ hArithActionEq_2
  have hEvalEqEq_2 := (domDeg.inv q g Λ).1 _ hArithActionEq_2
  rw [ext4] at hEvalEqEq_3 hEvalEqEq_2
  have hgp : (A.natNeEval2 q).intE (g • p) = 0 := by rw [(A.intE3 q g p).1]; exact hp
  have t2 := (domDeg.evalBd q (g • p) p hgp hp).1 S
  have hCLeMax := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, cPair (L2F.ofLatEl T).negShift x.negShift = cPair (L2F.ofLatEl T) x - val T * x.mom1 :=
      fun T => by
    rw [L2F.matE23 hm, L2F.matIdEq]
  have hMatrixEq_30 : cPair (L2F.ofLatEl (A.cardPos2 g⁻¹ S)).negShift x.negShift = cPair (L2F.ofLatEl S) (g • x) - val S * x.mom1 := by
    rw [← A.toGsGeo.mat34 g, natAbsEq, natAbsEq, cardPosEq_2, ext4, L2F.matE23 hm,
        L2F.matIdEq,
      A.toGsGeo.sgMatEq]
    rfl
  have existsDerivation_6 := L2F.matLeMul2 (le_sup_right : K ≤ S ⊔ K) hc
  have matrixMembership_6 := L2F.mulLeMat2 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := matLeDist (L2F.ofLatEl S) x' x
  have n2A := matLeDist (L2F.ofLatEl (S ⊓ K)) x x'
  have toNNRealSubm := matLeDist (L2F.ofLatEl S) x (g • x)
  have b1A := APF.ResGeo.ExpectConst.oneBd3 hm S
  have b2A := APF.ResGeo.ExpectConst.oneBd3 hm (S ⊓ K)
  have d1 : radius (L2F.ofLatEl S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have d2 : radius (L2F.ofLatEl (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2A
  have d3 : radius (L2F.ofLatEl S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have hmodAux : val (S ⊔ K) * x.mom1 + val (S ⊓ K) * x.mom1 = val S * x.mom1 + val K * x.mom1 := by
    rw [← add_mul, ← add_mul, RLat.val_sup_add_val_inf]
  have hrel := RLat.relEqSub2 S K
  have hB : cPair (L2F.ofLatEl (S ⊔ K)).negShift x.negShift + cPair (L2F.ofLatEl (S ⊓ K)).negShift x.negShift - cPair
      (L2F.ofLatEl K).negShift x.negShift -
      cPair (L2F.ofLatEl (A.cardPos2 g⁻¹ S)).negShift x.negShift ≤
               c * RLat.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hMatrixEq_30, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJA
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes DependsMes)
open Arithmetic.G (InrD mat2)
/-- 改写后证明LocMes。 -/
private theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
/-- 由hI推出K.realAux_2的上界。 -/
private theorem filterBound_6 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.realAux_2 ≤ z α) (l : σ × K.C) : K.realAux_2 ≤ K.filterAux_4 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ cardAux_18 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)
/-- 逐点验证该结论。 -/
theorem varArithDep_6 : DepCondHeightTransferCond_2 := by
  intro liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal A n ι _ _ K dep τ hstdCore hshapeCore
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureEq, derivationDetLaw, -⟩ := Arithmetic.E.arithElimInr
  have bGt := liouvilleAux K dep τ hstdCore.num hshapeCore
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := boxMeasureEq (∅ : Finset MAI) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl))
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := boxMeasureEq I₁ (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inr))
  have hDepEq_8 := derivationDetLaw hDepInl (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl)) 0 0 hHdisjDep (fun _ _ => 0)
    (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1
    (leOfEq hIndepEqMono) (fun _ => le_rfl) (by simp [APF.ResGeo.eventProb])
  set Z : toLexA K dep × K.C → sm16 := Sum.elim hDepInl hHdisjDep ∘ Equiv.sumProdDistrib _ _ _ with hZImpl
  have elimAux_171 : LocMes Z (K.filterAux_4 (logLeRk2 K dep)) 0 := by
    have := unfoldMeasure _ _ _ hDepEq_8 (Equiv.sumProdDistrib (DepMatrixCarrier K dep) (mat2 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hZImpl]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hElimEq_7 : LocMes (Z ∘ Prod.map Sum.inl id) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl)) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hElimEq_9 : LocMes (Z ∘ Prod.map (algMap K dep τ) id) (K.filterAux_4 (logLeRk2 K dep ∘ algMap K dep τ)) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨Prod.map (algMap K dep τ) id, bGt.injectiveAux_2.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := liouvilleAux_45 K hstdCore (Z ∘ Prod.map Sum.inl id) (logLeRk2 K dep ∘ Sum.inl) (rangeInclusionDep K dep τ)
    hElimEq_7 (fun x => (bGt.size (.inl x)).1) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := liouvilleAux_45 K hstdCore Z (logLeRk2 K dep) (depAux_5 K dep τ) elimAux_171
    (fun x => (bGt.size x).1) bGt.card.1 bGt.sum.2.1
  have hIntEq_2 : ∀ α : mat2 dep, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) ((logLeRk2 K dep ∘ algMap K dep τ) α) := fun α => by
    rw [← bGt.kind.2 α]
    exact (bGt.size _).1
  choose Θ hΘ using fun ω => liouvilleAux_45 K hstdCore (Z ∘ Prod.map (algMap K dep τ) id) (logLeRk2 K dep ∘ algMap K dep τ)
    (polyMvP K dep τ ω) hElimEq_9 hIntEq_2 bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexA K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hDep10 : K.ssrMvP Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ (K.tiA 60) 100 1 :=
    liouvilleAux_26 K hstdCore.num Sum.inl Z _ _ _ _ _ _ elimAux_171.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (toLexA K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ bGt.card.1
  obtain ⟨U, h, hU⟩ := exMatDiagonal K hstdCore.num Z (K.filterAux_4 (logLeRk2 K dep)) (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ elimAux_171
    (filterBound_6 hstdCore.num fun x => (bGt.size x).2) hcard hDep10
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjointSpan := hdisj
    dependsOnInl := fun x c => hIndepEqMono.1 (x, c)
    dependsOnInr := fun x c => ratFunc_85.1 (x, c)
    hElimGt := elimAux_171
    depFilter := hElimEq_9
    inlDep := hy₀
    depAux_9 := hDep10
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depAux_16 := fun ω => liouvilleAux_26 K hstdCore.num (algMap K dep τ) Z _ _ _ _ _ _ elimAux_171.1 bGt.injectiveAux_2
      bGt.kind.2 (bGt.hDepEq ω).1 (bGt.hDepEq ω).2 (hΘ ω).2.1
    exMatDiagonal := hU }⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M27666 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq_4 {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由多项式不等式推出radius的上界。 -/
private theorem addBound_382 {A : SmMask} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    radius ((APF.RMA.box (y) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift ≤ radius y.negShift + k := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ : radius (L2F.ofLatEl T) ≤ 1 := by
    have h₂ := (L2F.leTopNonnegLe T).trans_eq hm
    rw [← L2F.pow5] at h₂
    nlinarith [valNN (L2F.ofLatEl T)]
  have h₃ := (L2F.rBd2 hm (L2F.ofLatEl T)).trans h₁
  rw [← negAddRevEq_4, L2F.eqNeSimpEq]
  have h₄ : radius ((APF.RMA.box (y.negShift) ((k : ℝ≥0) • (L2F.ofLatEl T).negShift))) ≤
      radius y.negShift + radius ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) := by
    simpa [RMA.radius] using RMA.distBd y.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) 0 0
  rw [val3, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith
/-- 由线性关系推出幂的上界。 -/
private theorem lamLeMul {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (k casesZero ny : ℝ)
    (hk₁ : K.tiA 4 ≤ k) (hk₂ : k ≤ 2 * K.tiA 4) (hnx : casesZero ≤ K.Q * K.lam) (hny : ny ≤ casesZero + k) :
    K.tiA 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.tiA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) + K.tiA 40 +
      2 * K.tiA 9 * K.lam + k ^ 2 / 2 + K.tiA 10 * (2 * casesZero + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.tiA 3 := by
  have hlam := hK.lamStrictBd
  have hk0Aux : 0 ≤ k := (hK.valPos4 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.tiA 60 = K.tiA 49 := hK.powEq_4 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.tiA 19 = K.tiA 8 := hK.powEq_4 rfl
  have e3A : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.tiA 19 := by
    rw [div_le_iff₀ (hK.powBd2 15)]
    have : (K.Q : ℝ) ^ 15 * K.tiA 19 = K.tiA 4 := hK.powEq_4 rfl
    linarith
  have e4 : K.lam * K.S.algIndepEqZero ≤ K.tiA 60 :=
    calc K.lam * K.S.algIndepEqZero ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hlam.le
      _ = K.tiA 60 := by rw [RealDep.LamLowDepData.lamEq_4]; ring
  have f1 := mul_le_mul_of_nonneg_left e3A (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left e4 (hK.powBd2 11).le
  have f3A : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.tiA 19) = 2 * K.lam * K.tiA 8 := by rw [← e2]; ring
  have f4 : (K.Q : ℝ) ^ 11 * K.lam * (K.tiA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.tiA 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.algIndepEqZero) := by ring
  have subNeZero := (hK.valPos4 10).le
  have a1 := mul_le_mul_of_nonneg_left hny subNeZero
  have a2 := mul_le_mul_of_nonneg_left hnx subNeZero
  have hMulEqZeroEq : (K.Q : ℝ) * K.tiA 10 = K.tiA 9 := hK.addEq_58 9
  have a3 : K.tiA 10 * (K.Q * K.lam) = K.tiA 9 * K.lam := by rw [← hMulEqZeroEq]; ring
  have a4A := mul_le_mul_of_nonneg_left hk₂ hk0Aux
  have b1A : 1 / (K.Q : ℝ) ^ 60 ≤ K.tiA 60 := by
    rw [RealDep.LamLowDepData.lamEq_4]; gcongr; exact hK.lamBound_3
  have c1 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 4 by norm_num)) hk0Aux
  have c2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 10 by norm_num)) hk0Aux
  have c3A := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 8 < 9 by norm_num)) hlam.le
  have ofNatH := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 8 by norm_num)) hlam.le
  have ofNat2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 49 by norm_num)) hlam.le
  have dvdRflAlg := hK.mulBoundAux_6 (show 7 < 40 by norm_num)
  have dvdRflMk := hK.mulBoundAux_6 (show 7 < 49 by norm_num)
  have htRkBd := hK.mulBoundAux_6 (show 7 < 60 by norm_num)
  have mkHu : K.tiA 7 ≤ K.lam * K.tiA 7 := le_mul_of_one_le_left (hK.valPos4 7).le hK.lamBound_3
  have p1 : K.tiA 4 * K.tiA 3 = K.tiA 7 * K.lam := RealDep.LamLowDepData.mulEqLam 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.valPos4 3).le
  have valuePosOneNeZero : 0 ≤ K.lam * K.tiA 7 := mul_nonneg hlam.le (hK.valPos4 7).le
  rw [f4, e1]
  linarith
set_option maxRecDepth 4096 in
/-- 由线性关系推出DepCondCond_23。 -/
theorem depMatrix_3 : DepCondCond_23 := by
  intro hCardEqCardLeUniv hMk aevalCoeff_5 hBallMembership_2 hPolyEq_2 A n ι _ _ K dep τ a hK hS V ω p x hω hp rulesAux_11 hx htLeRk
  have hM := hMk K hK
  have hR := aevalCoeff_5 K hK a.F (K.mvPIffEval (mat2 dep))
  have hSLCore := hCardEqCardLeUniv K.S a.F
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep 0 (fun β => ω (G.InrD.submatId β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.InrD.submatId β))
  generalize V.x 0 (fun β => ω (G.InrD.submatId β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPtSmBd, hNatDegreeEq_2, hLam_21⟩ := hBallMembership_2 a hK hS V x hx htLeRk
  generalize x.eval V.val = T at hPtSmBd hNatDegreeEq_2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrtAux_22⟩ := hK.mulBoundAux_13
  generalize ⌈K.tiA 4⌉₊ = k at hk₁ hk₂ hk₀ sqrtAux_22
  have hAevalNeZero_4 : 1 ≤ K.Q ^ 10 := hK.oneLePow 10
  have hSubmCondEq : K.SubmCond_8 1 y := hrp.1
  have hlowAux : K.S.SmH y := hM.submCond_6 _ (hM.mid 1 y hSubmCondEq hAevalNeZero_4)
  have hind := hM.ind k T y hPtSmBd hNatDegreeEq_2 sqrtAux_22 hSubmCondEq
  have hLevelEqLow : K.S.SmH ((k : ℝ≥0) • L2F.ofLatEl T) := hM.submCond_6 _ hind.1
  have hrpCore : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) y (K.tiA 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.powLeLeOneInvPosLe (by norm_num : 50 ≤ 60)) (by norm_num) hAevalNeZero_4
  obtain ⟨hdist, hb⟩ := rulesAux_11 y hrpCore
  have hπ : 0 ≤ K.π := hK.arithmeticOrder.1.le
  have hμ := hK.valueNonneg_10
  have hLevelEq_2 := hSLCore.mono y _ _ _ (K.tiA 60) (10 * K.π) K.μ (hR.levelAux _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevelEq_3 := hSLCore.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.powLeF (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.oneLeLam 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.oneLeLam 20) hK.lamBinEntropy_2.1
    linarith [hK.lamBinEntropy_2.2.1]
  have hsh := hSLCore.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hSLCore.box y _ _ _ _ _ _ hLevelEq_2 hLevelEq_3 hlowAux hLevelEqLow) le_rfl le_rfl hm
  have he0 : 0 ≤ K.tiA 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero :=
    (add_nonneg) (add_nonneg (hK.valPos4 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hsh
  have hValueEqZero_15 : k ≤ K.S.ratFuncSubmodule :=
    sqrtAux_22.trans ((Nat.le_mul_of_pos_left _ (hK.oneLePow 200)).trans hK.low.1)
  have hubAux := hPolyEq_2 K.S.c₀ K.J (K.tiA 10) _ _ a.q a.Λ p y T K.S.ratFuncSubmodule k K.S.bGt.twist K.S.one_le hValueEqZero_15 hfin
    hlowAux.2.1 hPtSmBd a.intE hp hK.valuePos_3.le (hK.valPos4 10).le hdist (hb y) htop hDx
  have hC : K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
    have diffExp : Real.log (2 * K.S.ratFuncSubmodule) ≤ 2 * K.S.ratFuncSubmodule :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
          mul_le_mul_of_nonneg_left diffExp (mul_nonneg K.S.bGt.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.lamBinEnt
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul hK k _ _ hk₁ hk₂ hnx
    (addBound_382 y T k)) hK.valuePos_3.le
  have hkAux : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hkAux
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M58610 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits
open Arithmetic.G (InrD mat2)
section EqSelfIffTrueSqrtEqZero
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 由整数约束推出cardEqT的上界。 -/
theorem minIsLt {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |cardEqT σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold cardEqT
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp
/-- 改写后证明和式恒等式。 -/
theorem sumEq_152 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp
/-- 整理多项式得sections的上界。 -/
theorem sumBound_26 (S : SubRead A n) (v : σ × Fin n → ℝ) :
    sections S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  calc sections S v v = ∑ x, ∑ y, v x * cardEqT σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * cardEqT σ n S.κ x y * v y ≤ |v x * cardEqT σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |cardEqT σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| :=
              mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (minIsLt hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := sumEq_152 _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
/-- 逐步推得valLtOne的上界。 -/
theorem cBound_8 (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : valLtOne S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.hValueNonneg_3
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold valLtOne
  calc √(sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((sumBound_26 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc
end EqSelfIffTrueSqrtEqZero
section Weights
variable {n : ℕ}
/-- 用外延性验证和式的上界。 -/
theorem sumLeC {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c
/-- 借助单调性证明和式的上界。 -/
theorem sumLeAdd_2 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) :=
        Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sumLeC hc o
/-- 化简后证明dep3的上界。 -/
theorem depLeAdd_3 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp
/-- 由sumLeAdd_2推出和式的上界。 -/
theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n :=
  sumLeAdd_2 (Nat.cast_nonneg i) o _ (depLeAdd_3 o i)
end Weights
section Laws
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 化简后证明和式恒等式。 -/
theorem matrixEqCard_5 (M : ℝ) :
    ∑ x : mat2 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (InrD dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]
/-- 由多项式不等式推出valLtOne的上界。 -/
theorem depLeLam_3 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (Sum.elim (fun _ => 0) fun x : mat2 dep =>
      if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [aevalEqCoeff, depAux_5]
    · calc ∑ j, |(aevalEqCoeff K dep τ (.inr (β, false), j) : ℝ) - depAux_5 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by simpa [aevalEqCoeff, depAux_5] using depLeAdd_3 (n := n) (G.InrD.matDep β) 0 j
        _ = _ := by simp
    · simp [aevalEqCoeff, depAux_5]
  · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (0 : ℝ))
        (fun x : mat2 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (InrD dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) :=
          mul_le_mul hN.mulLeLam
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.addBoundPowPosLe 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_272 (hN : K.LamLowDepData) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.powLeF (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.leTransOnePosLe_2]
/-- 由多项式不等式推出乘积的上界。 -/
theorem depLeLam_2 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  have hq1Aux : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.oneLeLam 13]
  have hgd : valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine cBound_8 K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
          (by have := hN.lamStrictBd; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
          have := Nat.lt_succ_iff.mp i.isLt
          exact_mod_cast this
        calc ∑ j, |(aevalEqCoeff K dep τ (.inl (β, i), j) : ℝ) - (0 : toLexA K dep × Fin n → ℝ≥0)
              (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) ((i : ℕ) + 1) j : ℝ) :=
                  Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [aevalEqCoeff, rangeInclusionDep]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := depLeAdd _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [hN.addBoundPowPosLe]
      · simp [aevalEqCoeff]
    · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (K.Q : ℝ) ^ 13 + K.Q + 1)
          (fun _ : mat2 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have idealAux_67 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) *
              ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.mulLeLam
                (mul_le_mul (mul_le_mul hc hq1Aux (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                  pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.leTransOnePosLe) idealAux_67]
  calc K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.valuePos_8.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.powEq_14]; ring
/-- 由多项式不等式推出valLtOne的上界。 -/
theorem depLeLam_4 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) :
    valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP]
    · have hr : ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      calc ∑ j, |(polyMvP K dep τ ω ((β, true), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j : ℝ) :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [polyMvP]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) + n := depLeAdd _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.addBoundPowPosLe]
  · rw [matrixEqCard_5]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have pointsAux_14 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [pointsAux_14]
/-- 分情形证明幂的上界。 -/
theorem depLeLam_5 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP, G.wt]
    · refine sumLeAdd_2 (by norm_num) (G.InrD.matDep β) _ fun j => ?_
      simp only [polyMvP, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
      · obtain ⟨-, -, h1, h2⟩ := pderivGt.ringHomMembership_2 (G.InrD.submatId β)
        by_cases hj : (j : ℕ) = G.InrD.matDep β
        · simp only [hτ, hj, dep3, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, dep3, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.InrD.submatId β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [matrixEqCard_5]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.addBoundPowPosLe, hN.leTransOnePosLe]
    calc n * K.S.κ * (Fintype.card (InrD dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
/-- 化简后证明G.wt的上界。 -/
theorem depEqMatrixDep {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : InrD dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.InrD.matDep β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]
/-- 由多项式不等式推出valLtOne的上界。 -/
theorem depLeLam (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (N : ℕ) (s t : InrD dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : mat2 dep, (1 : ℝ) = 2 * Fintype.card (InrD dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine cBound_8 K.S _ _ (fun _ : mat2 dep => (N : ℝ)) ?_
        (by have := hN.lamStrictBd; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0)
            ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.InrD.matDep β then (N : ℝ) else 0 :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply,
                  smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤
                    N * (if (j : ℕ) = G.InrD.matDep β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (depEqMatrixDep dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := sumLeC (Nat.cast_nonneg N) _
    · have hs : ∑ _x : mat2 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) :=
            mul_le_mul hN.mulLeLam (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : mat2 dep, ∑ j : Fin n,
          (G.wt dep s t (α, j) : ℝ) :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _α : mat2 dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => depEqMatrixDep dep hst α.1 α.2 j).trans
              (sumLeC zero_le_one _)
      _ = 2 * Fintype.card (InrD dep) := hcard
      _ ≤ 2 * K.Q := by linarith
end Laws
/-- 由hLtAux_13推出该结论。 -/
theorem depPderivGt : DepCondHeightTransferCond_5 := by
  intro _ hLtAux_13 A n ι _ _ K dep τ hN hS
  have pderivGt := hLtAux_13 K dep τ hN hS
  exact ⟨depLeLam_3 K dep τ hN hS, depLeLam_2 K dep τ hN hS, depLeLam_4 K dep τ hN hS pderivGt,
    depLeLam_5 K dep τ hN hS pderivGt, fun N s t hst => depLeLam K dep τ hN hS N s t hst⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M68958 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)
/-- 逐步推得univFilter_9的上界。 -/
private theorem topLeSum_3 {σ B : Type} [Fintype σ] [Fintype B]
    {top : B → σ} (htop : Function.Injective top) (o : σ → ℕ) :
    univFilter_9 top o ≤ ∑ α, o α := by
  classical
  unfold univFilter_9
  calc (Finset.univ.filter fun β => o (top β) ≠ 0).card
      ≤ ∑ β ∈ Finset.univ.filter (fun β => o (top β) ≠ 0), o (top β) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun β hβ =>
          Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hβ).2
    _ ≤ ∑ β, o (top β) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ α ∈ Finset.univ.image top, o α :=
        (Finset.sum_image fun _ _ _ _ h => htop h).symm
    _ ≤ ∑ α, o α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
section Units
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由1推出L.U的上界。 -/
private theorem arithAllDegreesFormLe (hN : L.FieldEqSubmatrixCond) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
/-- 由线性关系推出L.S.lam的上界。 -/
private theorem lamBound_3 (hN : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [arithAllDegreesFormLe hN])).trans hN.lam.1
/-- 由线性关系推出L.ρ的上界。 -/
private theorem valuationLeOne_9 (hN : L.FieldEqSubmatrixCond) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := arithAllDegreesFormLe hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (lamBound_3 hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith
/-- 由hN.low.1推出幂的上界。 -/
private theorem powBoundAux_1593 (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule := by
  exact_mod_cast hN.low.1
/-- 由多项式不等式推出乘积至多为一。 -/
private theorem mulLeOne_17 (hN : L.FieldEqSubmatrixCond) : 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.hValuePos_2
  have h₀ : 0 ≤ 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold SubRead.algIndepEqZero at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η)]
/-- 由线性关系推出幂的上界。 -/
private theorem powBd9 (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [arithAllDegreesFormLe hN]) 36)) hN.size.1
/-- 由多项式不等式推出L.J至少为一。 -/
private theorem oneBound_6 (hN : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have hu := arithAllDegreesFormLe hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [powBd9 hN]
/-- 由oneBound_6推出L.top非负。 -/
private theorem topNonneg_2 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.top := by
  have := oneBound_6 hN
  unfold LiftData.top
  positivity
end Units
section Bounds
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_1370 (hN : L.FieldEqSubmatrixCond) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) :
    √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤
      (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hη := L.S.hValuePos_2
  have hrm := mulLeOne_17 hN
  have hρ := powBoundAux_1593 hN
  have e₁ : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) ≤ 1 := by
    have h₁ : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num : 13 ≤ 15)) (Nat.cast_nonneg _)) hρ
    have h₂ : 4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hη.le]
    exact (Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one
  have e₂ : √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have h₂ : 2 * (L.U : ℝ) ^ 13 * μ ≤ ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by
      calc 2 * (L.U : ℝ) ^ 13 * μ ≤ 2 * (L.U : ℝ) ^ 13 * (L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) := by
            gcongr
        _ = 4 / 5 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by ring
        _ ≤ (L.U : ℝ) ^ 2 / 16 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by
          have h : (4 / 5 : ℝ) ≤ (L.U : ℝ) ^ 2 / 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
            (by positivity)
        _ = ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  have e₃ : 1 ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have : (100 : ℝ) ≤ (L.U : ℝ) ^ 8 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have e₄ : (L.U : ℝ) ^ 13 * (L.ε / 2) = (L.U : ℝ) ^ 8 * L.S.lam / 2 := by
    have : (L.U : ℝ) ≠ 0 := by positivity
    unfold LiftData.ε
    field_simp
  rw [e₄]
  linarith
/-- 清分母后证明幂的上界。 -/
private theorem logBd9 (hN : L.FieldEqSubmatrixCond) :
    logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hρ := powBoundAux_1593 hN
  have hc := L.S.bGt.nonneg
  have hmgCore := hN.powLeAdd
  unfold logAux_6 LiftData.h
  push_cast
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  set R : ℝ := (L.S.ratFuncSubmodule : ℝ) with maxAux_118
  have minimalPeriodA : 0 < u := by linarith
  have diffExp : Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * u ^ 13 * (u ^ 13 * ρ) :=
    Real.log_le_self (by positivity)
  have h₁ : L.S.c₀ * (u ^ 13 * ρ) ^ 2 * Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤
      2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by
    calc _ ≤ L.S.c₀ * (u ^ 13 * ρ) ^ 2 * (2 * u ^ 13 * (u ^ 13 * ρ)) := by gcongr
      _ = _ := by ring
  have h₂ : u ^ 45 * ρ ^ 3 ≤ R ^ 3 := by
    calc u ^ 45 * ρ ^ 3 = (u ^ 15 * ρ) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hρ 3
  have h₃ : L.S.c₀ * u ^ 105 * ρ ^ 3 ≤ L.J := by
    calc L.S.c₀ * u ^ 105 * ρ ^ 3 = u ^ 60 * (L.S.c₀ * (u ^ 45 * ρ ^ 3)) := by ring
      _ ≤ u ^ 60 * (L.S.c₀ * R ^ 3) := by gcongr
      _ ≤ L.J := hmgCore
  have h₄ : 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ L.S.c₀ * u ^ 105 * ρ ^ 3 := by
    have : (2 : ℝ) ≤ u ^ 53 :=
      le_trans (by norm_num) (hu.trans (le_self_pow₀ (by linarith) (by norm_num)))
    calc 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ u ^ 53 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by gcongr
      _ = _ := by ring
  have hJ₁ := oneBound_6 hN
  have h₅ : L.J ≤ u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 := by
    have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * lam ^ 2 / 3 * L.J := by
      field_simp
    have : 1 ≤ u ^ 10 * lam ^ 2 / 3 := by
      have h₆ : (100 : ℝ) ≤ u ^ 10 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₇ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
      nlinarith
    rw [e]
    nlinarith
  linarith
/-- 清分母后证明幂的上界。 -/
private theorem topBound_6 (hN : L.FieldEqSubmatrixCond) :
    (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hJA := oneBound_6 hN
  have hm := logBd9 hN
  unfold LiftData.h at hm
  unfold LiftData.top
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  have minimalPeriodA : 0 < u := by linarith
  have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * (lam ^ 2 * L.J) / 3 := by
    field_simp
  rw [e] at hm
  have hp : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : u ^ 10 * (lam ^ 2 * L.J) / 3 ≤ u ^ 14 * (lam ^ 2 * L.J) := by
    have h₃ : u ^ 10 ≤ u ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hp
    have h₅ : 0 ≤ u ^ 10 * (lam ^ 2 * L.J) := by positivity
    linarith
  have h₂ : u ^ 13 * (u * lam ^ 2 * L.J) + u ^ 14 * (lam ^ 2 * L.J) ≤
      u ^ 14 * (u * lam ^ 2 * L.J) := by
    have e₁ : u ^ 13 * (u * lam ^ 2 * L.J) = u ^ 14 * (lam ^ 2 * L.J) := by ring
    have e₂ : u ^ 14 * (u * lam ^ 2 * L.J) = u * (u ^ 14 * (lam ^ 2 * L.J)) := by ring
    rw [e₁, e₂]
    nlinarith [mul_nonneg (pow_nonneg minimalPeriodA.le 14) hp]
  linarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem topBd4 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : localHeight s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * localHeight s +
        2 * ((L.U : ℝ) ^ 13 * L.ρ) * logFinrank_2 A.F +
        logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := arithAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hJA := oneBound_6 hN
  have hρ := valuationLeOne_9 hN
  have hfl := hN.size.2.1
  have hm := topBound_6 hN
  unfold LiftData.top at hm ⊢
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  have minimalPeriodA : 0 < u := by linarith
  have hOneBound_25 : 0 ≤ ρ := Nat.cast_nonneg _
  have hq : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : (u ^ 13 * ρ) ^ 2 ≤ 4 * u ^ 44 * lam ^ 2 := by
    calc (u ^ 13 * ρ) ^ 2 ≤ (u ^ 13 * (2 * u ^ 9 * lam)) ^ 2 := by gcongr
      _ = 4 * u ^ 44 * lam ^ 2 := by ring
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * localHeight s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * localHeight s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
      _ ≤ 4 * (4 * u ^ 44 * lam ^ 2) * (2 * L.J) := by gcongr
      _ = 32 * u ^ 44 * (lam ^ 2 * L.J) := by ring
  have h₃ : 2 * (u ^ 13 * ρ) * logFinrank_2 A.F ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by
    have h₄ : u ^ 22 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₅ : lam ≤ lam ^ 2 := by nlinarith
    calc 2 * (u ^ 13 * ρ) * logFinrank_2 A.F ≤ 2 * (u ^ 13 * ρ) * L.J := by gcongr
      _ ≤ 2 * (u ^ 13 * (2 * u ^ 9 * lam)) * L.J := by gcongr
      _ = 4 * u ^ 22 * (lam * L.J) := by ring
      _ ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₆ : u ^ 14 * (u * lam ^ 2 * L.J) ≤ u ^ 44 * (lam ^ 2 * L.J) := by
    have : u ^ 15 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u ^ 14 * (u * lam ^ 2 * L.J) = u ^ 15 * (lam ^ 2 * L.J) := by ring
      _ ≤ u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₇ : 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 45 * (u * lam ^ 2 * L.J) := by
    have : (37 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 2 * (u ^ 44 * (lam ^ 2 * L.J)) := by gcongr
      _ = u ^ 45 * (u * lam ^ 2 * L.J) := by ring
  have h₈ : 0 ≤ u ^ 13 * (u * lam ^ 2 * L.J) := by positivity
  linarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem zModBd2 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : localHeight s ≤ 2 * L.J) :
    localHeight s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := arithAllDegreesFormLe hN
  have hJA := powBd9 hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem topBound_17 (hN : L.FieldEqSubmatrixCond) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
      2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := arithAllDegreesFormLe hN
  have hρ := powBoundAux_1593 hN
  have hJA := oneBound_6 hN
  have hη := L.S.hValuePos_2
  have htop := topNonneg_2 hN
  obtain ⟨-, hμ, hμ', -⟩ := hN.lamBinEntropy_2
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  have minimalPeriodA : 0 < u := by linarith
  have h₁ : 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η ≤ L.μ₁ / 4 := by
    have h₂ : 4 * (u ^ 27 * ρ) ≤ 10 * (u ^ 14 * L.S.ratFuncSubmodule) := by
      have h₃ : u ^ 27 * ρ ≤ u ^ 12 * L.S.ratFuncSubmodule := by
        calc u ^ 27 * ρ = u ^ 12 * (u ^ 15 * ρ) := by ring
          _ ≤ u ^ 12 * L.S.ratFuncSubmodule := by gcongr
      have h₄ : u ^ 12 * (L.S.ratFuncSubmodule : ℝ) ≤ u ^ 14 * L.S.ratFuncSubmodule := by
        gcongr
        · linarith
        · norm_num
      have h₅ : 0 ≤ u ^ 14 * (L.S.ratFuncSubmodule : ℝ) := by positivity
      linarith
    calc 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η = 4 * (u ^ 27 * ρ) * (L.top / L.S.η) := by
          ring
      _ ≤ 10 * (u ^ 14 * L.S.ratFuncSubmodule) * (L.top / L.S.η) := by gcongr
      _ = 40 * L.S.ratFuncSubmodule * (u ^ 14 * L.top) / L.S.η / 4 := by ring
      _ ≤ L.μ₁ / 4 := by gcongr
  have h₅ : 2 * u ^ 13 * (3 * L.J) ≤ L.μ₁ / 4 := by
    have h₆ : (24 : ℝ) ≤ u ^ 2 := by nlinarith
    have h₇ : 0 ≤ u ^ 13 * L.J := by positivity
    calc 2 * u ^ 13 * (3 * L.J) = 6 * (u ^ 13 * L.J) := by ring
      _ ≤ u ^ 2 / 4 * (u ^ 13 * L.J) := by gcongr; linarith
      _ = u ^ 15 * L.J / 4 := by ring
      _ ≤ u ^ 15 * L.J ^ 2 / 4 := by gcongr; nlinarith
      _ ≤ L.μ₁ / 4 := by gcongr
  linarith
end Bounds
/-- 用外延性验证TypCondCond_10。 -/
theorem topBot_11 : TypCondCond_10 := by
  intro finishAux finishAux_11 codeEquivFin A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum hplAux hy
    parAux_21
  have hM := finishAux L.S
  have hU₀ : 0 < L.U := by have := hN.arithAllDegreesFormLe.1; omega
  obtain ⟨-, -, -, -, hLogEqPosLogEqZeroIff⟩ := codeEquivFin L.S o hle
  obtain ⟨hint, hENNRealGt⟩ := hLogEqPosLogEqZeroIff top bot hplAux
  have elimNode : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) :=
    fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.SaturatedFil (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
      fun v => g v • y) :=
    L.S.bGt.evalEqMap.cardAux_4 (L.U ^ 13) L.ρ (L.U ^ 13) _ _ (fun v v' h => Fin.ext (by simpa using h))
      elimNode (Nat.one_le_pow _ _ hU₀) fun v => ⟨hy.1.valStrictBd (g v), TransIsLtOne.mapTopBot hy.2.1 (g v)⟩
  obtain ⟨C⟩ := hex
  refine ⟨C, fun s hs hsN => ?_⟩
  have hSNeAdd : ∀ v : Fin (L.U ^ 13), s ≠ ((-(((v : ℕ) : ℤ) + 1) : ℤ) : A.psIdl) := fun v => hsN v v.2
  have hSLeMul_2 : ∑ v : Fin (L.U ^ 13), A.D (g v • y) ≤ (L.U : ℝ) ^ 13 * L.top := by
    have hDv : ∀ v, A.D (g v • y) = A.D y := fun v => A.actAbsEq (g v) hy.1
    rw [Finset.sum_congr rfl fun v _ => hDv v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hy.2.2 (by positivity)
  have hX : ∑ v : Fin (L.U ^ 13), A.D (g v • y) + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
    have := topBound_6 hN
    linarith
  have hT : localHeight s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact zModBd2 hN hs
  have hμ : (univFilter_9 top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (univFilter_9 top o : ℝ) ≤ L.U := by
      exact_mod_cast (topLeSum_3 (hplAux.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.hValueNonneg_3 (Nat.cast_nonneg _)
  have hSLeUniv := finishAux_11 L.S Z w (cardIffValuationEq o) top bot C s (c * L.ε) (95 * L.π) m
    ((L.U : ℝ) ^ 14 * L.top) (3 * L.J) (univFilter_9 top o * L.S.κ) hplAux.1 hint hENNRealGt.le hSNeAdd
    hN.low.2.2.2 hX hT parAux_21
  have hH := L.S.bGt.evalEqMap.height C s hSNeAdd
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.trans ?_⟩, ?_⟩
  · have := topBd4 hN hs
    push_cast at this ⊢
    linarith
  · have hErrBd : ((L.U ^ 13 : ℕ) : ℝ) * (c * L.ε) + √(4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * L.S.η) +
        √(2 * ((L.U ^ 13 : ℕ) : ℝ) * (univFilter_9 top o * L.S.κ)) ≤
        (L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2) := by
      have := powBoundAux_1370 hN hμ
      push_cast
      linarith
    have hwt : m + (4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
        2 * ((L.U ^ 13 : ℕ) : ℝ) * (3 * L.J)) ≤ m + L.μ₁ / 2 := by
      have := topBound_17 hN
      push_cast
      linarith
    exact hM.mono hSLeUniv hwt fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hErrBd⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M18086 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 由hm推出RLat.rel非负。 -/
private theorem relNonneg_3 (A : SmMask) (S T : A.M.Sub Unit) :
    0 ≤ RLat.rel S T ∧ RLat.rel S T ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  refine ⟨sub_nonneg.2 (RLat.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq hm)
/-- 由hm推出radius至多为一。 -/
private theorem oneBound_65 (A : SmMask) (T : A.M.Sub Unit) : radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 :=
    (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeMul_13 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) :
    4 + 2 * (K.tiA 3 * K.J) + 2 * (K.tiA 10 * K.J) + K.tiA 10 * K.J +
      K.J * (2 * K.tiA 60 + 1 + 2 * K.tiA 10) + 2 * K.tiA 4 * K.J ≤ K.tiA 2 * K.J := by
  have hJA := hK.oneBound_6
  have relIndexAux_2 := hK.oneBound_7 (i := 60) (by norm_num)
  have a₁ := hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.mulBoundAux_6 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.mulBoundAux_6 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.mulBoundAux_6 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.tiA 3 + 2 * K.tiA 4 + 5 * K.tiA 10 + 7 * K.tiA 60 ≤ K.tiA 2 := by
    linarith [hK.valPos4 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJA)
  have hprodA := mul_nonneg (sub_nonneg.2 relIndexAux_2) (zero_le_one.trans hJA)
  nlinarith
/-- 由hz推出ExpLogCond。 -/
private theorem mulLeMulOfNonnegRight_3 {A : SmMask} {n : ℕ} {ι : Type} {K : RealDep A n} {q : Nat.Primes} {PrimrecConstCond : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : ExpLogCond K q PrimrecConstCond 1 z) : ExpLogCond K q PrimrecConstCond 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出该结论。 -/
theorem cornerDep : DepCondLiouvilleCond_4 := by
  intro liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3 linearIndependentFintypeCardLe liouvilleAux_10 liouvilleAux_21 corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz rulesAux_11 hω hValueEqZero_44 hx hx' htLeRk hEvalLeSingle hCutEqMin
  obtain ⟨p, hTwist, hTwist_2, hTwist_3⟩ := rulesAux_11
  have hJ0Aux : 0 ≤ K.J := hK.valuePos_3.le
  set ω' : InrD dep → ℝ≥0 := fun β => ω (G.InrD.submatId β)
  obtain ⟨y', hLogEqHdist, hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have hLeTransEq_102 : saMvP2 x ≤ K.Q := le_trans (Nat.le_add_right _ _) htLeRk
  have hLeTransEq_112 : saMvP2 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) htLeRk
  have hBallMembership_2 := (liouvilleAux_10 a hK hS V x hx hLeTransEq_102).1
  have hAlgebraMapNeNeEq := (liouvilleAux_10 a hK hS V x' hx' hLeTransEq_112).1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have hMatrixEq_68 := liouvilleAux_2 K hK a.F (K.mvPIffEval (mat2 dep))
  have hMonoEq_38 := hMatrixEq_68.mono _ _ _ (K.tiA 50) _ 10 _ (K.Q ^ 10) hrep (hK.powLeLeOneInvPosLe (by norm_num))
    (by norm_num) (hK.oneLePow 10)
  have logAux_154 := hTwist_2 _ hMonoEq_38
  have hELeL : ∀ T, A.poly2 a.q a.Λ T + K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift - K.tiA 10 * K.J ≤
      A.poly2 a.q p T := by
    intro T
    have hΛ := K.S.bGt.twist.ind a.q a.Λ T 1 a.intE
    have hp := K.S.bGt.twist.ind a.q p T 1 hTwist
    simp only [SmMask.logAux_2, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := logAux_154.2 (L2F.ofLatEl T)
    have hn := mul_le_mul_of_nonneg_left (oneBound_65 A T)
      (mul_nonneg (hK.valPos4 10).le hJ0Aux)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.poly2 a.q p T ≤ K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift + K.tiA 3 * K.J := by
    rintro T (rfl | rfl)
    · exact liouvilleAux_21 a hK hS V ω p (x ⊔ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
    · exact liouvilleAux_21 a hK hS V ω p (x ⊓ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
  have equivFinAux_5 := hTwist_3 z hz hValueEqZero_44
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.tiA 60 + 1 := by
    obtain ⟨hPolyGtAlgebraMap, -, -, hpullCore, -⟩ := (liouvilleAux_6 K).2 dep z 0
    rw [zero_add, hPolyGtAlgebraMap] at hpullCore
    have hoff : saMvP (submAux_21 (a.mv z) a.F) (eNNRealId (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.submMatrixDep z (mulLeMulOfNonnegRight_3 hz)
    have h₁ := hMatrixEq_68.carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) (a.mv z) _ _ _ 99 1 1 a.hElimGt.1 hoff
      hpullCore hrep
    have h₃ : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.tiA 60) 99 1 := by
      have := liouvilleAux_9 K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, hPolyGtAlgebraMap] at this
    have hfam := ((liouvilleAux_5 K hK).2 a.F a.wittVec4 a.hElimGt
      (liouvilleAux K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hmarkedCore := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hmarkedCore
      omega
    have hd := liouvilleAux_3 K hK a.F _ _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.subA 0 ω' γ).2
  have hEval_5 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) := by
      simp only [DepPrimesMatrixDepData.DepSubMembershipFinDepData.val, a.exFilter]
      exact A.arActA.one Unit _
    rw [← e]
    exact hCutEqMin
  have hIB := linearIndependentFintypeCardLe K.S.c₀ K.J ((V.subMemL 0 ω' γ : ℤ) : ℝ) (K.tiA 3 * K.J) (K.tiA 10 * K.J)
    (K.tiA 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.bGt.twist hBallMembership_2 hAlgebraMapNeNeEq hTwist hJ0Aux hEval_5 (hsub _ hEvalLeSingle) heU hELeL equivFinAux_5
  obtain ⟨hr0, hr1⟩ := relNonneg_3 A (x.eval V.val) (x'.eval V.val)
  have hXEq_4 : a.matDep2 0 (x'.eval V.val) = A.poly2 a.q a.Λ (x'.eval V.val) := by
    simp [DepPrimesMatrixDepData.matDep2, a.exFilter]
  have hEvalEqPoly : a.matDep2 z (x.eval V.val) = A.poly2 a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.subMemL 0 ω' γ : ℤ) : ℝ) * RLat.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) + 2 * K.tiA 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0Aux) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.valPos4 4).le) hJ0Aux) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hLogEqHdist (by norm_num : (0 : ℝ) ≤ 2))) hJ0Aux
  have hE := addLeMul_13 hK
  rw [hXEq_4, hEvalEqPoly]
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M18964 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZModCond)
open Arithmetic.G (mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
namespace DepSubCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
/-- 由ops推出a.submAux_47。 -/
theorem succPowLePowRightLe (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T : A.M.Sub Unit}
    {U : matrixDep_5 K dep} {ϱ real38 : ℝ} {c c' : ℕ} (h : a.submAux_47 T U ϱ c) (hLamBd3 : ϱ ≤ real38) (hc : c ≤ c') :
    a.submAux_47 T U real38 c' :=
  (ops a hN hS T T U U ϱ real38 c c' h).1 hLamBd3 hc
/-- 用归纳法证明a.submAux_47。 -/
theorem evalGt_27 (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : sm6 α)
    (hx : x.ForAllA fun i => a.submAux_47 (f i) (U i) ϱ c) (hc : saMvP2 x * (c + 1) ≤ K.Q ^ 9) :
    a.submAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x * ϱ + ((saMvP2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact succPowLePowRightLe ops hN hS hx (by simp [saMvP2]) (by simp [saMvP2])
  | sup x y ihx ihy =>
    have hw : saMvP2 (sm6.sup x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : saMvP2 (sm6.inf x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
/-- 由线性关系推出RLat.rkDist的上界。 -/
theorem powBoundAux_857 (algMapGt : NumberFieldCond_3) (hR : DepCond_3) (box : SubmCardCond_5) (ops : DepSubCond_2)
    (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep} {ϱ real38 : ℝ}
    {c c' : ℕ} (hT : a.submAux_47 T U ϱ c) (hT' : a.submAux_47 T' U real38 c') (hcc : c + c' ≤ K.Q ^ 9) :
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ real38 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have hfam : K.S.GradedFam a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.wittVec4 a.hElimGt (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.lamBinEntropy_2.1).trans hN.lamBinEntropy_2.2.1
  have hPowEqBy_176 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h9Aux : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.hLe_4; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.hLe_4; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, hP₁, hP₂⟩ := (algMapGt K.S).cardAux_4 ((algMapGt K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right hPowEqBy_176 hμ
    push_cast at hm ⊢
    linarith [hN.logBd])
  obtain ⟨E, hE⟩ := hfam P hPW
  have hEImpl : ZModCond ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hEImpl
  have hd₂ := hP₂ E hEImpl
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := RLat.subBd (A.polyE P (T ⊔ T')) (U P E)
  have v₂ := RLat.subBd (A.polyE P (T ⊓ T')) (U P E)
  have r₁ : RLat.val (A.polyE P (T ⊔ T')) = RLat.val (T ⊔ T') := A.rank_red P _
  have r₂ : RLat.val (A.polyE P (T ⊓ T')) = RLat.val (T ⊓ T') := A.rank_red P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change RLat.val (T ⊔ T') - RLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]
end DepSubCond
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出DepCondCond_26。 -/
theorem boxOps : DepCondCond_26 := by
  intro algMapGt hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ real38 c c' hT hT' hcc =>
    DepSubCond.powBoundAux_857 algMapGt hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine DepSubCond.succPowLePowRightLe ops hN hS (DepSubCond.evalGt_27 ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ saMvP2 x := by exact_mod_cast oneBd17 x
  nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M20773 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZModCond)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 验证l.map的上界。 -/
private theorem sumBound_106 {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (sumBound_106 f h).trans (Nat.le_add_left _ _)
/-- 验证属于hS.mono。 -/
private theorem sumGt_18 {A : SmMask} {n : ℕ} {S : SubRead A n} (hS : MonoAndAllPData S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.prodMes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.EvalGtNcard (sz x * c) (r x)) →
      S.EvalGtNcard ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (sumGt_18 hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]
/-- 由线性关系推出DepLiouville。 -/
theorem varArithHouse : DepLiouville := by
  intro varArith house depCond_8 boxFrame liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V 𝒲 M epAux_3 hsum hM hLogEqBy_33
    M' hM' hLogNonneg_7
  have hL := varArith K.S
  have hμ : 0 ≤ K.μ := hK.valueNonneg_10
  have injectiveWord : ∀ x ∈ 𝒲, K.S.EvalGtNcard (saMvP2 x * (4 * K.μ)) fun P =>
      ∀ E, ZModCond ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        RLat.rkDist (A.polyE P (x.eval V.val)) (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E) ≤
          saMvP2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : saMvP2 x ≤ K.Q := (sumBound_106 saMvP2 hx).trans hsum
    have h9Aux : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.powBoundAux_13 (by norm_num)
    have htLeRk : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9Aux; omega
    have hTSubsetIcc := (liouvilleAux_8 a hK hS).1 V.val (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).2) (epAux_3 x hx)) htLeRk
    exact hL.mono hTSubsetIcc.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hallAux := sumGt_18 hL saMvP2 (4 * K.μ) _ 𝒲 injectiveWord
  have hunit := hL.unit M (K.Q * K.J) hM hLogEqBy_33
  have hPowerSeriesDistinct := hL.unit M' K.J hM' ((house M' M').2.1.trans hLogNonneg_7)
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBound_76⟩, hMemCons_2⟩, realAux_31⟩ :=
    hL.cardAux_4 (hL.and (hL.and (hL.and hallAux hunit) hPowerSeriesDistinct) (hL.ne a.q)) (hK.xLtCard (by
      have h1 : ((𝒲.map saMvP2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have hJA : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.relLe (i := 1) (j := 20) (by norm_num))
          hK.valuePos_3.le
        rw [pow_one] at this
        exact this.trans hK.powBoundAux_83
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.valuePos_3.le hK.leTransOnePosLe_2
      have h3 : 1 ≤ K.μ := hK.oneBound_22
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.leTransOnePosLe]) hμ
      linarith))
  have hcard := (depCond_8 K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((boxFrame K hK).2 a.F a.wittVec4 a.hElimGt hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P hPW
  have hEImpl : ZModCond ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, hPW, realAux_31, hPowBound_76, hMemCons_2, E, hEImpl.1, fun x hx => ?_⟩
  have hd := hMemCons x hx E hEImpl
  have hvAux : RLat.val (A.polyE P (x.eval V.val)) = RLat.val (x.eval V.val) := A.rank_red P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  rw [← hvAux]
  refine (RLat.subBd _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M82505 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
namespace DepForAllDataCond
/-- 逐点验证B.actFil恒等式。 -/
theorem arithEq_10 {F' : Type} [Field F'] (B : GsGeo F') (g : APF.Ultralimits.sgEquiv)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S := by
  refine L2F.ext (funext fun c => ?_)
  rw [GsGeo.stepEqAct, L2F.stepEqBot2]
  split_ifs
  · simp
  · exact hS
  · simp
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_764 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {α : Type} (x : sm6 α)
    (htLeRk : saMvP2 x ≤ K.Q) :
    (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (saMvP2 x : ℝ) ≤ K.Q := by exact_mod_cast htLeRk
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.powBd2 32) (hK.relLe (by norm_num))
  have e₂ : (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (saMvP2 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.powEq_15 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.powBoundAux_20 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have hPowEqOneDivPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.powBd2 31)
  rw [e₅]
  linarith
end DepForAllDataCond
open DepForAllDataCond in
/-- 由多项式不等式推出DepCondCond_22。 -/
theorem fixDep : DepCondCond_22 := by
  intro _ fix liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V x hx htLeRk
  have hat : x.ForAllA fun i => a.submAux_47 (V.val i) (V.coordPart i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).1) hx
  have hc : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.powBoundAux_13 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((saMvP2 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegAux, B, hB, hDepGtEq⟩ := (liouvilleAux_8 a hK hS).1 V.val V.coordPart _ _ x hat hc
  have hfix : SubgroupEquivLocCond (K := K) (dep := dep) fun P E => x.eval fun i => V.coordPart i P E :=
    (fix K dep).2 V.coordPart x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.valueNonneg_10) hdim), fun P hP logHt8 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.valuePos_12.le
    linarith
  have hd := hDepGtEq P hP logHt8
  refine ⟨(N : ℝ≥0) • L2F.ofLatEl (x.eval fun i => V.coordPart i P E), fun h hh => ?_, ?_⟩
  · change (A.rkBd P).actFil h _ = _
    rw [GsGeo.sgAbsEq, arithEq_10 _ h (hfix P hP E hE.1 h hh)]
  · rw [SmMask.resE, APF.RMA.distE, SmMask.resEqRed2, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (L2F.ofLatEl (A.polyE P (x.eval V.val))) (L2F.ofLatEl (x.eval fun i => V.coordPart i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [APF.L2F.InfEqLeftStep.dist19]
      exact (hd E hE).trans (powBoundAux_764 hK x htLeRk)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.powBd2 15)).le
    have h₁ := dist_nonneg (x := L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (y := L2F.ofLatEl (x.eval fun i => V.coordPart i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (L2F.ofLatEl (x.eval fun i => V.coordPart i P E)) = δ at key h₁ ⊢
    nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M28988 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由hyLeMaxLeft推出该结论。 -/
theorem goodKeyHSClosed : PrimesIntegralEqCond_2 :=
  hyLeMaxLeft (hyLeRfl valuationCondValuation (goodKey valuationCondValuation) hyLeRfl_2) SummableNeTopOfTsumNeTop.hSClosed
/-- 由box推出该结论。 -/
theorem boxAux_18 (box : LogLog) : PrimesIntegralEqCond_4 := logLogNatCastNonneg box goodKeyHSClosed
/-- 由submHN_2推出该结论。 -/
theorem submHN : PrimesSupportMonomialCond_2 := submHN_2 goodKeyHSClosed
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
