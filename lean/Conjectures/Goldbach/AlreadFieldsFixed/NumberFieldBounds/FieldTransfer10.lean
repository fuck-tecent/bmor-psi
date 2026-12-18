import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LocalDegrees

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 从素数处子模的相对秩定义局部次数，比较直和与矩阵像的贡献。 -/

/- P.M69108 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes)

namespace BlockCopies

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

private abbrev fieldProjectionType69108 {T : Sort*} (_ : T) := T
local instance fieldProjection69108Aux1Part0 : fieldProjectionType69108 @MetDep.gramA := @MetDep.gramA
local instance fieldProjection69108Aux1Part1 : fieldProjectionType69108 @MetDep.gram2 := @MetDep.gram2
local instance fieldProjection69108Aux1Part2 : fieldProjectionType69108 @MetDep.gram3 := @MetDep.gram3
local instance fieldProjection69108Aux1Part3 : fieldProjectionType69108 @MetDep.gramAux_5 := @MetDep.gramAux_5

variable {A : SmMask} {n : ℕ}

def ElimInlInrCond (K : RealDep A n) (s : MetDep A n) (p : sgEquiv × (s.V → sm16)) : Prop :=
  LocMes (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.ssrMvP (Sum.elim s.Z p.2) (inlInr_4 s.w s.w) (inlInr_5 s.a s.a) (APF.RMA.box s.y (p.1 • s.y))
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 * valLtOne K.S s.a 0

open Classical in
def comapEqVal (K : RealDep A n) (s : MetDep A n) : sgEquiv × (s.V → sm16) :=
  if h : ∃ p, ElimInlInrCond K s p then h.choose else (1, s.Z)

theorem unfoldAux_11 {K : RealDep A n} {s : MetDep A n} (h : ∃ p, ElimInlInrCond K s p) :
    ElimInlInrCond K s (comapEqVal K s) := by
  unfold comapEqVal
  split
  · next h' => exact h'.choose_spec
  · contradiction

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
  y := (APF.RMA.box s.y ((comapEqVal K s).1 • s.y))
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def dAt (K : RealDep A n) (s₀ : MetDep A n) : ℕ → MetDep A n
  | 0 => s₀
  | l + 1 => next K (dAt K s₀ l)

structure SizeCardRepGramData (K : RealDep A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : MetDep A n) : Prop where
  hElimGt : LocMes s.Z s.z 0
  size : ∀ α, K.realAux_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.ssrMvP s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.erA 60 + 1)
  logLeRk : s.c + 1 = 2 ^ (l + 1)
  gram : valLtOne K.S s.a 0 = √2 ^ l * g

theorem powLeExp {K : RealDep A n} (hK : K.LamLowDepData) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

/-- 用线性估计证明关于和的断言。 -/
theorem powBoundPowSucc {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmodSubgroupEquivCond_2) {N : ℕ} {g : ℝ} {l : ℕ}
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
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.erA 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.logLeRk]
  · change valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem dataAt_3 {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmodSubgroupEquivCond_2) {N : ℕ} {g : ℝ} {s₀ : MetDep A n}
    (h₀ : SizeCardRepGramData K N g 0 s₀) : ∀ l ≤ K.j₀, SizeCardRepGramData K N g l (dAt K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => powBoundPowSucc hK hD hl (dataAt_3 hK hD h₀ l (Nat.le_of_succ_le hl))

/-- 逐步推得 K.SubmodCond_8 (K.Q ^ 43) s.y 等条件。 -/
theorem submodCondLePow {K : RealDep A n} (hK : K.LamLowDepData) (hM : ArithCond_8) (hB : SubmodCardCond_5) (hR : FamDistCond)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : MetDep A n} (hl : l ≤ K.j₀)
    (I : SizeCardRepGramData K N g l s) :
    K.SubmodCond_8 (K.Q ^ 43) s.y ∧ radius s.y.negShift ≤ √2 ^ l * g + 2 ^ l * (2 * K.erA 60) := by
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
/-- 化简后得到条件 DepH。 -/
theorem hsizeHcard : DepH := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y elimAux_171 hsize hcard hrep
  let s₀ : MetDep A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.erA 60, 1⟩
  have h₀ : SizeCardRepGramData K (K.Q ^ 15 * 2 ^ K.r) (valLtOne K.S a 0) 0 s₀ :=
    ⟨elimAux_171, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (dAt K s₀ l).y, fun l => (comapEqVal K (dAt K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact submodCondLePow hK hM hB hR le_rfl hl (dataAt_3 hK hD h₀ l hl)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF RMA

private theorem negAddRevEq_2 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

private theorem powBoundAux_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (mvPA : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2Aux : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have mul8 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs mvPA
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have finsuppStrictBd : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg mvPA e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have castHomEq : k * e ≤ k := mul_le_of_le_one_right mvPA e1
  have he2Impl : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

/-- 逐步推得条件 DepCondHeightTransferCond。 -/
theorem hdistLog : DepCondHeightTransferCond := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJA hδ hdist hb hX hY
  show (k : ℝ) * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
  have hX' : -A.logAux_2 q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X := hX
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
  have prodMulDistribHprod : A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤
      A.logAux_2 q p x + A.logAux_2 q p ((k : ℝ≥0) • L2F.ofLatEl T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • L2F.ofLatEl T) R hp hR hx hI hxR hIR
  have hlip : |A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) - A.logAux_2 q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T))| ≤
      Real.log q * (radius (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift * dist p Λ) :=
    (hB.evalBd q p Λ hp hΛ).2.1 _
  have hAbsLeEq := (abs_le.1 hlip).1
  have hxp : A.logAux_2 q p x = A.logAux_2 q Λ x + Real.log q * ((A.natNeEval2 q).b x Λ - (A.natNeEval2 q).b x p) := by
    unfold SmMask.logAux_2; ring
  have e1 : radius (L2F.ofLatEl T).negShift ≤ 1 := by
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have exComputableCase := (Ultralimits.InfLeSupIsLat.ceilNonposOne (M := A.M) T).exComputableCase.filterLeB
        (Nat.cast_nonneg _) hm.le
    exact (L2F.rBd2 hm _).trans (by simpa using exComputableCase)
  have hV : (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift = (APF.RMA.box x.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift)) := by
    rw [← negAddRevEq_2, L2F.eqNeSimpEq]
  have hv2Aux : radius (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift ^ 2 =
      radius x.negShift ^ 2 + (k : ℝ) ^ 2 * radius (L2F.ofLatEl T).negShift ^ 2 + 2 *
              ((k : ℝ) * cPair (L2F.ofLatEl T).negShift x.negShift) := by
    rw [hV, powEqMat, val3, matE2, matE x.negShift, NNReal.coe_natCast, mul_pow]
  have hcs : cPair (L2F.ofLatEl T).negShift x.negShift ≤ radius x.negShift * radius (L2F.ofLatEl T).negShift :=
    (le_abs_self _).trans ((matLeMul _ _).trans_eq (mul_comm _ _))
  set a := radius x.negShift
  set v := radius (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift
  set e := radius (L2F.ofLatEl T).negShift
  set s := cPair (L2F.ofLatEl T).negShift x.negShift
  have a0 : 0 ≤ a := valNN _
  have v0 : 0 ≤ v := valNN _
  have e0 : 0 ≤ e := valNN _
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := powBoundAux_301 a0 v0 e0 e1 mvPA hδ hv2Aux (by rw [mul_comm]; exact hcs)
  have hMulLeMulOfNonnegLeftEq_17 := mul_le_mul_of_nonneg_left key hJA
  have hRangeNotMem := mul_le_mul_of_nonneg_left hLogEqHdist v0
  have hLamEq_2 : A.logAux_2 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVleImpl : -A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X + v * (J * (a + δ)) := by linarith
  have argumentAux_22 : (k : ℝ) * A.poly2 q p T ≤
      A.logAux_2 q p x - A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits RMA

private theorem cardPosEq_2 {A : SmMask} (g : sgEquiv) (T : A.M.Sub Unit) :
    A.toGsGeo.actFil g (L2F.ofLatEl T) = L2F.ofLatEl (A.cardPos2 g T) := by
  refine L2F.ext (funext fun a => ?_)
  rw [A.toGsGeo.stepEqAct]
  simp only [L2F.stepEqBot2]
  split_ifs <;> simp [SmMask.cardPos2]

private theorem natAbsEq {A : SmMask} (g : sgEquiv) (y : A.M.F) :
    A.toGsGeo.actFil g y.negShift = (A.toGsGeo.actFil g y).negShift := by
  show A.toGsGeo.actFil g (y.shift (-y.mom1)) =
    (A.toGsGeo.actFil g y).shift (-(A.toGsGeo.actFil g y).mom1)
  rw [A.toGsGeo.natAbs3, A.toGsGeo.sgMatEq]

private theorem sEq_38 {A : SmMask} (g : sgEquiv) (S : A.M.Sub Unit) : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := by
  simp only [SmMask.cardPos2]
  rw [← A.arActA.mul g g⁻¹ Unit S, mul_inv_cancel, A.arActA.one]

/-- 用线性估计证明条件 DepCondHeightTransferCond_7。 -/
theorem hxSub : DepCondHeightTransferCond_7 := by
  intro A C J c toFunFinsupp eL eg q Λ p g x x' S K domDeg hS hK hp hJA hc hx' hU hL hg
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have ext4 : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := sEq_38 g S
  have hArithActionEq_2 : A.SubBotBotCases (A.cardPos2 g⁻¹ S) := hS.arActA g⁻¹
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes DependsMes)
open Arithmetic.G (InrD mat2)

private theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩

private theorem filterBound_6 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.realAux_2 ≤ z α) (l : σ × K.C) : K.realAux_2 ≤ K.filterAux_4 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ cardAux_18 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

/-- 逐点验证条件 DepCondHeightTransferCond_2。 -/
theorem varArithDep_6 : DepCondHeightTransferCond_2 := by
  intro liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal A n ι _ _ K dep τ hstdImpl hshapeImpl
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureEq, derivationDetLaw, -⟩ := Arithmetic.E.arithmeticElimInr
  have bGt := liouvilleAux K dep τ hstdImpl.num hshapeImpl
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
  obtain ⟨y₀, -, hy₀, -⟩ := liouvilleAux_45 K hstdImpl (Z ∘ Prod.map Sum.inl id) (logLeRk2 K dep ∘ Sum.inl) (rangeInclusionDep K dep τ)
    hElimEq_7 (fun x => (bGt.size (.inl x)).1) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := liouvilleAux_45 K hstdImpl Z (logLeRk2 K dep) (depAux_5 K dep τ) elimAux_171
    (fun x => (bGt.size x).1) bGt.card.1 bGt.sum.2.1
  have hIntEq_2 : ∀ α : mat2 dep, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) ((logLeRk2 K dep ∘ algMap K dep τ) α) := fun α => by
    rw [← bGt.kind.2 α]
    exact (bGt.size _).1
  choose Θ hΘ using fun ω => liouvilleAux_45 K hstdImpl (Z ∘ Prod.map (algMap K dep τ) id) (logLeRk2 K dep ∘ algMap K dep τ)
    (polyMvP K dep τ ω) hElimEq_9 hIntEq_2 bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexA K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hDep10 : K.ssrMvP Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erA 60) 100 1 :=
    liouvilleAux_26 K hstdImpl.num Sum.inl Z _ _ _ _ _ _ elimAux_171.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (toLexA K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ bGt.card.1
  obtain ⟨U, h, hU⟩ := exMatDiagonal K hstdImpl.num Z (K.filterAux_4 (logLeRk2 K dep)) (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ elimAux_171
    (filterBound_6 hstdImpl.num fun x => (bGt.size x).2) hcard hDep10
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
    depAux_16 := fun ω => liouvilleAux_26 K hstdImpl.num (algMap K dep τ) Z _ _ _ _ _ _ elimAux_171.1 bGt.injectiveAux_2
      bGt.kind.2 (bGt.hDepEq ω).1 (bGt.hDepEq ω).2 (hΘ ω).2.1
    exMatDiagonal := hU }⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M22574 -/
section
section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF RMA

namespace RangeMaxCond

private theorem iocEqMin {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integrableIoc_2 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem minNonneg {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← iocEqMin (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

/-- 改写后证明 let u : Option (ℕ ⊕ ℕ) → ℝ。 -/
private theorem elimRangeMap (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have hbAux : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    hbAux, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

/-- 以 x * y 为上界。 -/
private theorem rangeLeMul_8 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (hb0Aux : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have distBd4 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := minNonneg ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, hb0Aux])
    rw [elimRangeMap a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero distBd4
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem rangeEq_103 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem maxEqMin (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : SmMask}

private theorem stepNonneg (y : A.M.F) (s : ℝ) : 0 ≤ FMS.rank (y.step s) ∧
    FMS.rank (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (FMS.strictrank.monotone le_top).trans_eq ?_⟩
  rw [FMS.rankmass, A.eNNRealLeMetric]
  simp

private theorem monotoneGtStep_2 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    FMS.rank (y.step ((R : ℝ) - j)) :=
  fun _ _ h => FMS.strictrank.monotone (y.anti (by gcongr))

/-- 求出 radius y.negShift ^ 2 的等价表达式。 -/
private theorem powEqRange_4 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) :
    radius y.negShift ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (FMS.rank (y.step ((R : ℝ) - j))) (FMS.rank (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), FMS.rank (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.addEqRange
  have norm := hy.powEqRk
  rw [A.eNNRealLeMetric] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * FMS.rank (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * FMS.rank (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), FMS.rank (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [L2F.pow3 (show APF.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric),
      rangeEq_103 (monotoneGtStep_2 y R),
    coeff, ← mean, norm]
  ring

end RangeMaxCond

open RangeMaxCond in
/-- 用线性估计证明条件 RangeMaxCond。 -/
theorem mulOneStep : RangeMaxCond := by
  intro A y z R' R hy hz
  have my := hy.addEqRange
  have idealMvPolynomial := hz.addEqRange
  rw [A.eNNRealLeMetric, mul_one] at my idealMvPolynomial
  have evalEqFderiv := rangeLeMul_8 (fun j => FMS.rank (y.step ((R' : ℝ) - j)))
      (fun i => FMS.rank (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (stepNonneg y _).1) (fun j => (stepNonneg y _).2)
        (fun i => (stepNonneg z _).1)
    (fun i => (stepNonneg z _).2) (valNN y.negShift) (valNN z.negShift) (powEqRange_4 hy)
        (powEqRange_4 hz)
  simp only [maxEqMin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← idealMvPolynomial] at evalEqFderiv
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [evalEqFderiv]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField

private abbrev matrixAux_189 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem matrixEq_392 {R : Type} [CommRing R] (a b : R) : matrixAux_189 (a * b) =
    matrixAux_189 a * matrixAux_189 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrixEq_791 {R : Type} [CommRing R] (a b : R) : matrixAux_189 (a + b) =
    matrixAux_189 a + matrixAux_189 b := by
  ext i j
  simp

private theorem opSupSupEqRightLe (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.toSMS.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem matrixBound_69 (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixAux_189 c) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U := by
  refine (A.B.matrixSub_2 ℓ _ U).trans ((A.B.grpOver ℓ).mono ?_)
  have e : mvPolyFractionRing (matrixAux_189 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (SMS.Sub.matLeS _ _ U).trans (SMS.Sub.matEqS U).le

private theorem grpOverEq_29 (A : SmMask) (ℓ : Nat.Primes) : A.B.grpOver ℓ (⊤ : A.M.Sub Unit) =
    (A.natNeEval2 ℓ).T.o := by
  rw [A.B.realize_eq_pl]
  exact (A.natNeEval2 ℓ).realizeTop

private theorem subMonoLe (A : SmMask) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.grpOver ℓ U ≤
    (A.natNeEval2 ℓ).T.o := by
  rw [← grpOverEq_29 A ℓ]
  exact (A.B.grpOver ℓ).mono le_top

private theorem isoBound (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) :
    A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o ≤ (A.natNeEval2 ℓ).T.o := by
  rw [← grpOverEq_29 A ℓ]
  exact matrixBound_69 A ℓ c ⊤

private theorem matrixEqGrpOver (A : SmMask) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixAux_189 (m : A.psIdl)) (A.B.grpOver ℓ U) = A.B.grpOver ℓ U := by
  have e : matrixAux_189 (m : A.psIdl) = matZ A.psIdl ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.grpOver ℓ U ∈ (A.natNeEval2 ℓ).T.C Unit := (A.B.isPurerank ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hvAux : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrixAux_101, A.B.normLeN ℓ _ hC _ hm0, hvAux, Nat.cast_zero]
  exact CSys.sId hC

private theorem matrixBound_173 (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) {S : (A.natNeEval2 ℓ).T.toSMS.Sub Unit}
    (h : S ≤ (A.natNeEval2 ℓ).T.o) : A.B.op ℓ (matrixAux_189 c) S ≤ A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o :=
  opSupSupEqRightLe A ℓ _ h

private theorem grpOverBound_16 (A : SmMask) (ℓ : Nat.Primes) (α β : A.psIdl) (hαβ : ArithAllDegreesFormCond_45 ℓ α β)
    (Y Z : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (hY : A.B.op ℓ (matrixAux_189 α) (A.natNeEval2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixAux_189 β) (A.natNeEval2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.grpOver ℓ U ≤ (A.B.grpOver ℓ U ⊓ Y) ⊔ (A.B.grpOver ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.psIdl) (W : (A.natNeEval2 ℓ).T.toSMS.Sub Unit), A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o ≤ W →
      A.B.op ℓ (matrixAux_189 (d * c)) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (matrixBound_69 A ℓ _ U) ?_
    rw [mul_comm, matrixEq_392, A.B.op_mul]
    exact (matrixBound_173 A ℓ c ((matrixBound_69 A ℓ d U).trans (subMonoLe A ℓ U))).trans hW
  calc A.B.grpOver ℓ U = A.B.op ℓ (matrixAux_189 (m : A.psIdl)) (A.B.grpOver ℓ U) := (matrixEqGrpOver A ℓ m hm U).symm
    _ = A.B.op ℓ (matrixAux_189 (x * α) + matrixAux_189 (y * β)) (A.B.grpOver ℓ U) := by rw [← matrixEq_791, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hZImpl))

private theorem relEq_81 (A : SmMask) (ℓ : Nat.Primes) (α β : A.psIdl) (hαβ : ArithAllDegreesFormCond_45 ℓ α β)
    (Y Z : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (hY : A.B.op ℓ (matrixAux_189 α) (A.natNeEval2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixAux_189 β) (A.natNeEval2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) Y + (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) Z =
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (Y ⊓ Z) := by
  have cNePow := (A.natNeEval2 ℓ).T.rel5 (A := A.B.grpOver ℓ U) (B := A.B.grpOver ℓ U)
      (a := A.B.grpOver ℓ U ⊓ Y)
    (b := A.B.grpOver ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.natNeEval2 ℓ).T.rel_inf, (A.natNeEval2 ℓ).T.rel_inf, sup_idem, inf_idem,
    (A.natNeEval2 ℓ).T.rel_eq_zero_of_le (grpOverBound_16 A ℓ α β hαβ Y Z hY hZImpl U), zero_add] at cNePow
  rw [cNePow, ← (A.natNeEval2 ℓ).T.rel_inf (A.B.grpOver ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem hmPrime {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : ArithAllDegreesFormCond_45 ℓ a b)
    (hc : ArithAllDegreesFormCond_45 ℓ a c) : ArithAllDegreesFormCond_45 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem oneLtNe {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : ArithAllDegreesFormCond_45 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

/-- 用归纳法证明条件 PrimesSubCond_8。 -/
theorem relGrpOver_8 : PrimesSubCond_8 := by
  intro A ℓ k a Y X U hcoAux hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (Y v) =
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (s.inf Y) ∧ A.B.op ℓ (matrixAux_189 (∏ v ∈ s, a v)) (A.natNeEval2 ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_top], le_top⟩
    | insert v s hvAux ih =>
      have hcop : ArithAllDegreesFormCond_45 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => hmPrime ℓ) (oneLtNe ℓ _)
          fun w hw => hcoAux (fun e => hvAux (e ▸ hw))
      rw [Finset.sum_insert hvAux, Finset.inf_insert, Finset.prod_insert hvAux, ih.1]
      refine ⟨relEq_81 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [matrixEq_392, A.B.op_mul]
        exact (opSupSupEqRightLe A ℓ _ (isoBound A ℓ _)).trans (hY v).1
      · rw [mul_comm, matrixEq_392, A.B.op_mul]
        exact (opSupSupEqRightLe A ℓ _ (isoBound A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.natNeEval2 ℓ).T.relBd _ (Finset.le_inf fun v _ => (hY v).2)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF

namespace MatrixCond_38

def matrixAux_632 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem suppEqSucc {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * BinFm.linMat α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, BinFm.linMat, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end MatrixCond_38

open MatrixCond_38 in
/-- 分情况证明条件 MatrixCond_38。 -/
theorem matrixCond_33 : MatrixCond_38 := by
  intro R _ s Q e
  refine ⟨matrixAux_632 s Q e, ?_, ?_⟩
  · ext i k
    rw [suppEqSucc]
    simp only [matrixAux_632, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have hNeA : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right hNeA, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have hNeA : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hNeA]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [matrixAux_632, ite_eq_left h]⟩
    · exact Or.inl (by simp only [matrixAux_632, ite_eq_right h])

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end
end

/- P.M58610 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits
open Arithmetic.G (InrD mat2)

section EqSelfIffTrueSqrtEqZeroTheory
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem minIsLt {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |cardEqT σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold cardEqT
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp

theorem sumEq_152 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- 给出 singleLe S v v 的上界。 -/
theorem sumBound_26 (S : SubRead A n) (v : σ × Fin n → ℝ) :
    singleLe S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  calc singleLe S v v = ∑ x, ∑ y, v x * cardEqT σ n S.κ x y * v y := rfl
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

theorem cBound_8 (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : valLtOne S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.hValueNonneg_3
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold valLtOne
  calc √(singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((sumBound_26 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc

end EqSelfIffTrueSqrtEqZeroTheory

section Weights
variable {n : ℕ}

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

theorem sumLeAdd_2 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) :=
        Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sumLeC hc o

theorem depLeAdd_3 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp

theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n :=
  sumLeAdd_2 (Nat.cast_nonneg i) o _ (depLeAdd_3 o i)

end Weights

section Laws
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

theorem matrixEqCard_5 (M : ℝ) :
    ∑ x : mat2 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (InrD dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]

/-- 以 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam 为上界。 -/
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

theorem powBoundAux_272 (hN : K.LamLowDepData) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.powLeF (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.leTransOnePosLe_2]

/-- 给出 K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 的上界。 -/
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
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.valuePos_8.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.powEq_14]; ring

/-- 给出 valLtOne K.S (polyMvP K dep τ ω) 0 的上界。 -/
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
        _ ≤ _ := by simp only [ite_true]; linarith [hN.addBoundPowPosLe]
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

/-- 以 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam 为上界。 -/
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
      simp only [polyMvP, G.wt, Pi.smul_apply, smul_eq_mul, ite_true]
      by_cases hτ : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
      · obtain ⟨-, -, h1, h2⟩ := pderivGt.ringHomMembership_2 (G.InrD.submatId β)
        by_cases hj : (j : ℕ) = G.InrD.matDep β
        · simp only [hτ, hj, dep3, ite_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, dep3, ite_true, ite_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.InrD.submatId β) = 0 := (hω _).resolve_left hτ
        rw [ite_eq_right hτ, h0]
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

theorem depEqMatrixDep {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : InrD dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.InrD.matDep β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]

/-- 分情况证明和式的比较关系。 -/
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

theorem depPderivGt : DepCondHeightTransferCond_5 := by
  intro _ hLtAux_13 A n ι _ _ K dep τ hN hS
  have pderivGt := hLtAux_13 K dep τ hN hS
  exact ⟨depLeLam_3 K dep τ hN hS, depLeLam_2 K dep τ hN hS, depLeLam_4 K dep τ hN hS pderivGt,
    depLeLam_5 K dep τ hN hS pderivGt, fun N s t hst => depLeLam K dep τ hN hS N s t hst⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M68958 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)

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

private theorem arithmeticAllDegreesFormLe (hN : L.FieldEqSubmatrixCond) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1

private theorem lamBound_3 (hN : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [arithmeticAllDegreesFormLe hN])).trans hN.lam.1

private theorem valuationLeOne_9 (hN : L.FieldEqSubmatrixCond) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := arithmeticAllDegreesFormLe hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (lamBound_3 hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

private theorem powBoundAux_1593 (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule := by
  exact_mod_cast hN.low.1

private theorem mulLeOne_17 (hN : L.FieldEqSubmatrixCond) : 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.hValuePos_2
  have h₀ : 0 ≤ 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold SubRead.algIndepEqZero at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η)]

private theorem hJBound (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [arithmeticAllDegreesFormLe hN]) 36)) hN.size.1

private theorem oneBound_6 (hN : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have hu := arithmeticAllDegreesFormLe hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [hJBound hN]

private theorem topNonneg_2 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.top := by
  have := oneBound_6 hN
  unfold LiftData.top
  positivity

end Units

section Bounds
variable {A : SmMask} {n : ℕ} {L : LiftData A n}

/-- 以 (L.U : ℝ) ^ 13 * (L.ε / 2) 为上界。 -/
private theorem powBoundAux_1370 (hN : L.FieldEqSubmatrixCond) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) :
    √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤
      (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := arithmeticAllDegreesFormLe hN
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

/-- 给出 logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) 的上界。 -/
private theorem logBd9 (hN : L.FieldEqSubmatrixCond) :
    logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := arithmeticAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hρ := powBoundAux_1593 hN
  have hc := L.S.bGt.nonneg
  have hmgAux := hN.powLeAdd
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
      _ ≤ L.J := hmgAux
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

/-- 以 (L.U : ℝ) ^ 14 * L.top 为上界。 -/
private theorem topBound_6 (hN : L.FieldEqSubmatrixCond) :
    (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
  have hu := arithmeticAllDegreesFormLe hN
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

/-- 以 (L.U : ℝ) ^ 45 * L.top 为上界。 -/
private theorem topBd4 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : varLocalHeight s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * varLocalHeight s +
        2 * ((L.U : ℝ) ^ 13 * L.ρ) * logFinrank_2 A.F +
        logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := arithmeticAllDegreesFormLe hN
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
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * varLocalHeight s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * varLocalHeight s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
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

private theorem zModBd2 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : varLocalHeight s ≤ 2 * L.J) :
    varLocalHeight s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := arithmeticAllDegreesFormLe hN
  have hJA := hJBound hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith

/-- 以 L.μ₁ / 2 为上界。 -/
private theorem topBound_17 (hN : L.FieldEqSubmatrixCond) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
      2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := arithmeticAllDegreesFormLe hN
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

/-- 利用外延性证明条件 TypCondCond_10。 -/
theorem topBot_11 : TypCondCond_10 := by
  intro finishAux finishAux_11 codeEquivFin A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum hplAux hy
    parAux_21
  have hM := finishAux L.S
  have hU₀ : 0 < L.U := by have := hN.arithmeticAllDegreesFormLe.1; omega
  obtain ⟨-, -, -, -, hLogEqPosLogEqZeroIff⟩ := codeEquivFin L.S o hle
  obtain ⟨hint, hENNRealGt⟩ := hLogEqPosLogEqZeroIff top bot hplAux
  have elimNode : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) :=
    fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.MvPBall (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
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
  have hT : varLocalHeight s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact zModBd2 hN hs
  have hμ : (univFilter_9 top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (univFilter_9 top o : ℝ) ≤ L.U := by
      exact_mod_cast (topLeSum_3 (hplAux.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.hValueNonneg_3 (Nat.cast_nonneg _)
  have hSLeUniv := finishAux_11 L.S Z w (cardIffValEq o) top bot C s (c * L.ε) (95 * L.π) m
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M70586 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

/-- 逐步推得条件 DepStdCond_3。 -/
theorem depFinrankBound (depCond_8 : DepCond_3) (ref : DepStdCond_4) (good : DepStdCond)
    (weierstrassPE : DepPrimesCond_4) (top : DepPrimesCond_3)
    (mvP4 : DepPrimesCond_7) (small : DepPrimesCond_9) (mvPEqLam : DepPrimesCond_6) (mvPDvdEval : DepPrimesCond_8)
    (atTopAlgebraMap : DepPrimesCond_10) :
    DepStdCond_3 := by
  intro A n ι _ _ K dep τ hK sh rkBd7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK.num sh R rkBd7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCond_8 K dep τ hK.num sh
  refine ⟨⟨q, R.mvPEqEval q m, R.F, logLeRk2 K dep ∘ algMap K dep τ, fun l => m * rangeInc K τ l, mv, hq.le,
    ((A.natNeEval2 q).intgIdL _ 0).2.1, R.depFilter, fun α => ⟨(r.kind.2 α ▸ (r.size (algMap K dep τ α)).1 :),
        (r.size _).2⟩, valuationBound, existsFull, fun z hz => (off z hz).2,
    (weierstrassPE K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        mvP4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ =>
        ⟨R.sub19 q m ω, ((A.natNeEval2 q).intgIdL _ 0).2.1,
    mvPEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      mvPDvdEval K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

/-- 将 finishAux、arithmeticAllDegreesForm_7 等组织成一组数据。 -/
structure SchemeBranchSmoothCurveIntegralData : Prop where
  finishAux : HeightTransferCond_16
  arithmeticAllDegreesForm_7 : HeightTransferCond_22
  transfer : HeightTransferCond
  finishAux_9 : HeightTransferCond_23
  finishAux_4 : HeightTransferCond_8
  finishAux_3 : HeightTransferCond_11
  finishAux_6 : HeightTransferCond_14
  finishAux_10 : HeightTransferCond_15
  finishAux_12 : HeightTransferCond_26
  finishAux_15 : HeightTransferCond_9
  finishAux_8 : HeightTransferCond_12
  finishAux_11 : HeightTransferCond_13
  finishAux_2 : HeightTransferCond_10
  finishAux_17 : HeightTransferCond_19
  heightTransferHlocMon : HeightTransferCond_27
  finishAux_7 : HeightTransferCond_20
  midpoint : HeightTransferCond_18
  finishAux_5 : HeightTransferCond_17
  finishAux_13 : TypCondCardCondCond_2
  finishAux_14 : HeightTransferDepCondCond_5
  finishAux_16 : ArithAllDegreesFormCond_35

/-- 逐步推得条件 SlopeEstimate。 -/
theorem transferHeightTransfer (arith : ∃ A : AGG, IsFrobeniusRankInvariant A) (extend : NumFieldCond_14)
    (bGt : ModelCondCond_3) (finishAux_18 : NumFieldPrimesCond)
    (finrankFinrankPos_4 : NumFieldCond_13) (finishAux_19 : NumFieldIndicatorEq)
    (level : MaxLogCond_4) (evalEqPow : SchemeBranchSmoothCurveIntegralData)
    (st : BirationalData) : SlopeEstimate := by
  have finishAux : NumFieldCond_3 := evalEqPow.finishAux finishAux_18
  have arithmeticAllDegreesForm_7 : NumFieldExpCond_2 := evalEqPow.arithmeticAllDegreesForm_7
  have transfer : HtTransferA := evalEqPow.transfer finishAux
  have finishAux_9 : ArithAllDegreesFormCond_12 := evalEqPow.finishAux_9
  have finishAux_4 : TypCond_2 := evalEqPow.finishAux_4
  have finishAux_3 : SubmodDecCond := evalEqPow.finishAux_3
  have finishAux_6 : SubmodFamCond := evalEqPow.finishAux_6
  have finishAux_10 : SubmodElimCond := evalEqPow.finishAux_10
  have finishAux_12 : SubmodFamCond_2 := evalEqPow.finishAux_12 finishAux transfer finishAux_4
  have finishAux_15 : SubmodCardCond_7 := evalEqPow.finishAux_15 finishAux transfer finishAux_4 finishAux_3
  have finishAux_8 : PminInjectiveCond := evalEqPow.finishAux_8 finishAux arithmeticAllDegreesForm_7
  have finishAux_11 : SubmodTopCond := evalEqPow.finishAux_11 finishAux finishAux_4 finishAux_8
  have finishAux_2 : SubmodLocCond_2 := evalEqPow.finishAux_2 finishAux transfer finishAux_4
  have finishAux_17 : SubmodLocCond_4 := evalEqPow.finishAux_17
  have heightTransferHlocMon : SubgroupEquivCardCond := evalEqPow.heightTransferHlocMon finishAux transfer finishAux_17
  have finishAux_7 : SubgroupEquivCond := evalEqPow.finishAux_7 transfer heightTransferHlocMon
  have midpoint : PlaceMatrixCond := evalEqPow.midpoint
  have finishAux_5 : SubmodCond_15 := evalEqPow.finishAux_5 finishAux_4 finishAux_3
  have finishAux_13 : MetricSpaceDistCond := evalEqPow.finishAux_13
  have finishAux_14 : CardMembershipCardCond := evalEqPow.finishAux_14
  have finishAux_16 : PrimesResCond := evalEqPow.finishAux_16 finishAux_18
  have finish : SubmodSubgroupEquivCond := st.finish finishAux finishAux_9 finishAux_4 finishAux_3
  have liouvilleAux_54 : BaseLiftCond := st.liouvilleAux_54 finishAux finishAux_4 finishAux_3 finishAux_6 finish
  have liouvilleAux_50 : BddDeg := st.liouvilleAux_50 finishAux transfer finishAux_6 finishAux_5 finish
  have liouvilleAux_65 : ElimLogCond := st.liouvilleAux_65 finishAux arithmeticAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6 finishAux_8
      finishAux_13 finish
  have liouvilleAux_70 : CardCond_9 := st.liouvilleAux_70 finishAux finishAux_9 finishAux_4 finishAux_3 finishAux_6
      finishAux_15 finish
  have liouvilleAux_47 : ElimLogCond_2 := st.liouvilleAux_47 finishAux finishAux_3 finishAux_6 finishAux_10 finish
  have liouvilleAux_53 : NumFieldCond_7 := st.liouvilleAux_53 finrankFinrankPos_4
  have codeEquivFin : RankInjOnCond := st.codeEquivFin
  have liouvilleAux_68 : MatrixMatrixCondCond := st.liouvilleAux_68 codeEquivFin
  have swapAt : SubmodIsUnitCond := st.swapAt finishAux_4 codeEquivFin
  have liouvilleAux_58 : TopBotCond_4 := st.liouvilleAux_58 finishAux_4 codeEquivFin
  have hflatCharZero : TopBotCond_3 := st.hflatCharZero finishAux_6
  have liouvilleAux_66 : SubmodTopCond_3 := st.liouvilleAux_66 finishAux finishAux_11 codeEquivFin
  have liouvilleAux_69 : SubmodTopCond_2 := st.liouvilleAux_69 finishAux arithmeticAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12 finishAux_9
      swapAt liouvilleAux_66
  have liouvilleAux_31 : PrimesSubgroupEquivCond_2 := st.liouvilleAux_31
  have hMap_30 : TopBotCond_2 := st.hMap_30 finishAux arithmeticAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6
      finishAux_12
    finishAux_9 finishAux_13 finish codeEquivFin liouvilleAux_58 liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_64 : BddDegreeCond_5 := st.liouvilleAux_64 finishAux arithmeticAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12
      finishAux_9 finish
    codeEquivFin swapAt liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_51 : MatrixCondCond_2 := st.liouvilleAux_51 finishAux finishAux_3 finishAux_6 finish liouvilleAux_54 liouvilleAux_50
      codeEquivFin liouvilleAux_68
  have liouvilleAux_55 : BaseCardCond := st.liouvilleAux_55 arithmeticAllDegreesForm_7 liouvilleAux_54 liouvilleAux_70 codeEquivFin hflatCharZero
      liouvilleAux_64 liouvilleAux_51
  have liouvilleAux_61 : LiftSingleCond := st.liouvilleAux_61 liouvilleAux_54 liouvilleAux_50 liouvilleAux_65 liouvilleAux_70 liouvilleAux_47
  have liouvilleAux_46 : CardMembershipBaseCond := st.liouvilleAux_46 liouvilleAux_54 liouvilleAux_61
  have liouvilleAux_62 : CardSubmodEqCond := st.liouvilleAux_62 liouvilleAux_54 codeEquivFin hflatCharZero hMap_30 liouvilleAux_51
  have liouvilleAux_60 : SubmodEqPhaseCond := st.liouvilleAux_60 liouvilleAux_62 liouvilleAux_55 liouvilleAux_51
  have liouvilleAux_56 : CardCond_17 := st.liouvilleAux_56 arithmeticAllDegreesForm_7 codeEquivFin hflatCharZero liouvilleAux_64 liouvilleAux_55
      liouvilleAux_60
    liouvilleAux_51
  have arithmeticCond : ArithCond_8 := st.arithmeticCond transfer
  have liouvilleAux_2 : ArithCond_7 := st.liouvilleAux_2 finishAux transfer finishAux_4 finishAux_3 finishAux_2 arithmeticCond
  have liouvilleAux_6 : DepMatrixDepCond := st.liouvilleAux_6
  have liouvilleAux_26 : SubmodLocCond := st.liouvilleAux_26 finishAux finishAux_4 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_9 : DepCond_10 := st.liouvilleAux_9 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_5 : SubmodCardCond_5 := st.liouvilleAux_5 finishAux_6
  have liouvilleAux_3 : FamDistCond := st.liouvilleAux_3 finishAux finishAux_9 finishAux_3 finishAux_12 arithmeticCond
  have liouvilleAux_13 : PrimesLocCond := st.liouvilleAux_13
  have liouvilleAux_45 : StdSubmodCond := st.liouvilleAux_45 finishAux finishAux_4 finishAux_3 finishAux_15 liouvilleAux_6
  have liouvilleAux_29 : SubmodSubgroupEquivCond_3 := st.liouvilleAux_29 finishAux arithmeticAllDegreesForm_7 finishAux_3 finishAux_11
  have liouvilleAux_17 : StdLogCond := st.liouvilleAux_17 finishAux arithmeticAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29
  have liouvilleAux_67 : SubmodSubgroupEquivCond_2 := st.liouvilleAux_67 finishAux transfer finishAux_3 finishAux_5 arithmeticCond
  have exMatDiagonal : BlockCopies := st.exMatDiagonal arithmeticCond liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_67
  have upperBound : PrimesSubCond_2 := st.upperBound
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCond := st.linearIndependentFintypeCardLe
  have liouvilleAux : DepCond_3 := st.liouvilleAux
  have liouvilleAux_38 : DepCond_4 := st.liouvilleAux_38 liouvilleAux
  have liouvilleAux_4 : DepCond_5 := st.liouvilleAux_4 finishAux_9 liouvilleAux
  have liouvilleAux_12 : DepCond_8 := st.liouvilleAux_12 finishAux_9 liouvilleAux liouvilleAux_4
  have liouvilleAux_41 : DepStdCond_4 := st.liouvilleAux_41 liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal
  have pointRep : DepStdCond := st.pointRep finishAux transfer liouvilleAux arithmeticCond liouvilleAux_17
  have liouvilleAux_14 : DepPrimesCond := st.liouvilleAux_14 liouvilleAux liouvilleAux_13
  have liouvilleAux_15 : DepPrimesCond_4 := st.liouvilleAux_15 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
      liouvilleAux_13 liouvilleAux_14
  have liouvilleAux_11 : DepPrimesCond_2 := st.liouvilleAux_11 finishAux liouvilleAux liouvilleAux_38 liouvilleAux_5
  have denDom : ExplicitInequalitiesCond := st.denDom midpoint liouvilleAux_4
  have liouvilleAux_16 : DepPrimesCond_5 := st.liouvilleAux_16 liouvilleAux_15 denDom
  have liouvilleAux_40 : DepPrimesCond_3 := st.liouvilleAux_40 finishAux_2 finishAux_7 arithmeticCond liouvilleAux_15 liouvilleAux_11
      liouvilleAux_16
  have liouvilleAux_42 : DepPrimesCond_7 := st.liouvilleAux_42 liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_36 : DepPrimesCond_9 := st.liouvilleAux_36 liouvilleAux liouvilleAux_38 liouvilleAux_5 liouvilleAux_15
  have liouvilleAux_34 : DepPrimesCond_6 := st.liouvilleAux_34 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_39 : DepPrimesCond_8 := st.liouvilleAux_39 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_37 : DepPrimesCond_10 := st.liouvilleAux_37 liouvilleAux liouvilleAux_38 liouvilleAux_5
  have liouvilleAux_32 : DepSpecialisesElimCond := st.liouvilleAux_32 finishAux_4 liouvilleAux_6
  have liouvilleAux_19 : DepMatrixCond_3 := st.liouvilleAux_19 finishAux_2 liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2
      liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_33 : DepMatrixCond_4 := st.liouvilleAux_33 finishAux_2 arithmeticCond liouvilleAux_2
  have liouvilleAux_22 : DepStdCond_5 := st.liouvilleAux_22 liouvilleAux liouvilleAux_4 liouvilleAux_45 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 arithmeticCond
      liouvilleAux_33
  have liouvilleAux_20 : DepCond_7 := st.liouvilleAux_20 finishAux finishAux_4 finishAux_3 arithmeticCond
  have liouvilleAux_35 : DepSubCond_2 := st.liouvilleAux_35 finishAux
  have liouvilleAux_8 : DepSubCond := st.liouvilleAux_8 finishAux liouvilleAux liouvilleAux_5 liouvilleAux_35
  have liouvilleAux_7 : DepSubgroupEquivCond := st.liouvilleAux_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_20 liouvilleAux_35
  have liouvilleAux_10 : DepForAllDataCond := st.liouvilleAux_10 finishAux liouvilleAux_32 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_21 : DepIntegralEqCond := st.liouvilleAux_21 finishAux_2 arithmeticCond liouvilleAux_2 liouvilleAux_10 upperBound
  have corner : DepDist := st.corner finishAux_9 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_23 : DepCond_9 := st.liouvilleAux_23 finishAux_2 arithmeticCond liouvilleAux_6 liouvilleAux_10
  have liouvilleAux_27 : DepDepCondCond := st.liouvilleAux_27 liouvilleAux_6 liouvilleAux_8 liouvilleAux_7
  have congruence : ToBlocksCond := st.congruence arithmeticAllDegreesForm_7 arithmeticCond liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_29
      liouvilleAux_19
    liouvilleAux_20 liouvilleAux_8 liouvilleAux_7
  have liouville : Liouville := st.liouville liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3
      linearIndependentFintypeCardLe
    liouvilleAux_10 liouvilleAux_21 corner
  have reduction : NumRk := st.reduction finishAux arithmeticAllDegreesForm_7 liouvilleAux liouvilleAux_5 liouvilleAux_8
      liouvilleAux_7
  have liouvilleAux_28 : OrderReductionHypothesesDepCond := st.liouvilleAux_28
  have othersAux : DepStdCond_2 := st.othersAux
  have liouvilleAux_24 : DepOrderReductionHypothesesCond := st.liouvilleAux_24 arithmeticAllDegreesForm_7 liouvilleAux_28
  have liouvilleAux_25 : DepMatrixCond_2 := st.liouvilleAux_25 liouvilleAux_6
  have hPointRepEq : DepStdCond_3 := depFinrankBound liouvilleAux liouvilleAux_41 pointRep liouvilleAux_15
      liouvilleAux_40 liouvilleAux_42
    liouvilleAux_36 liouvilleAux_34 liouvilleAux_39 liouvilleAux_37
  have liouvilleAux_43 : StdOrderReductionHypothesesCond := st.liouvilleAux_43 liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq
      liouvilleAux_22
    liouvilleAux_23 liouvilleAux_27 congruence liouville reduction liouvilleAux_24
  have liouvilleAux_52 : NumFieldLogFinrankCond_2 := st.liouvilleAux_52
  have liouvilleAux_18 : ContainsSpecialLinearCardCond_10 := st.liouvilleAux_18 finishAux_14
  have liouvilleAux_30 : LamExpCond := st.liouvilleAux_30
  have liouvilleAux_57 : SubmodCond_19 := st.liouvilleAux_57 liouvilleAux_30
  have liouvilleAux_63 : SubmodInsertRangeCond := st.liouvilleAux_63 finishAux_18 liouvilleAux_18 liouvilleAux_30
  have liouvilleAux_49 : SubmodCond_21 := st.liouvilleAux_49 liouvilleAux_30 liouvilleAux_57 liouvilleAux_63 liouvilleAux_46
  have liouvilleAux_48 : LogFinrankSubmodCond := st.liouvilleAux_48 arithmeticAllDegreesForm_7 liouvilleAux_30
  have liouvilleAux_59 : LogFinrankSubmodCond_2 := st.liouvilleAux_59 finishAux arithmeticAllDegreesForm_7 finishAux_3 liouvilleAux_54 liouvilleAux_56 liouvilleAux_30
      liouvilleAux_57
    liouvilleAux_63 liouvilleAux_49
  intro F _ _ T s m J hyp one hJA
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempDeg A₀
  obtain ⟨B, dg, elimA3⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.UFRep.powBoundAux_74 hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := liouvilleAux_52 F T.n m J n0 nm hJA
  obtain ⟨G⟩ := finishAux_19 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := liouvilleAux_53 F
  obtain ⟨s₁, s₂⟩ := liouvilleAux_18 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, facBd, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : SmMask := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, pMemIdeal⟩ := finishAux_16 (A := A) S₀ ξ (bGt A) (S₀.hValueNonneg_3.trans num.zilberHeights.2.1) cont
  have pre : sm22 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, facBd, pMemIdeal, sizes, elimA3⟩
  exact liouvilleAux_43 (A := A) T (insertRangeSubmod S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨liouvilleAux_48 pre, (liouvilleAux_59 pre).1, (liouvilleAux_59 pre).2⟩ hyp one rfl tol

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
