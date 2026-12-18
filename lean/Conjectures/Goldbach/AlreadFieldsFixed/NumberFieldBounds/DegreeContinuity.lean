import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.OrbitSplitting
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.SuccessiveDistances
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits4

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

/-! 利用局部秩和赋值的估计，控制群作用下次数的变化。 控制素数处约化的误差，用距离三角不等式把估计传递给附近的点。 通过积分基和加权齐次化，把二元型的估计推广到任意次数的数域。 -/

/- P.M47935 -/
section
section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)

def logRel (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * AddNeTopLeAdd.relOver5 ℓ (φ * m.factorization ℓ) U U'

def primesLog_3 (A : AGG) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U'

def submodAux_177 {α : Type} : sm6 α → ℕ
  | .atom _ => 1
  | .sup x y => submodAux_177 x + submodAux_177 y
  | .inf x y => submodAux_177 x + submodAux_177 y

def submodAux_183 {α : Type} (g : α → ℝ) : sm6 α → ℝ
  | .atom a => g a
  | .sup x y => submodAux_183 g x + submodAux_183 g y
  | .inf x y => submodAux_183 g x + submodAux_183 g y

def submodAux_191 (A : AGG) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : sm6 α → ℝ
  | .atom _ => 0
  | .sup x y => submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)

def E1Impl : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logRel A m φ U U' ∧ logRel A m φ U U' ≤ Real.log m * φ * rel U U'

def EuPl : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' hGt_10 : A.M.Sub Unit), 0 ≤ φ →
  logRel A m φ U hGt_10 ≤ logRel A m φ U U' + logRel A m φ U' hGt_10

def SubDegCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
  0 ≤ primesLog_3 A U U' ∧ primesLog_3 A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def unifIffSr : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → A.StepGen (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤
      submodAux_177 x * (D + 4)

def IntegralAffineCharts : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def PrimesLogCond : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def R1A : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U →
    A.StepGen U' →
  rkDist (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' ∧
  rkDist (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.locJoinDefect P U U'

def R2A : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : sm6 α), x.ForAllA (fun a => A.StepGen (f a)) →
  rkDist (A.red P (x.eval f)) (x.eval V) ≤ submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_191 A P f x

def AlgNumbersIsCMCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submodAux_177 x * (4 + submodAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → submodAux_191 A P f x ≤ submodAux_177 x * η

end Arithmetic.E.BdH
end
end
end

/- P.M54509 -/
section
section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)

def NumFieldMvPolyCond_2 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gsReal d b - gsReal d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def cardOnePt : Prop := ∀ (L : Type) [CRL L] (y : L2F L) (v : ℝ≥0), 0 < v →
  y.rankMes = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = gsReal (Real.sqrt v) c

def GsDist : Prop := ∀ (L : Type) [CRL L] (x w : L2F L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  rkDist (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def subringAux_45 : Prop := ∀ (A : AGG) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFil P y) w ≤ e →
  rkDist (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end Arithmetic.E.BdH

namespace Arithmetic.E.BdH

def StabSubringCond : Prop := SubDegCond → unifIffSr
def LieSubringCond : Prop := IntegralAffineCharts → SubDegCond → unifIffSr → AlgNumbersIsCMCond
def CoeffNormFamCond : Prop := R1A → R2A
def SubringSublatticeSubCond : Prop := NumFieldMvPolyCond_2 → cardOnePt → GsDist
def SubringSublatticeSubCond_2 : Prop := GsDist → subringAux_45

end Arithmetic.E.BdH
end
end
end

/- P.M36062 -/
section
section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat

theorem hUSup : SubDegCond := by
  intro A d U U' hU hU'
  have sup := d.degBd hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (AGG.smsSup hU hU')
  have hi := d.nonpos _ (AGG.smsInf hU hU')
  unfold primesLog_3
  exact ⟨h0, by linarith, by linarith, by linarith⟩

/-- 用归纳法证明条件 StabSubringCond。 -/
theorem atomDeg : StabSubringCond := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨expAux_15, ha⟩ := hx
    refine ⟨expAux_15, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsSup wyA wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsInf wyA wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem logBound_65 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem logBound_195 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (logBound_65 P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (logBound_65 P))

theorem logMulPos_2 : IntegralAffineCharts := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (logBound_195 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem logMulPos : PrimesLogCond := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem submodForAllData {α : Type} {q : α → Prop} : ∀ {x : sm6 α}, x.ForAllA q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => submodForAllData (x := x) h.1
  | .inf x _, h => submodForAllData (x := x) h.1

/-- 构造满足对数条件的 B。 -/
private theorem mulBoundAux_251 (lieAux_141 : IntegralAffineCharts) (hI : SubDegCond) (hW : unifIffSr) (A : AGG) (d : ArakDeg A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a))) (hN : (submodAux_177 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((submodAux_177 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submodAux_191 A P f x ≤ ((submodAux_177 x : ℝ) - 1) * η := by
  classical
  -- 对 x 作归纳，分别处理初始情形与归纳步骤。
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((submodAux_177 (sm6.sup y z) : ℕ) : ℝ) = submodAux_177 y + submodAux_177 z := by
      change ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submodAux_177 y : ℝ) + submodAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submodAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submodAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BddDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submodAux_177 y : ℝ) + submodAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BddDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BddDegreeCond_3
      have hc : ((hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BddDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submodAux_191 A P f y + submodAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((submodAux_177 (sm6.inf y z) : ℕ) : ℝ) = submodAux_177 y + submodAux_177 z := by
      change ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submodAux_177 y : ℝ) + submodAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submodAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submodAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BddDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submodAux_177 y : ℝ) + submodAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BddDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BddDegreeCond_3
      have hc : ((hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BddDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submodAux_191 A P f y + submodAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem nonposMulBound : LieSubringCond := by
  intro lieAux_141 hI hW A d α f D η x hx hη
  obtain ⟨a, expAux_15, ha⟩ := submodForAllData hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ expAux_15]
  obtain ⟨B, hB, hP⟩ := mulBoundAux_251 lieAux_141 hI hW A d f D η (submodAux_177 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ submodAux_177 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (submodAux_177 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end Arithmetic.E.BdH
end
end
end

/- P.M28245 -/
section
section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)

namespace SumSubtypeOfMemLogNatEqSumTheory

theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors)
      (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end SumSubtypeOfMemLogNatEqSumTheory

open SumSubtypeOfMemLogNatEqSumTheory in
theorem exp5 : E1Impl := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'

open SumSubtypeOfMemLogNatEqSumTheory in
theorem e2 : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10

end Arithmetic.E.BdH
end
end
end

/- P.M75175 -/
section
section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat

private theorem redEq_13 (A : AGG) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) =
    val U := A.rank_red P U

private theorem redBound_4 (A : AGG) (d : ArakDeg A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.StepGen U) (h' : A.StepGen U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
          Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq]
      using bound

theorem boundRedBound : R1A := by
  intro A d P U U' h h'
  have bound := redBound_4 A d P h h'
  rw [supInfCommEq, subE3 ((A.red P).mono.le_map_sup U U'), subE3 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (A.red P U) (A.red P U')
  simp only [redEq_13] at bound below ⊢
  linarith

private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']

private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']

private theorem evalLeLevel (A : AGG) {α : Type} (f : α → A.M.Sub Unit) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a))) : A.StepGen (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact AGG.smsSup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact AGG.smsInf (ih hx.1) (ih' hx.2)

/-- 用归纳法证明条件 CoeffNormFamCond。 -/
theorem atomRed : CoeffNormFamCond := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show rkDist (A.red P (f a)) (V a) ≤ rkDist (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := addBd39 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := addBd31 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.2]

end Arithmetic.E.BdH
end
end
end

/- P.M94761 -/
section
open MeasureTheory
open scoped NNReal

noncomputable section

namespace Arithmetic.E.BdH
open APF

private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

open APF.RLat

theorem lawSqrt : cardOnePt := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := stepEq_35 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h

/-- 逐步推得条件 SubringSublatticeSubCond。 -/
theorem lawSqrt_2 : SubringSublatticeSubCond := by
  intro hT hV L _ x w v e r b hvAux hr law hd
  have hsvImpl : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvAux)
  have hvalAux := hV L w v hvAux law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have completionE : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, hvalAux, hvalAux, e1]
    have h := hT (Real.sqrt v) (a - r) a hsvImpl
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have traceBound_2 : ∀ (p q : L2F L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := L2F.relLeDist p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (relBd2 _ (w.step (b - r)) _).trans (add_le_add (traceBound_2 x w b hd) (completionE b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := relBd2 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := traceBound_2 w x (b + r) (by rwa [dist_comm])
    have g2 := completionE (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [rel2, mul_div_assoc]
  linarith

end Arithmetic.E.BdH
end
end

/- P.M19531 -/
section
open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace Arithmetic.E.BdH

private theorem gaussianRealLeENNReal (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

/-- 给出 |APF.gsReal d b - APF.gsReal d b'| 的上界。 -/
private theorem sqrtIci (d b b' : ℝ) (hd : 0 < d) (h : b ≤ b') :
    |APF.gsReal d b - APF.gsReal d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have hsetAux : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hbdAux : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Set.Ico_union_Ici_eq_Ici hbdAux]
    exact measure_union (Set.disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : APF.gsReal d b - APF.gsReal d b' =
      (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [APF.gsReal, hsetAux, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 hbdAux)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussianRealLeENNReal _ _)).trans (le_of_eq ?_)
  field_simp

theorem leTotalAbsSubComm : NumFieldMvPolyCond_2 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b b' hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b' b hd h

end Arithmetic.E.BdH
end
end

/- P.M99827 -/
section
section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat

def sr28 : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submodAux_177 x * (4 + submodAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      rkDist (A.red P (x.eval f)) (x.eval V) ≤ submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_177 x * η

theorem expPeriod (r2 : R2A) (prodEqMul : AlgNumbersIsCMCond) : sr28 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := prodEqMul A d α f D η x hx hη
  exact ⟨B, hB, fun P logHt8 V => (r2 A d P α f V x (sm6.ForAllA.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P logHt8))⟩

end Arithmetic.E.BdH
end
end
end

/- P.M39876 -/
section
section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)

private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors)
      (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤
    φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem unfoldLogRel : E1Impl := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'

theorem logRelSumAddDistrib : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10

end Arithmetic.E.BdH
end
end
end

/- P.M56936 -/
section
section

noncomputable section

namespace Arithmetic.E.BdH

def LieSubringCond_2 : Prop :=
  E1Impl ∧ EuPl ∧ SubDegCond ∧ unifIffSr ∧ IntegralAffineCharts ∧ PrimesLogCond ∧ AlgNumbersIsCMCond ∧ R1A ∧ R2A ∧ NumFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45

end Arithmetic.E.BdH
end
end
end

/- P.M52570 -/
section
section

noncomputable section

namespace Arithmetic.E.BdH

def LieSubringCond_4 : Prop :=
  E1Impl ∧ EuPl ∧ SubDegCond ∧ unifIffSr ∧ IntegralAffineCharts ∧ PrimesLogCond ∧ AlgNumbersIsCMCond ∧ R1A ∧ R2A ∧ sr28 ∧ NumFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45

theorem resAux_14 : SubringSublatticeSubCond_2 := fun h A P y w v e r b hvAux hr hl hd =>
    h _ (A.reduceFil P y) w v e r b hvAux hr hl hd

theorem expPeriodRes (e1 : E1Impl) (e2 : EuPl) (i1A : SubDegCond) (w1A : StabSubringCond) (mk : IntegralAffineCharts) (isHomogEqSum : PrimesLogCond) (prodEqMul : LieSubringCond)
    (r1 : R1A)
    (r2 : CoeffNormFamCond) (oneLtVal : NumFieldMvPolyCond_2) (fldNorm : cardOnePt) (evalEqOne : SubringSublatticeSubCond) : LieSubringCond_4 :=
  have w := w1A i1A
  have n := evalEqOne oneLtVal fldNorm
  have m := prodEqMul mk i1A w
  have r := r2 r1
  ⟨e1, e2, i1A, w, mk, isHomogEqSum, m, r1, r, expPeriod r m, oneLtVal, fldNorm, n, resAux_14 n⟩

end Arithmetic.E.BdH
end
end
end

/- P.M03897 -/
section
noncomputable section

namespace Arithmetic.E.BdH

theorem hUSupAtomDeg : LieSubringCond_4 :=
  expPeriodRes unfoldLogRel logRelSumAddDistrib hUSup atomDeg
      logMulPos_2
    logMulPos nonposMulBound boundRedBound atomRed
        leTotalAbsSubComm
    lawSqrt lawSqrt_2

end Arithmetic.E.BdH
end
end

/- P.M54543 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

variable {A : AGG} (d : ArakDeg A)

def poly2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.grpPrimes q T n

def logAux_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def boundCondPrimesLog (A : AGG) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  BdH.primesLog_3 A U U' - Real.log q * A.locJoinDefect q U U'

def inrEqSubmod {k : ℕ} (E : SuppDeg A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.rHBd (0, 1)) + 186 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)

abbrev cardPos2 (A : AGG) (g : renamingGroup MAI) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

end Arithmetic.E.ValMvP
end
end

/- P.M27980 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)

def MvPolyAlgNumbers : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k), E.saMvP (0, 1) → ∀ s :
    Finset Nat.Primes,
  ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ ≤ inrEqSubmod d E

def C2Impl : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.saMvP ((s : ℚ), 1) →
  E.sections (j + 1) ≤ ratIm (BinFm.symMat !![1, -s; 0, 1] (j + 1))
    (BinFm.piSp fun i : Fin (j + 1) => (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k))

def matrixLeSubmod : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k →
    s ≠ 0 → u ∣ s →
  E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
    ((A.pl ℓ).T.subA ((G : ℝ) * padicValInt ℓ u)
        (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))) ≤
    A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))

def evalNeEvalEval : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ),
    2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * BdH.logRel A u G ((E.rHBd (0, 1)).step a)
        ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ inrEqSubmod d E

def PolydiscPointCounting : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q),
  (∀ T, A.grpPrimes q (cardPos2 A g T) (g • n) = A.grpPrimes q T n) ∧
      (∀ T, A.StepGen T → poly2 d q (g • n) (cardPos2 A g T) = poly2 d q n T) ∧
  (∀ y, A.IsFinGenerated y → logAux_2 d q (g • n) (A.toGsGeo.actFil g y) = logAux_2 d q n y) ∧
  ∀ y z, A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z

def T2A : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).intE n = 0 →
    (A.pl q).intE n' = 0 →
  (∀ T, |poly2 d q n T - poly2 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |logAux_2 d q n y - logAux_2 d q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.grpPrimes q S n - A.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o) ∧
  (∀ y, A.IsFinGenerated y → -logAux_2 d q n y ≤ Real.log q * dist n L2Pt.o * radius y.negShift) ∧
  ∀ y w : A.M.F, logAux_2 d q ((A.pl q).isUnitIffEval w) y ≤ d.D y - Real.log q * cPair y.negShift w.negShift

def SpanAct : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q), (A.pl q).intE n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), logAux_2 d q n (c • L2F.ofLatEl T) = -(c * poly2 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.LogLog C → 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R →
      BinFm.IntStep z R →
    logAux_2 d q n (APF.RMA.box y z) ≤ logAux_2 d q n y + logAux_2 d q n z + C * R * Real.log (2 * R)

def SiegelSetBounds : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit),
    A.StepGen S → A.StepGen T →
  0 ≤ boundCondPrimesLog A q S T ∧ poly2 d q n S + poly2 d q n T + boundCondPrimesLog A q S T ≤
      poly2 d q n (S ⊔ T) + poly2 d q n (S ⊓ T) + 4

def PrimesIntegralEqCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ)
    (a : ℤ),
  (A.pl q).intE n = 0 → A.IsFinGenerated y → BinFm.IntStep y R → 0 < L →
  A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
      BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
      radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
  (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) =
      Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    logAux_2 d q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - logAux_2 d q n y ≤ L * poly2 d q n (y.step c)

def PrimesSubCond : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U →
    A.StepGen U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → BdH.logRel A m φ U U' ≤ BdH.logRel A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    BdH.logRel A m φ (U ⊔ U') V ≤ BdH.logRel A m φ U V + BdH.logRel A m φ U' V + boundCondPrimesLog A
        q U U' ∧
    BdH.logRel A m φ V (U ⊓ U') ≤ BdH.logRel A m φ V U + BdH.logRel A m φ V U' + boundCondPrimesLog A
        q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * RLat.rel U U' - BdH.logRel A (m f) (φ f) U U') ≤
        boundCondPrimesLog A q U U'

end Arithmetic.E.ValMvP
end
end

/- P.M87777 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)

def contEqFderiv {A : AGG} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).isUnitIffEval x) - cPair x.negShift z.negShift

def SgEquivSubH : Prop := ∀ (A : AGG) (g : renamingGroup MAI) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  BdH.logRel A m φ (cardPos2 A g U) (cardPos2 A g U') = BdH.logRel A m φ U U'

def submonoidAux : Prop := ∀ (A : AGG) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * contEqFderiv q Θ x) ≤
      (A.pl q).b T ((A.pl q).isUnitIffEval (APF.RMA.box x Θ))

def idealMvPowerSeries_3 : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.IsFinGenerated w → A.IsFinGenerated Θ →
  BinFm.IntStep w R → BinFm.IntStep Θ R → 0 < N →
  contEqFderiv q (m • Θ) (m • w) ≤ m * (A.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))

def ArithCond_191 : Prop := C2Impl → matrixLeSubmod
def ArithCond_153 : Prop := MvPolyAlgNumbers → matrixLeSubmod → evalNeEvalEval

structure PostCarrier : Prop where
  dvdRflAlg : evalNeEvalEval
  t1 : PolydiscPointCounting
  t2 : T2A
  t3A : SpanAct
  univPiFinset : SiegelSetBounds
  ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond
  powBd10 : PrimesSubCond
  t8 : SgEquivSubH
  g1 : submonoidAux
  g2 : idealMvPowerSeries_3

theorem postCarrier_2 (c1 : MvPolyAlgNumbers) (c2 : C2Impl) (ofNat2 : ArithCond_191) (dvdRflAlg : ArithCond_153) (t1 : PolydiscPointCounting) (t2 : T2A) (t3A : SpanAct) (univPiFinset : SiegelSetBounds)
    (ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond) (powBd10 : PrimesSubCond)
    (t8 : SgEquivSubH) (g1 : submonoidAux) (g2 : idealMvPowerSeries_3) : PostCarrier :=
  ⟨dvdRflAlg c1 (ofNat2 c2), t1, t2, t3A, univPiFinset, ltOfLeOfNeSubAddCancel, powBd10, t8, g1, g2⟩

end Arithmetic.E.ValMvP
end
end

/- P.M65945 -/
section
open scoped NNReal
open Filter Topology
noncomputable section
namespace Arithmetic.E.ValMvP
open APF RMA CAT0

private theorem negAddRevEq {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box u.negShift w.negShift) =
    (APF.RMA.box u w).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

/-- 清除分母后证明 d ^ 2 ≤ 2 * c。 -/
theorem powLeMul_27 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (cardAux_126 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (hb0Aux : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcnAux : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤
        2 * c := by
  have inlInr : 0 < N := by linarith
  have ht0Aux : 0 ≤ 1 / N := by positivity
  have ht1Aux : 1 / N ≤ 1 := by rw [div_le_one inlInr]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have hDl : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have hMulEqSubNonneg : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have hD2Aux : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hMulEqSubNonneg hDl 2
  have ha2Aux : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ hb0Aux hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) *
      (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left ha2Aux hs
    have h2 := mul_le_mul_of_nonneg_left hb2 ht0Aux
    have h3 := mul_le_mul_of_nonneg_left hD2Aux (mul_nonneg ht0Aux hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section PlaceA
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)

theorem subLeDist_10 (y : L2F 𝔏) (n n' : v.T.toLatSys.X) : |v.b y n - v.b y n'| ≤
    radius y.negShift * dist n n' :=
  (v.intgIdL y y).2.2.1.subLeDist11 n n'

theorem distBound_93 (x Θ : L2F 𝔏) : dist (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x) ≤ radius Θ.negShift := by
  refine ((v.intgIdL _ _).1).trans_eq ?_
  rw [← negAddRevEq, dist_comm, dist4]

/-- 以 v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) 为上界。 -/
theorem matrixBound_52 (x Θ T : L2F 𝔏) :
    v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * (v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift)) ≤
      v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
  set r := radius Θ.negShift with aevalCoeff_6
  set c := v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift
  have hc : 0 ≤ c := by
    have := (v.matEqDist Θ x).1
    rw [matE] at this
    linarith
  have hT0Aux : 0 ≤ radius T.negShift := dist_nonneg
  have hsq : 0 ≤ radius T.negShift * √(2 * c) := mul_nonneg hT0Aux (Real.sqrt_nonneg _)
  have h01Aux := distBound_93 v x Θ
  have hCoeNatCast_3 := subLeDist_10 v T (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x)
  have hCoeNatCast := matLeMul T.negShift Θ.negShift
  rw [← aevalCoeff_6] at h01Aux hCoeNatCast
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h01Aux hCoeNatCast
    have h0 : dist (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x) = 0 := le_antisymm h01Aux dist_nonneg
    rw [h0, mul_zero] at hCoeNatCast_3
    rw [mul_zero] at hCoeNatCast
    have := abs_le.1 hCoeNatCast_3
    have := abs_le.1 hCoeNatCast
    linarith
  set K := v.b T (v.isUnitIffEval x) - cPair T.negShift x.negShift
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N ≤ v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
    intro N hN cardAux_126
    have inlInr : (0 : ℝ) < N := by linarith
    set p₀ := v.isUnitIffEval x
    set p₁ := v.isUnitIffEval (APF.RMA.box x Θ)
    set filterEq := v.isUnitIffEval (APF.RMA.box x ((N : ℝ≥0) • Θ))
    have hCoeNatCast_2 : (APF.RMA.box x ((N : ℝ≥0) • Θ)).negShift = (APF.RMA.box x.negShift ((N : ℝ≥0) • Θ.negShift)) := by
      rw [← negAddRevEq, L2F.eqNeSimpEq]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one inlInr]; exact hN⟩
    set m := geodesicPt p₀ filterEq (1 / N)
    have hLogEqBy_13 : dist p₁ filterEq ≤ (N - 1) * r := by
      refine ((v.intgIdL _ _).1).trans ?_
      rw [hCoeNatCast_2, ← negAddRevEq]
      refine (distBd _ _ _ _).trans ?_
      have mvPEqLam : dist Θ.negShift ((N : ℝ≥0) • Θ.negShift) = radius Θ.negShift * ((N : ℝ) - 1) := by
        have h := mulMatGe Θ.negShift 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, mvPEqLam, mul_comm]
    have hSqrtEqBy : cPair Θ.negShift x.negShift + N * r ^ 2 ≤ v.b Θ filterEq := by
      refine le_trans ?_ (v.matEqDist Θ _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, matEqPow, NNReal.coe_natCast]
    have hLtOfLeOfLtEq_2 : N * r ^ 2 - c ≤ r * dist p₀ filterEq := by
      have := abs_le.1 (subLeDist_10 v Θ filterEq p₀)
      rw [matE] at hSqrtEqBy
      rw [dist_comm]
      linarith
    have cn := distle p₀ filterEq p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine powLeMul_27 hr hc hN cardAux_126 dist_nonneg ?_ dist_nonneg hLogEqBy_13 hLtOfLeOfLtEq_2 cn
      exact h01Aux
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have mat170 := v.distZero T p₀ filterEq (1 / N) ht
    have hadmAux : cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift ≤ v.b T filterEq := by
      refine le_trans ?_ (v.matEqDist T _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, NNReal.coe_natCast]
    have hlip := abs_le.1 (subLeDist_10 v T m p₁)
    have hMulLeT : radius T.negShift * dist m p₁ ≤ radius T.negShift * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' hT0Aux
    have hMulLeMulOfNonnegLeftEq_14 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) ≤ 1 / N * v.b T filterEq :=
      mul_le_mul_of_nonneg_left hadmAux ht.1
    have e1 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) =
        cPair T.negShift x.negShift / N + cPair T.negShift Θ.negShift := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - cPair T.negShift x.negShift / N := by
      simp only [K]; ring
    rw [e1] at hMulLeMulOfNonnegLeftEq_14
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T
      (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end PlaceA

theorem submonoidAux_19 : submonoidAux := fun A q x Θ T => matrixBound_52 (A.pl q) x Θ T

end Arithmetic.E.ValMvP
end
end

/- P.M27997 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

theorem iocEq_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem iocEq_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem stepEq_31 {A : AGG} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

/-- 求出 ∫ c, χ (y.step c) 的等价表达式。 -/
theorem stepEq_58 {A : AGG} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have toExt19 : BinFm.IntStep y (R + L + a.natAbs) := hy.lam2 (by omega)
  have hrM : BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega)
  have hyI := toExt19.stepEqIoc χ h₀ h₁
  have hCircleMapEq_2 : ∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapEq_2
  have hR0Aux : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have hL0Aux : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCond_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exComputableCase.high _ hj', h₀]
    have hyS := iocEq_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocEqEq_2 := iocEq_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocEqEq := iocEq_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocEq_7 (fun i =>
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocEq_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, ite_eq_left (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [stepEq_31, ite_eq_right (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapEq_2).symm

theorem constEq_7 {A : AGG} (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c : A.M.F) = L2F.const (max (min c a) (c + -(k : ℝ))) := by
  apply L2F.ext
  funext t
  rw [Ultralimits.AMAlg.step10, L2F.constEqBot, L2F.constEqBot, L2F.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

/-- 分情况证明条件 PrimesIntegralEqCond。 -/
theorem subBoundSub : PrimesIntegralEqCond := by
  intro A d q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.subBd6 Ultralimits.AMAlg.stepCond_5
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hStepEqEq := stepEq_58 hlab a L (fun S => d.deg S) d.degEqZero d.degEqZero2
  have fEqSum := stepEq_58 hlab a L (fun S => A.grpPrimes q S n) (subEqZero5 q n)
      (subEqZero4 q hn)
  have hIocEq : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨existsRangeAtTop, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_, ?_, ?_, ?_⟩
  · simp only [ArakDeg.D]
    linarith
  · have center : dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
      have e := L2F.distEqPow3 hm y (L2F.mom1 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
    calc radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift
        ≤ dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (L2F.const (max (min (L2F.mom1 y) (a : ℝ)) (L2F.mom1 y + -((L : ℝ≥0) : ℝ)))) :=
          L2F.distBd72 hm _ _
      _ = dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (L2F.const (L2F.mom1 y) : A.M.F)) := by
              rw [constEq_7]
      _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
      _ = radius y.negShift := center
  · intro P
    apply L2F.ext
    funext c
    rw [AGG.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => poly2 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have hSumLeCardNsmulEq := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => poly2 d q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulEq
    have expand : ∑ i ∈ Finset.Ioc a (a + L), poly2 d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      simp only [poly2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.grpPrimes q (y.step c) n) =
        Real.log q * (∫ c, A.grpPrimes q ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [logAux_2, ArakDeg.D]
    rw [stepE5 q existsRangeAtTop.1 hn, stepE5 q hfin.1 hn]
    linarith

end Arithmetic.E.ValMvP
end
end

/- P.M80397 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

/-- 以 PadicPure.rangeA2 E ℓ 为上界。 -/
theorem factorizationBound_2 (h5 : matrixLeSubmod) {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k) {s : ℤ}
    {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
      ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PadicPure.rangeA2 E ℓ := by
  set f : ℤ → ℝ := fun a => AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ)
      ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h0] at h
  have hI1 : BinFm.IntStep (E.rHBd ((s : ℚ), 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h1] at h
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0,         e1, CSys.subA]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        push Not at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0, AGG.subEqBot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hvAux : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
    intro j _
    have complexAux_9 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [hvAux] at complexAux_9
    have hNeA : A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) ≠ ⊤ :=
      AGG.matNe ℓ (d.summable _ _ (AGG.finA E.toData E.fin (j + 1)))
    simp only [hf, AddNeTopLeAdd.relOver5, AGG.toRealE]
    push_cast
    exact ENNReal.toReal_mono hNeA complexAux_9
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) :=
        Finset.sum_le_sum hinAux
    _ = PadicPure.rangeA2 E ℓ := rfl

/-- 逐步推得条件 ArithCond_153。 -/
theorem boundCondLogRel : ArithCond_153 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => BdH.logRel A u G ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubmod d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
              ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, BdH.logRel, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * PadicPure.rangeA2 E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (factorizationBound_2 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, PadicPure.rangeA2 E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubmod d E := h1 A d k E h0 _
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubmod d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end Arithmetic.E.ValMvP
end
end

/- P.M95293 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

variable {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k)

/-- 借助整数运算证明和式的归属条件。 -/
theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

/-- 用线性估计证明对数的比较关系。 -/
theorem logLeDeg_2 (h₀ : E.saMvP (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.sections e) - d.deg (E.sections (e + 1)) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEnt (2 * e + 2) := by
  have word := finA E.toData E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) ≤
      A.globalDefect (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) :=
    (summGtLog (d.summable (PadicPure.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have im : ratIm (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e) := by
    have h := IsCoprimeInt.evalNeEqStep (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := PadicPure.intLeAdd d (word (e + 1))
  have h₂ := PadicPure.degBd5 d (word e)
  have h₄ : lamBinEnt (e + 1 + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  have h₅ : lamBinEnt (2 * e + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  rw [ArakDeg.intDefect, PadicPure.addEqEvalNe2 E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith

/-- 用多项式估计证明条件 MvPolyAlgNumbers。 -/
theorem wordFin : MvPolyAlgNumbers := by
  intro A d k E h₀ s
  have word := finA E.toData E.fin
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have lab : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := IsCoprimeInt.oneInfty (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.ioc2 (CharZeroInj.triv A) (imSubset E.toData E.fin (0, 1)) lab
  simp only [d.trivE, d.trivEqDeg] at hD
  have lhs : ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.sumR), ∑ ℓ ∈ s,
          A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ := by
    simp only [PadicPure.rangeA2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valNonneg4 (E.fin v)
  unfold inrEqSubmod
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : d.D (E.rHBd (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR),
        ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
          (d.deg (E.sections e) - d.deg (E.sections (e + 1))) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEnt (4 * E.sumR) := fun e he => by
      have step := logLeDeg_2 d E h₀ s e
      have powLeAdd : lamBinEnt (2 * e + 2) ≤ lamBinEnt (4 * E.sumR) :=
          monotone4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (d.deg (E.sections e) - d.deg (E.sections (e + 1))) =
        d.deg (E.sections 0) - d.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) =
        -d.D (E.rHBd (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := RedEmptyLeft.logLeDeg E d hR (e := 2 * E.sumR) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
    have top := d.nonpos _ (word 0)
    have powLeAdd := PadicPure.logBd9 hR (PadicPure.oneBd4 E hR)
    linarith

end Arithmetic.E.ValMvP
end
end

/- P.M28645 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

/-- 求出 (A.pl q).b (L2F.ofLatEl T) n 的等价表达式。 -/
theorem stepIocEq_2 {A : AGG} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).intE n = 0) :
    (A.pl q).b (L2F.ofLatEl T) n = A.grpPrimes q T n := by
  have e : (fun a => A.grpPrimes q ((L2F.ofLatEl T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.grpPrimes q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, subEqZero4 q hn, Set.indicator_of_notMem fun h : a ∈ Set.Ioc (0 : ℝ) 1 => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, subEqZero5 q n, Set.indicator_of_notMem fun h : a ∈ Set.Ioc (0 : ℝ) 1 => h.2.not_gt h₁]
  have fin : (Set.range (L2F.ofLatEl T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [L2F.stepEqTop T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [L2F.stepEqS T h₀ h₁]
    · simp [L2F.stepEqBot3 T h₁]
  rw [stepE5 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

theorem boundedDegreeMvPoly_7 {A : AGG} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h

/-- 逐步推得条件 T2A。 -/
theorem hnLog : T2A := by
  intro A d q n n' hn hn'
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := CSys.ClCmp.distUnit (T := (A.pl q).T) (A.isPurerank q T).1 n n'
    simp only [poly2, grpPrimes]
    rw [show d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.limTop2 (A.realize q T) n.pt.1 - (A.pl q).T.limTop2
            (A.realize q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL y 0).2.2.2.2 n n' hn hn'
    rw [boundedDegreeMvPoly_7, boundedDegreeMvPoly_7, sub_zero, sub_zero, L2F.valEqZero42] at h
    simp only [logAux_2]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by
          ring, abs_neg, abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.pl q).intEqZero
    rw [(A.pl q).valEqZero16, (A.pl q).valEqZero16, sub_zero, sub_zero, stepIocEq_2 q S hn,
        stepIocEq_2 q T hn] at h
    have hc : dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
      refine (L2F.distBd2 (A.pl q).totalRank_eq_one _ _).trans_eq ?_
      rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.valNonneg4 hy
    have h₂ := (le_abs_self _).trans ((A.pl q).distBd13 y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ diffExp
    simp only [logAux_2]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).matEqDist y w).1 diffExp
    simp only [logAux_2]
    linarith

/-- 用线性估计证明条件 SpanAct。 -/
theorem logLogNatCastNonneg_2 : SpanAct := by
  intro A d q n hn
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR xEqZero sr8 hy hz => ?_⟩
  · have hD := d.natAbsEqMul2 c 0 (L2F.ofLatEl T)
    have hb := (A.pl q).natAbsEqMul c 0 (L2F.ofLatEl T) n
    rw [L2F.natAbsEqX] at hD hb
    simp only [logAux_2, poly2, hD, hb, d.degE, stepIocEq_2 q T hn]
    ring
  · have hy' : StepLog y 1 R := suppMonomialIff.2 hy
    have hz' : StepLog z 1 R := suppMonomialIff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) xEqZero sr8 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.scalarBd3 one_pos xEqZero sr8 hy' hz' q n hn) diffExp
    have part := (d.summGtLog2 one_pos xEqZero sr8 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [ArakDeg.primesLog] at box
    simp only [mul_add, mul_sub] at col
    simp only [logAux_2]
    linarith

end Arithmetic.E.ValMvP
end
end

/- P.M94310 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)

theorem eNNRealToRealMonoLe_3 {A : AGG} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : AddNeTopLeAdd.relOver5 ℓ φ U U' ≤ AddNeTopLeAdd.relOver5 ℓ φ' U U' :=
  ENNReal.toReal_mono (AddNeTopLeAdd.relNe4 (A.isPurerank ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.relBd _ (StrictSupLeSupRight.shiftMonotoneLe h _))

theorem qNotMem {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ valEqZero7 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem logBound_430 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.StepGen U)
    (hU' : A.StepGen U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤ boundCondPrimesLog A q U U' := by
  have h : Real.log q * A.locJoinDefect q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold boundCondPrimesLog BdH.primesLog_3
  linarith

theorem logBound_231 {A : AGG} (d : ArakDeg A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.StepGen U) (hU' : A.StepGen U') :
    Real.log m * φ * rel U U' - BdH.logRel A m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m,
        Real.log ℓ * A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', BdH.SumSubtypeOfMemLogNatEqSumTheory.logEq_13]
  simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
    AddNeTopLeAdd.relLeAdd ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU'

/-- 逐步推得条件 PrimesSubCond。 -/
theorem hUUnfold : PrimesSubCond := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold BdH.logRel
    exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ => eNNRealToRealMonoLe_3 ℓ (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := logBound_430 d q hU hU' (qNotMem hq)
    have hsup : BdH.logRel A m φ (U ⊔ U') V ≤
        BdH.logRel A m φ U V + BdH.logRel A m φ U' V + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd76 ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    have hinf : BdH.logRel A m φ V (U ⊓ U') ≤
        BdH.logRel A m φ V U + BdH.logRel A m φ V U' + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd75 ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
    have hq' : q ∉ Finset.univ.biUnion fun f => valEqZero7 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => qNotMem (hq f)
    refine (Finset.sum_le_sum fun f _ => logBound_231 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjointSpan]
    exact logBound_430 d q hU hU' hq'

end Arithmetic.E.ValMvP
end
end

/- P.M93672 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub APF.CSys

/-- 逐步推得条件 ArithCond_191。 -/
theorem hsSub_2 : ArithCond_191 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Z := T.subA ((G : ℝ) * padicValInt ℓ u)
      (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))
  have e0 : ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) := by
    have q : atTopElim ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [atTopElim]
    have := IsCoprimeInt.evalNeEqStep E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPurerank ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
            (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sId hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2F.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneA _ hC.1 hSSIdMem).2 hC.2.1).trans (subNonnegLe ?_ hSSIdMem)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Z := by
    have split := IsCoprimeInt.adjugateEqOne (g := !![1, -s; 0, 1])
        (by simp [Matrix.det_fin_two]) (j + 1)
    refine (monoE _ ((A.realize ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [grpOver3 ℓ split, SMS.Sub.hIdL, PadicPure.ev, mat38]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← PadicPure.ev, grpEqUniv]
    refine PadicPure.univLeZ _ _ fun i => ?_
    rw [PadicPure.dep2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicPure.padicInt2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Z
      ≤ T.rel (A.realize ℓ (ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))))
          ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        T.rel ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MSys.relBd2 _ _ _ _
    _ = A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl

end Arithmetic.E.ValMvP
end
end

/- P.M56371 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

theorem boxNegShiftEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

theorem mulLePow_26 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

/-- 用多项式估计证明条件 idealMvPowerSeries_3。 -/
theorem submodHN_3 : idealMvPowerSeries_3 := by
  intro A d q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).intE ((A.pl q).isUnitIffEval (m • w)) = 0 := ((A.pl q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) :=
    (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarBd3 one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.pl q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBd13 (APF.RMA.box ((N : ℝ≥0) • w) Θ) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, boxNegShiftEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift)
      (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold contEqFderiv
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end Arithmetic.E.ValMvP
end
end

/- P.M08191 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

section appAux_7
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ)

theorem appEq_56 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  simp only [SMS.Sub.nId]
  have hp : T.scale (-φ) S ∈ T.C Unit := T.scaleC _ _ hS
  have hi : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degLeN g hn hp]
  unfold CSys.comapNe
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem supEqApp {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.numEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end appAux_7

theorem grpOverMembership_4 (A : AGG) (q : Nat.Primes) (S : A.M.Sub Unit) : A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPurerank q S).1.1

theorem unfoldAppEqEq_2 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q) (S : A.M.Sub Unit) :
    A.grpPrimes q (cardPos2 A g S) (g • n) = A.grpPrimes q S n := by
  unfold AGG.grpPrimes cardPos2
  rw [← A.localAct_realize q g Unit S]
  exact appEq_56 (A.localAct q) g (grpOverMembership_4 A q S) ((A.pl q).T.L_le_C Unit n.pt.2)

theorem scalarColumnImageEq_13 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (y z : A.M.F) :
    A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z := by
  unfold AGG.scalarIm
  apply congrArg (fun f : ℝ → ℝ => ∫ c, f c)
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGsGeo.sgAbsEq2]
  simp only [GsGeo.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c - a))) fun a =>
      grpOverMembership_4 A q _
  rw [h.1, (A.localAct q).rel g _ (grpOverMembership_4 A q _) _ h.2]

theorem unfoldAct : PolydiscPointCounting := by
  intro A d q g n
  refine ⟨fun S => unfoldAppEqEq_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      scalarColumnImageEq_13 A q g y z⟩
  · unfold poly2
    rw [unfoldAppEqEq_2, cardPos2, d.act g S hS]
  · unfold logAux_2
    rw [d.actAbsEq g hy, (A.placeEq q g y y n).2]

end Arithmetic.E.ValMvP
end
end

/- P.M63555 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub

/-- 利用外延性证明条件 C2Impl。 -/
theorem matrixDet_16 : C2Impl := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := matZ ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matZ, Matrix.det_fin_two]
  have pt : oneMat g = ((s : ℚ), 1) := by simp [hg, matZ, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  rw [ratIm, IsCoprimeInt.castRHEq2, ← hg]
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map
      (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Arithmetic.E.ValMvP
end
end

/- P.M71543 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

theorem appEq_62 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.subA φ (a.app g S) = a.app g (T.subA φ S) := by
  unfold CSys.subA
  rw [a.sup g _ hS _ (T.scaleC _ _ CSys.hSSIdMem), a.app8]

theorem cardPosEq_3 (A : AGG) (ℓ : Nat.Primes) (g : renamingGroup MAI) (φ : ℝ) (U U' : A.M.Sub Unit) :
    AddNeTopLeAdd.relOver5 ℓ φ (cardPos2 A g U) (cardPos2 A g U') = AddNeTopLeAdd.relOver5 ℓ φ U U' := by
  have hU : A.realize ℓ U ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U).1.1
  have hU' : A.realize ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U').1.1
  have hW : (A.pl ℓ).T.subA φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold CSys.subA
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scaleC _ _ CSys.hSSIdMem)
  unfold AddNeTopLeAdd.relOver5 cardPos2
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', appEq_62 (A.localAct ℓ) g φ hU',
    (A.localAct ℓ).rel g _ hU _ hW]

theorem unfoldBoundCond : SgEquivSubH := by
  intro A g m φ U U'
  unfold BdH.logRel
  exact Finset.sum_congr rfl fun ℓ _ => by rw [cardPosEq_3]

end Arithmetic.E.ValMvP
end
end

/- P.M10183 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA

theorem valueNonneg_120 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.StepGen S)
    (hT : A.StepGen T) : 0 ≤ boundCondPrimesLog A q S T := by
  have h : Real.log q * A.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ S T := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold boundCondPrimesLog BdH.primesLog_3
  linarith

theorem valueNonnegDegBound : SiegelSetBounds := by
  intro A d q n S T hS hT
  refine ⟨valueNonneg_120 d q hS hT, ?_⟩
  have hdegAux := d.degBd hS hT
  have hb := AGG.addBd86 q d hS hT n
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb diffExp
  simp only [Fintype.card_unit, Nat.cast_one] at hdegAux
  unfold poly2 boundCondPrimesLog BdH.primesLog_3
  linarith [hb', hdegAux]

end Arithmetic.E.ValMvP
end
end

/- P.M42999 -/
section
namespace Arithmetic.E.ValMvP

theorem bGt : PostCarrier :=
  postCarrier_2 wordFin matrixDet_16 hsSub_2 boundCondLogRel
      unfoldAct
    hnLog logLogNatCastNonneg_2 valueNonnegDegBound subBoundSub hUUnfold unfoldBoundCond
        submonoidAux_19
    submodHN_3

end Arithmetic.E.ValMvP
end

/- P.M69616 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF RMA NumberField Module modularCard

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* WittVectorSubfieldCarrier P

def Pair.rkBd {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* AlgClosZMod π.1 :=
  WittVector.constantCoeff.comp π.2

def NumFieldPrimesCond : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P), finrank ℚ F ≤
      s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def IsFrobeniusRankInvariant (A : AGG) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgClosZMod P)) (S : A.M.Sub ι),
    FMS.rank (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      FMS.rank (M := (A.res P).M) ((A.red P S).map t)

def DegCond : Prop := Nonempty AGG → ∃ A : AGG, IsFrobeniusRankInvariant A

abbrev mvPolyFractionRing {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F :=
  t.map (algebraMap (𝓞 F) F)

/-- 将 pl、B_pl_eq_univ 等组织成一组数据。 -/
structure NumFieldPrimesPlaceDegData (A : AGG) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends GsGeo 𝔽 where
  pl : Nat.Primes → GeoPlace (M.Sub Unit)
  B_pl_eq_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  normLeN : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SMS.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.scale (padicValInt ℓ q) S
  grpOver : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSMS.Sub ι
  realize_eq_pl : ∀ ℓ S, grpOver ℓ S = (pl ℓ).realize S
  isPurerank : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.IsPure (grpOver ℓ S) ∧ (pl ℓ).T.locRank (grpOver ℓ S) =
      FMS.rank S
  realize_directSum : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    grpOver ℓ (S.directSum S' : M.Sub (ι ⊕ κ)) = (grpOver ℓ S).directSum (grpOver ℓ S')
  grpOverE : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    grpOver ℓ (S ⊓ S'.comap (matZ 𝔽 t)) = grpOver ℓ S ⊓ (grpOver ℓ S').comap t
  localAct : ∀ ℓ, (pl ℓ).T.Action (renamingGroup MAI)
  localAct_realize : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (localAct ℓ).app g (grpOver ℓ S) =
      grpOver ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toSMS.Sub ι →
      (pl ℓ).T.toSMS.Sub κ
  matrixAux_101 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (matZ (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽))
      (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') =
      op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤
      op ℓ t S ⊔ op ℓ t' S
  matrixSub_2 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (grpOver ℓ S) ≤ grpOver ℓ (S.map (mvPolyFractionRing t))
  hADistinct : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (grpOver ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FMS.rank S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  finrankBoundPolynomialIdentity : ∀ π {ι} [Fintype ι] (S : M.Sub ι), FMS.rank (M := (A.res π.1).M) (red π S) = FMS.rank S
  polynomialIdentityEqFinrankBound : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) =
      ((A.res π.1).act.hom g).app ι (red π S)
  poly3 : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.directSum S' : M.Sub (ι ⊕ κ)) = (red π S).directSum (red π S')
  pairMatrix : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.rkBd) ≤ red π (S.map (mvPolyFractionRing t))
  polyIdBd : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) {ι κ} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (matZ 𝔽 t))) ((red ⟨P, τ⟩ S).map (matZ _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (grpOver P (S.map (matZ 𝔽 t))) ((grpOver P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  hEqAux_11 : ∀ U, FMS.rank (ext U) = FMS.rank U
  ext_top : ext ⊤ = ⊤
  hMap_44 : ∀ U, A.StepGen U → toGsGeo.StepGen (ext U)
  hRedEq : ∀ π U, red π (ext U) = A.red π.1 U

namespace NumFieldPrimesPlaceDegData
variable {A : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A F) {ι κ : Type}
  [Fintype ι] [Fintype κ]
def localReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.grpOver ℓ (S.map (matZ F t))) ((B.grpOver ℓ S).map t)
def globalReal (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.localReal ℓ t S
def rankLeMinpoly (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * (B.localReal ℓ t S).toReal
theorem redEqTop2 (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  CRL.aEqTop (L := (A.res π.1).M.Sub Unit)
      (((B.finrankBoundPolynomialIdentity π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def reduceFil (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  L2F.mapRank (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.finrankBoundPolynomialIdentity π) (B.redEqTop2 π) y
def derivationAux_8 (y : A.M.F) : B.M.F := L2F.mapRank (L' := B.M.Sub Unit) B.ext B.hEqAux_11 B.ext_top y
def IsFinGenerated (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toGsGeo.StepGen (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toLatSys.X
instance (ℓ : Nat.Primes) : MulAction (renamingGroup MAI) (B.X ℓ) := (B.localAct ℓ).mulAct
instance (ℓ : Nat.Primes) : IsIsometricSMul (renamingGroup MAI) (B.X ℓ) := ⟨(B.localAct ℓ).iso3⟩
def locJoinDefect (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ :=
  ((B.pl ℓ).T.rel (B.grpOver ℓ (S ⊔ S')) (B.grpOver ℓ S ⊔ B.grpOver ℓ S')).toReal
def withZeroMultiplicative (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.locJoinDefect ℓ S S'
def boundCondPrimesLog (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.withZeroMultiplicative S S' - Real.log q * B.locJoinDefect q S S'
def scalarIm (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.grpOver ℓ ((APF.RMA.box y z).step c))
    (s.sup fun a => B.grpOver ℓ (y.step a ⊓ z.step (c - a)))).toReal
def grpPrimes (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.limTop2 (B.grpOver ℓ S) n.pt.1
def relReal2 (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
      (B.pl ℓ).T.o)).toReal
open Classical in
def indepCondNorm (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.relReal2 ℓ a U U'
def matrixSupportMonom (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).isUnitIffEval x) - cPair x.negShift z.negShift
structure SuppDeg (k : ℕ) extends BinFm.Data B.M k where
  exIsFac : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = matZ F (exIsFac v)
  one : ∀ v, (exIsFac v).det = 1
  fin : ∀ v, B.IsFinGenerated (z v)
  H : ℕ
  bound : ∀ v, maxAbs (exIsFac v) ≤ H
def SuppDeg.ResH {B : NumFieldPrimesPlaceDegData A F} {k} (E : B.SuppDeg k) (π : Pair F)
    (E' : BinFm.Data (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = matZ _ (E.exIsFac v)) ∧ (∀ v, E'.z v = B.reduceFil π (E.z v)) ∧ E'.R = E.R
end NumFieldPrimesPlaceDegData

def normFinrankPadicValInt {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  logNorm a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def logFinrank_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  9 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F

/-- 将 deg、summable 等组织成一组数据。 -/
structure NumFieldDegSubDegData {A : AGG} (d : ArakDeg A) {F : Type} [Field F] [NumberField F]
    (B : NumFieldPrimesPlaceDegData A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.StepGen S →
      B.globalReal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.StepGen S → deg S ≤ 0
  dirSubmodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.StepGen S → B.StepGen S' →
    deg (S.directSum S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.StepGen S →
    deg (S.map (reindexMat F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.StepGen S → deg ((B.act.hom g).app ι S) = deg S
  evalNe : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.StepGen S →
          Function.Injective g.mulVec →
    deg S + B.rankLeMinpoly g S - FMS.rank S * Real.log (maxAbs g) - logCost g ≤
        deg (S.map (matZ F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.StepGen S →
    deg S + B.rankLeMinpoly (projLeftMat ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.comap (matZ F (inclRightMat ι κ)) : B.M.Sub κ) + deg
          (S.map (matZ F (projLeftMat ι κ)) : B.M.Sub ι)
  matrixSub_7 : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.StepGen S →
      Function.Injective g.mulVec →
    (∀ k i, varLocalHeight (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤
        deg (S.map (mvPolyFractionRing g) : B.M.Sub ι)
  hDegEq : ∀ U, A.StepGen U → deg (B.ext U) = d.deg U

end Arithmetic.AllDegreesForm
end
end

/- P.M50986 -/
section
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF RMA CAT0 NumberField APF.Ultralimits

structure SmMask where
  F : Type
  [detEq_2 : Field F]
  [exNumRk : NumberField F]
  A₀ : AGG
  d₀ : ArakDeg A₀
  B : NumFieldPrimesPlaceDegData A₀ F
  dg : NumFieldDegSubDegData d₀ B
private abbrev fieldProjectionType50986 {T : Sort*} (_ : T) := T
instance fieldProjection50986Aux1Part0 : fieldProjectionType50986 @SmMask.detEq_2 := @SmMask.detEq_2
instance fieldProjection50986Aux1Part1 : fieldProjectionType50986 @SmMask.exNumRk := @SmMask.exNumRk

namespace SmMask
variable (A : SmMask)
abbrev toGsGeo : GsGeo A.F := A.B.toGsGeo
abbrev M : FMS.{0} A.F := A.B.toGsGeo.M
abbrev arActA := A.B.toGsGeo.act
abbrev psIdl : Type := 𝓞 A.F
abbrev PrA : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev rkBd (P : A.PrA) := A.A₀.res P.1
abbrev polyE (P : A.PrA) : A.M.Sub Unit →o (A.rkBd P).M.Sub Unit := A.B.red P
abbrev reduceFil (P : A.PrA) (y : A.M.F) : (A.rkBd P).M.F := A.B.reduceFil P y
abbrev natNeEval2 (q : Nat.Primes) : GeoPlace (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev SubBotBotCases (S : A.M.Sub Unit) : Prop := A.B.toGsGeo.StepGen S
def IsFinGenerated (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.SubBotBotCases (y.step a)
abbrev cardPos2 (g : sgEquiv) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.arActA.hom g).app Unit T
def idlEqP (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.idlEqP (y.step a)
def poly2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.idlEqP T + Real.log q * A.B.grpPrimes q T n
def logAux_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.natNeEval2 q).b y n

theorem eNNRealLeMetric : A.M.mass = 1 := A.B.mass
theorem one_le_dim : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem finrankBoundPolynomialIdentity (P : A.PrA) (S : A.M.Sub Unit) : FMS.rank (M := (A.rkBd P).M) (A.polyE P S) = FMS.rank S :=
  A.B.finrankBoundPolynomialIdentity P S
theorem redEqTop2 (P : A.PrA) : A.polyE P ⊤ = ⊤ := A.B.redEqTop2 P
theorem polynomialIdentityEqFinrankBound (P : A.PrA) (g : sgEquiv) (S : A.M.Sub Unit) : A.polyE P (A.cardPos2 g S) =
    ((A.rkBd P).act.hom g).app Unit (A.polyE P S) :=
  A.B.polynomialIdentityEqFinrankBound P g Unit S
theorem degEqZero2 : A.idlEqP ⊤ = 0 := by
  rw [idlEqP, ← A.B.ext_top, A.dg.hDegEq _ AGG.sub24, A.d₀.degEqZero2]
theorem degEqZero : A.idlEqP ⊥ = 0 := by
  rw [idlEqP, ← L2F.bot2 (L' := A.M.Sub Unit) A.B.ext A.B.hEqAux_11,
      A.dg.hDegEq _ AGG.sub21, A.d₀.degEqZero]
theorem sMonNonpos {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.idlEqP S ≤ 0 := A.dg.nonpos S h
theorem cardPosEq (g : sgEquiv) {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.idlEqP (A.cardPos2 g S) = A.idlEqP S :=
  A.dg.act g S h
theorem intE3 (ℓ) (g : sgEquiv) (n : A.X ℓ) :
    (A.natNeEval2 ℓ).intE (g • n) = (A.natNeEval2 ℓ).intE n ∧ g • (L2Pt.o : A.X ℓ) = L2Pt.o :=
  ⟨(A.B.localAct ℓ).intE g n.pt.2, (A.B.localAct ℓ).baseActEq g⟩
private theorem hyRangeEq (ℓ) (g : sgEquiv) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.natNeEval2 ℓ).realizeFiltration (A.toGsGeo.actFil g y) = (A.B.localAct ℓ).shiftBdSubty g ((A.natNeEval2 ℓ).realizeFiltration y) := by
  have hy' : (Set.range (A.toGsGeo.actFil g y).step).Finite :=
    (hy.image ((A.arActA.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.natNeEval2 ℓ).realize S ∈ (A.natNeEval2 ℓ).T.C Unit := fun S => ((A.natNeEval2 ℓ).pure S).1
  refine L2Pt.ext (Subtype.ext ((A.B.localAct ℓ).app16 g
      (fun β => (A.natNeEval2 ℓ).T.scaleC _ _ (hC _))
    ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration y).pt.2) ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2)
        ((A.natNeEval2 ℓ).isLUB_realizeFilt y hy) ?_))
  simp only [(A.B.localAct ℓ).scale g _ _ (hC _)]
  simpa only [← A.B.realize_eq_pl, A.B.localAct_realize, GsGeo.stepEqAct] using (A.natNeEval2 ℓ).isLUB_realizeFilt _ hy'
theorem placeEq (ℓ) (g : sgEquiv) (y z : A.M.F) (n : A.X ℓ) :
    (A.natNeEval2 ℓ).isUnitIffEval (A.toGsGeo.actFil g y) = g • (A.natNeEval2 ℓ).isUnitIffEval y ∧
    (A.natNeEval2 ℓ).b (A.toGsGeo.actFil g z) (g • n) = (A.natNeEval2 ℓ).b z n := by
  have key := (A.natNeEval2 ℓ).contPlaceEq _ ((A.B.localAct ℓ).iso3 g) (A.toGsGeo.actFil g)
    (A.toGsGeo.isoAux2 g).continuous (A.toGsGeo.sgAbsEq g)
    (fun y => by rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3])
    fun _ hy => A.hyRangeEq ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem sub21 : A.SubBotBotCases ⊥ := SMS.GeneratedBy.bot Unit
theorem sub24 : A.SubBotBotCases ⊤ := SMS.GeneratedBy.top Unit
theorem smsInf {S S' : A.M.Sub Unit} (h : A.SubBotBotCases S) (h' : A.SubBotBotCases S') : A.SubBotBotCases (S ⊓ S') :=
  SMS.GeneratedBy.inf h h'
theorem smsSup {S S' : A.M.Sub Unit} (h : A.SubBotBotCases S) (h' : A.SubBotBotCases S') : A.SubBotBotCases (S ⊔ S') :=
  SMS.GeneratedBy.sup h h'
theorem actApp (g : sgEquiv) {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.SubBotBotCases (A.cardPos2 g S) := h.arActA g
variable {y z : A.M.F} {δ : ℝ}
theorem IsFinGenerated.totalEqC {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.SubBotBotCases S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFinGenerated y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ sub24, e ▸ sub21, hs _ e]
theorem IsFinGenerated.subBd6 (hz : A.IsFinGenerated z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b =
    y.step a) :
    A.IsFinGenerated y :=
  IsFinGenerated.totalEqC hz.1 (Set.forall_mem_range.2 hz.2) h
theorem IsFinGenerated.aevalIff : A.IsFinGenerated 0 :=
  IsFinGenerated.totalEqC Set.finite_empty (by simp) fun a => by rw [L2F.stepEqBot]; split_ifs <;> simp
theorem IsFinGenerated.adjTop {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.IsFinGenerated (L2F.ofLatEl S) :=
  IsFinGenerated.totalEqC (Set.finite_singleton S) (by simpa using h) fun a => by
    rw [L2F.stepEqBot2]; split_ifs <;> simp
theorem IsFinGenerated.smul (h : A.IsFinGenerated y) (ξ : ℝ≥0) : A.IsFinGenerated (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul']; exact IsFinGenerated.aevalIff
  · exact h.subBd6 fun a => .inr (.inr ⟨_, (L2F.stepBd hξ y a).symm⟩)
theorem IsFinGenerated.natAbsA (h : A.IsFinGenerated y) (c : ℝ) : A.IsFinGenerated (y.shift c) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFinGenerated.inlLeDist (h : A.IsFinGenerated y) (a : ℝ≥0) : A.IsFinGenerated (y.truncate a) :=
  h.subBd6 fun b => by rw [L2F.stepE]; split_ifs <;> simp
theorem IsFinGenerated.inlBd (h : A.IsFinGenerated y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFinGenerated (y.discretize δ θ hδ) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFinGenerated.valStrictBd (h : A.IsFinGenerated y) (g : sgEquiv) : A.IsFinGenerated (A.toGsGeo.actFil g y) :=
  ⟨(h.1.image ((A.arActA.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => actApp g (h.2 a)⟩
theorem IsFinGenerated.box (h : A.IsFinGenerated y) (h' : A.IsFinGenerated z) : A.IsFinGenerated (APF.RMA.box y z) :=
  ⟨L2F.rangeStep4 h.1 h'.1, L2F.stepMem (𝒟 := {S | A.SubBotBotCases S})
      (fun _ => FMS.smsSSup)
    (fun _ => FMS.smsSInf) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.PrA)
theorem resEqRed (y : A.M.F) (a : ℝ) : (A.reduceFil P y).step a = A.polyE P (y.step a) := rfl
theorem resE (ξ : ℝ≥0) (y : A.M.F) : A.reduceFil P (ξ • y) = ξ • A.reduceFil P y :=
  L2F.lipschitzOneEq _ _ _ ξ y
theorem res9 (y : A.M.F) (c : ℝ) : A.reduceFil P (y.shift c) = (A.reduceFil P y).shift c := rfl
theorem res10 (y : A.M.F) (a : ℝ≥0) : A.reduceFil P (y.truncate a) = (A.reduceFil P y).truncate a :=
  L2F.stepIteEq2 _ _ _ a y
theorem res5 (g : sgEquiv) (y : A.M.F) : A.reduceFil P (A.toGsGeo.actFil g y) =
    (A.rkBd P).actFil g (A.reduceFil P y) :=
  L2F.ext (funext fun a => A.polynomialIdentityEqFinrankBound P g (y.step a))
theorem resEqRed2 (S : A.M.Sub Unit) : A.reduceFil P (L2F.ofLatEl S) = L2F.ofLatEl (A.polyE P S) :=
  L2F.stepIteEq _ _ _ S
theorem resE2 (y : A.M.F) : (A.reduceFil P y).mom1 = y.mom1 := L2F.msSndEq _ _ _ y
theorem res3 (y : A.M.F) : radius (A.reduceFil P y) = radius y := (L2F.mat18 _ _ _ y y).2
theorem distBd3 : LipschitzWith 1 (A.reduceFil P) := L2F.lipschitzWithA _ (A.finrankBoundPolynomialIdentity P) (A.redEqTop2 P)
theorem matBd4 (y z : A.M.F) : cPair y z ≤ cPair (A.reduceFil P y) (A.reduceFil P z) :=
  (L2F.mat18 _ _ _ y z).1
theorem suppRes {y : A.M.F} {R : ℕ} (h : BinFm.IntStep y R) : BinFm.IntStep (A.reduceFil P y) R :=
  ⟨fun a => congrArg (A.polyE P) (h.1 a), (congrArg (A.polyE P) h.2.1).trans (A.redEqTop2 P),
    (congrArg (A.polyE P) h.2.2).trans (L2F.bot2 _ (A.finrankBoundPolynomialIdentity P))⟩

theorem resEq_27 (y : A.A₀.M.F) : A.reduceFil P (A.B.derivationAux_8 y) = A.A₀.reduceFil P.1 y :=
  L2F.ext (funext fun _ => A.B.hRedEq P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem intgGtDeg (h : A.IsFinGenerated y) : Integrable fun a => A.idlEqP (y.step a) :=
  L2F.intgGtStep3 h.1 A.idlEqP A.degEqZero A.degEqZero2
theorem valNonneg4 (h : A.IsFinGenerated y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem depEqOne : A.D 0 = 0 := by
  simp only [D, L2F.stepEqBot, apply_ite A.idlEqP, A.degEqZero2, A.degEqZero, ite_self, integral_zero,
      neg_zero]
theorem degE {S : A.M.Sub Unit} : A.D (L2F.ofLatEl S) = -A.idlEqP S := by
  have e : (fun a => A.idlEqP ((L2F.ofLatEl S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.idlEqP S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop S h₀, A.degEqZero2, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 S h₁, A.degEqZero, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem actAbsEq (g : sgEquiv) (h : A.IsFinGenerated y) : A.D (A.toGsGeo.actFil g y) = A.D y := by
  simp only [D, idlEqP, GsGeo.stepEqAct, A.dg.act g _ (h.2 _)]
theorem natAbsEqMul2 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).shift c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).shift c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.idlEqP ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', A.depEqOne, NNReal.coe_zero, zero_mul]
  · simp only [D, L2F.stepBd hξ]
    rw [Measure.integral_comp_div fun a => A.idlEqP (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem mul24 (h : A.IsFinGenerated y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.discretize δ θ hδ) ≤
    A.D y := by
  simpa only [D, integral_neg] using L2F.inlBdLeStep h.1 hδ (fun S => -A.idlEqP S)
      (by rw [A.degEqZero, neg_zero])
    (by rw [A.degEqZero2, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem negLeNegMonoLe (h : A.IsFinGenerated y) (a : ℝ≥0) : A.D (y.truncate a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.intgGtDeg h) (A.intgGtDeg (h.inlLeDist a)) fun b => ?_)
  simp only [L2F.stepE]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero2.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero.symm
theorem natAbs5 (y : A.M.F) (c : ℝ) : A.D (y.shift c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.idlEqP (y.step a)) c)
theorem suppLeDist (xEqZero : A.IsFinGenerated y) {r : ℝ} (hy : y.LowS r) (t : ℝ≥0) :
    ∃ y', A.IsFinGenerated y' ∧ BinFm.IntStep y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧
        dist y' (t • y) ≤ 2 := by
  have mass : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  obtain ⟨θ, hθ, hD⟩ := A.mul24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBd θ one_pos).natAbsA _,
    TransIsLtOne.inlOnePos (hy.smul t) hθ, ?_, ?_⟩
  · rw [natAbs5, ← A.natAbsEqMul2 t 0 y, L2F.natAbsEqX]
    exact hD
  · have shift := L2F.dist14 mass ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2F.distLeMul (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos)
        (t • y), hθ.2]
end Height
end SmMask

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M31223 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

def funcGtCardEq {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R :=
        Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def matrixAux_109 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) :
    Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure ClosedSubMatrixActData (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) =
      (e ι S).map (matrixAux_109 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.comap t) =
      (e κ S).comap (matrixAux_109 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  rkEqSm : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.scale t S) = T.scale t (e ι S)

def ClosedCond_3 : Prop := ∀ (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : CSys, Nonempty (ClosedSubMatrixActData T T' n)

def ClosedSubgroupEquivCond : Prop := ∀ (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MAI)), ∃ a' : T'.Action (renamingGroup MAI), ∀ g ι [Fintype ι] (S : T'.Sub ι),
      h.e ι (a'.app g S) = a.app g (h.e ι S)

structure BasisBddLatticeHomSubActData {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ)
    (N : FMS.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  logAbs : ∀ {ι} [Fintype ι] (S : N.Sub ι), FMS.rank (e ι S) = Fintype.card n * FMS.rank S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) =
      (e ι S).map (funcGtCardEq b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.comap t) =
      (e κ S).comap (funcGtCardEq b t)
  gEqInl : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def BasisCond : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽)
  (M : FMS.{0} ℚ), ∃ N : FMS.{0} 𝔽, Nonempty (BasisBddLatticeHomSubActData b M N)

structure NumFieldBasisFinrankActData (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : GsGeo 𝔽
  st : BasisBddLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  zEqW : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = SMS.Sub.pi fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def BasisCondNumFieldCond : Prop := BasisCond →
    ∀ (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (NumFieldBasisFinrankActData A 𝔽 ω)

section BirationalData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω)

def NumFieldBasisFinrankActData.SubCond_3 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.StepGen S → A.StepGen (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.StepGen U → E.B.StepGen (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.StepGen S' ∧ RLat.rkDist S S' < ε

def NumFieldBasisFinrankActData.PrimesSubCond_9 (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.localReal ℓ (funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S)

def matrixFinrank (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (AlgClosZMod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.rkBd (ω i.2) else 0

def NumFieldBasisFinrankActData.polyE (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)

def NumFieldBasisFinrankActData.PairSubCond : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  FMS.rank (M := (A.res π.1).M) (E.polyE π S) = FMS.rank S

def NumFieldBasisFinrankActData.PairSubCond_2 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.polyE π ((E.B.act.hom g).app ι S) =
      ((A.res π.1).act.hom g).app ι (E.polyE π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.polyE π S).map (t.map π.rkBd) ≤ E.polyE π (S.map (mvPolyFractionRing t))) ∧
  ∀ U, E.polyE π (E.ext Unit U) = A.red π.1 U

def NumFieldBasisFinrankActData.PrimesMatrixCond_9 : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.polyE ⟨P, τ⟩ (S.map (matZ 𝔽 t))) ((E.polyE ⟨P, τ⟩ S).map (matZ _ t)) ≤
      A.localReal P (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end BirationalData

def NumFieldBasisCond_5 (Q : ∀ {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω → Prop) : Prop :=
  ∀ (A : AGG) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω), Q E

def NumFieldNormFinrankCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * varLocalHeight a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * intHt q) → ∀ a, a ≠ 0 → χ a = c * logNorm a

def NumFieldPrimesCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def NumFieldPrimesCond_3 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, Pair.rkBd ⟨P, τ⟩ = ψ

def SubCondCond_2 : Prop := NumFieldPrimesCond_2 → NumFieldPrimesCond_3 → NumFieldPrimesCond
def SubCondCond : Prop := NumFieldBasisCond_5 fun E => E.SubCond_3
def ArithAllDegreesFormCond_48 : Prop := NumFieldNormFinrankCond_2 → SubCondCond → NumFieldBasisCond_5 fun E =>
    E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S
def ArithAllDegreesFormCond_43 : Prop := SubCondCond →
    (NumFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S) →
  NumFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True
def ArithAllDegreesFormCond_42 : Prop := NumFieldPrimesCond_2 → (NumFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True) →
  NumFieldBasisCond_5 fun {A} _ _ _ _ E => IsFrobeniusRankInvariant A → E.PairSubCond
def ArithAllDegreesFormCond_38 : Prop := NumFieldBasisCond_5 fun E => E.PairSubCond_2
def ArithAllDegreesFormCond_49 : Prop := NumFieldPrimesCond_2 → NumFieldBasisCond_5 fun E => E.PrimesMatrixCond_9

structure NumFieldBasisFinrankActData_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : NumFieldPrimesPlaceDegData A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : BasisBddLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.StepGen S → A.StepGen (st.e ι S)
  zEqW : ∀ U, st.e Unit (B.ext U) = SMS.Sub.pi fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.localReal ℓ t S = A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

end Arithmetic.AllDegreesForm
end
end

/- P.M59837 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF APF.ResGeo
section
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
def Arithmetic.Reg.SubIffFamCond_3 (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((Arithmetic.Reg.sumEv s) + 1) (s.lam ^ c) ∧
      Arithmetic.Reg.RedFun 𝒮 ((Arithmetic.Reg.erA s) a) ((Arithmetic.Reg.erA s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
variable (n C₀)
end
end
end
end

/- P.M70210 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard

def maxCandidateOrder (q t : ℕ) : ℕ := 6 * q * (t + 1)
def cardMaxCandidateOrder (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def arithmeticAbelianHeights_8 (s m κ d q t : ℕ) : ℕ := cardAux d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ

def betaAux (q r : ℕ) (h o A J : ℝ) (w : IhCases r → ℝ) (x : IhCases r) : ℝ :=
  if x = IhCases.polynomialMvPoly_4 ∨ x = IhCases.valuationEqSubring then (h + o) / J
  else if x = IhCases.beta then (q * h - A + o) / (r * J)
  else if x = IhCases.sEval then (A + o) / J else w x

def arithmeticAux_25 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * submodMaxBeta_2 q m + 9 * d * q) * h

def MaxCandidateOrderInlCond : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * submodMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
        (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) 0 ∧
    stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
        (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) 0 +
        1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤
      submodAux_77 s (cardMaxCandidateOrder s q t) m *
        (d * (submodMaxBeta_2 q m * (h - o) + (1 - 2 / (maxCandidateOrder q t : ℝ)) * A - N - o) / arithmeticAux_25 d q m h)

def MaxCandidateOrderInlCond_2 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
          (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) j ∧
      stageDegreeBound d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
          (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) j +
          1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤
        submodMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j * (d * (h - o) / arithmeticAux_25 d q m h)

def CardMaxCandidateOrderCond : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, submodMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j ≤ arithmeticAbelianHeights_8 s m κ d q t) ∧
    Fintype.card (IhCases (maxCandidateOrder q t)) ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ 5 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ d + 1 ≤
        arithmeticAbelianHeights_8 s m κ d q t ∧
    m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ q + (maxCandidateOrder q t) ^ 4 + submodMaxBeta_2 q m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧
    2 ≤ maxCandidateOrder q t ∧ 5 * s + 2 ≤ cardMaxCandidateOrder s q t ∧
    10 * d * (2 * submodMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t

end Arithmetic.BinaryForms
end
end
end
