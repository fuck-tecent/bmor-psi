import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LocalDegrees
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules6
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer5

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

/-! 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 从素数处子模的相对秩定义局部次数，比较直和与矩阵像的贡献。 -/

/- P.M09841 -/
section
section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo

namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.SubmodZModCond_23

variable {p : ℕ} [Fact p.Prime]

theorem actBound {M M' : FMS.{0} (PFC p)} {Λ : BinFm.Frobenius (PFC p)} (φ : M.toSMS.Hom M'.toSMS)
    (hφ : FMS.SubAppH φ)
    (c : BinFm.monEnd Λ M) : (c.hom φ (hφ Unit)).mat16 ≤ c.mat16 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [BinFm.monEnd.hom, L2F.stepE2]
    exact BinFm.monEnd2.genSubmonoidEndLe _ _ _

theorem wittVectorEq_94 (k : ℕ) (u : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem wittVectorEq_92 (k : ℕ) (t : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (subfieldAux_7 k t)) =
        WittVector.teichmuller p t := by
  rw [wittVectorEq_94, subfieldAux_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (PFC p)} {x y : M.F}
    (h : AtTopCond_2 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using SuccH.reflA x le_rfl⟩ h

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.SubmodZModCond_23

namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open SubmodZModCond_23 OmegaMulInvOfUnitTheory OmegaSpanSingletonSmulEqTheory AndCongrRightIffToNatFalseTheory

open Classical in
/-- 分情况证明条件 SubmodZModCond_23。 -/
theorem limRule_4 : SubmodZModCond_23 := by
  intro lim fixedFieldMemIcc p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hZImpl
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (submodZMod_81 Z α γ)
      (submodZModGt_10 hZImpl hαγ)
  set X := b.X ()
  have hX : SubmodSubfieldSubfieldCond_2 X := fixedFieldMemIcc p _ _ _ X hp
  have cardLeMinpoly : ((X.finsuppEqAdd 0).map (b.logAbs ())).up = isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) := by
    simp [MatMod.map, SFModules.algEqRk, PPM.isHomMap]
  have fibre : ∀ t : PFC p, isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 (t : OnePoint (PFC p))) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) := by
    intro t
    rw [submodZModEq_13 fr hZImpl hαγ, ← isHomogEq_5 b fr hZImpl]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) =
          ξ (submodZMod_81 Z α γ) (matrixAux_177 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine yEq_6 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
        rwa [one35, map_one, one_smul, cardLeMinpoly] at this
      rw [subfieldEqAevalEq, isHomA, FMS.coneE, ← isHomA, ← isHomA, h0]
    · obtain ⟨c₁, hc₁⟩ := wittVectorGt_4 X hp hX (Units.mk0 t ht)
      refine (yEq_6 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (wittVectorEq_92 (D + j) t)).symm.box (SuccH.reflA (isHomA (b.logAbs ())
        ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 1)))) le_rfl)
      have e₁ := (isHomIff (b.logAbs ())).2 h₁
      rw [isHomA, FMS.coneE, ← isHomA, ← isHomA, isHomogEq_4, ← cardLeMinpoly] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have submodEqZero_3 : matrixAux_163 α γ (WittVector.teichmuller p (0 : PFC p)) (1 : Matrix A A (WittVectorSubfieldCarrier p)) = 1 := by
    ext x l
    simp [matrixAux_163, matrixAux_83, WittVector.teichmuller_zero]
  have coeffEqEval : isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) =
      ξ Z 1 (arithmeticAllDegreesForm_8 α γ j) := by
    rw [fibre, submodEqZero_3]
  have existsToHomUnitsRange : radius (OmegaSpanSingletonSmulEqTheory.evalEqMap X) = radius (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) := by
    rw [← coeffEqEval, isHomA, distEqEq, ← OmegaSpanSingletonSmulEqTheory.star7, BinFm.monEnd.matMatEq]
  have hMatrixEq_32 : ∀ x y : (b.Ω ()).F, cPair x y = cPair (isHomA (b.logAbs ()) x) (isHomA (b.logAbs ()) y) := fun x y =>
    (FMS.mat43 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := matrixEq_266 (j := j) fr hZImpl hαγ
  have hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ := by
    have topA : cPair (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up + cPair (ValNegSingleton.wfDvdComap X 0 1 ∞)
        (X.nlA 0).degEv ≤ 0 := by
      have := matBd (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up (X.nlA 0).degEv
      rwa [(X.nlA 0).topA, matEqZero] at this
    rw [matE (X.nlA 0).degEv, hMatrixEq_32, SFModules.aevalId2L, isHomogEqSingle b fr hZImpl, coeffEqEval, g₁]
    rw [matE, hMatrixEq_32 (X.nlA 0).up, SFModules.aevalId2L, isHomogEqSingle b fr hZImpl, aevalEqEq_35, isHomogEq_6 b fr hZImpl,
        g₂] at topA
    rw [aevalEqEq_35]
    linarith
  have hgen : ∃ a c : PFC p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ radius (OmegaSpanSingletonSmulEqTheory.evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p))
          (ValNegSingleton.wfDvdComap X 0 1 (c : PFC p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PFC p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PFC p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMatrixEq_32, fibre, fibre, matrixEqMul_33 fr hZImpl hαγ (Ne.symm hc.2.2), existsToHomUnitsRange, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := OmegaSpanSingletonSmulEqTheory.subfieldBound X (aevalEqEq_35 X) hsum hgen
  have hCastSuccEq := actBound (b.φ ()) (b.logAbs ()) (OmegaSpanSingletonSmulEqTheory.evalEqMap X)
  refine ⟨(OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit), ne_top_of_le_ne_top fin hCastSuccEq, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [subEq_57 hαγ]
    exact (ENNReal.toReal_mono fin hCastSuccEq).trans dg
  · have hf : ((OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd (t : OnePoint (PFC p)) =
        ξ Z (matrixAux_163 α γ t' 1) (arithmeticAllDegreesForm_8 α γ j) := by
      rw [BinFm.monEnd.app5, OmegaSpanSingletonSmulEqTheory.star7, ← isHomA, fibre,
          wittVectorEq_47 fr hZImpl hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : radius (OmegaSpanSingletonSmulEqTheory.evalEqMap X) ^ 2 ≤
        ((OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).intSubr t
            (((OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd t) := by
      rw [BinFm.monEnd.app5, BinFm.monEnd.monotoneZeroLeOneEq]
      exact con t
    rw [hf, existsToHomUnitsRange] at key
    exact key

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace ArithAllDegreesFormCond_67

variable {n : ℕ} {σ B : Type}

theorem subMembershipEq_13 (a : Fin n → ℝ≥0) (i : Fin n) : subMemL a i = a i + subMemL a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem subMemEqZero2 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def subMembershipTop (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  subMemL (fun j => a (top β, j)) l - subMemL (fun j => a (bot β, j)) l

def addEqMin [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem topEq_44 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (top β, i) = subMembershipTop top bot a β i := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [arithmeticAllDegreesForm_8]
  · rintro ⟨β', j⟩ _ hNeA
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNeA (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- 求出 addEqMin top bot a (bot β, i) 的等价表达式。 -/
theorem topEq_53 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (bot β, i) = subMembershipTop top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have htermA : ∀ x : B × Fin n, subMembershipTop top bot a x.1 x.2 * arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then subMembershipTop top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [htermA]
  -- 按条件 hn 是否成立分支。
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNeA
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNeA (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, subMembershipTop, subMemEqZero2 _ (by omega), subMemEqZero2 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem topEqZero_6 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : addEqMin top bot a (r, i) = 0 := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [arithmeticAllDegreesForm_8]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

/-- 用线性估计证明 subMemL x i - subMemL y i ≤ x i 等条件。 -/
theorem completionEqLeSize {x y : Fin n → ℝ≥0} (hI : SubMem x y) (i : Fin n) :
    subMemL x i - subMemL y i ≤ x i ∧ x i - (subMemL x i - subMemL y i) = subMemL y i - subMemL x ((i : ℕ) + 1) ∧
    subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i ∧
    y i - (subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1)) = subMemL y i - subMemL x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h1Impl, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := subMembershipEq_13 x i
  have hy := subMembershipEq_13 y i
  have r1 : ((subMemL x i - subMemL y i : ℝ≥0) : ℝ) = subMemL x i - subMemL y i := NNReal.coe_sub h1
  have r2 : ((subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) :=
    NNReal.coe_sub h1Impl
  have addBound : ((subMemL y i - subMemL x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMemL y i - subMemL x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (subMemL x i : ℝ) = x i + subMemL x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (subMemL y i : ℝ) = y i + subMemL y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h3Aux : (subMemL x ((i : ℕ) + 1) : ℝ) ≤ subMemL y i := NNReal.coe_le_coe.mpr h3
  have hSubMembershipEqNNReal : (subMemL y ((i : ℕ) + 1) : ℝ) ≤ subMemL x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h1Impl
  have l1 : subMemL x i - subMemL y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have expLeNorm : subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, expLeNorm, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, addBound]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub expLeNorm, r2, addBound]; linarith

theorem topLeA (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) : addEqMin top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [topEq_44 top bot hinj]
      exact (completionEqLeSize (hI β) i).1
    · rw [topEq_53 top bot hinj]
      exact (completionEqLeSize (hI β) i).2.2.1
  · push Not at h
    rw [topEqZero_6 top bot a r h]
    simp

theorem topEq_45 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - addEqMin top bot a) (top β, i) = (a - addEqMin top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, topEq_44 top bot hinj, topEq_53 top bot hinj]
  exact (completionEqLeSize (hI β) i).2.1.trans (completionEqLeSize (hI β) i).2.2.2.symm

end ArithAllDegreesFormCond_67

open ArithAllDegreesFormCond_67

/-- 用归纳法证明条件 ArithAllDegreesFormCond_67。 -/
theorem topBot_15 : ArithAllDegreesFormCond_67 := by
  intro botAux_4 hFW shift6 iSupConstZero_3 hOW aevalSubalgebraCoe_3 dvdTrans_2 hCoeffAux_12 hNlt p _ _ W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership
  refine botAux_4 p W n ξ κ ζ hSubMemIdeal (hFW p W n ξ κ ζ hSubMemIdeal ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have honeA : ∀ x : B × Fin n, ∃ c, SubmodZModMatrixBotData ξ κ Z w top bot N s a
      (subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNeA : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := dvdTrans_2 hNlt p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal
      (aevalSubalgebraCoe_3 hNlt hCoeffAux_12 p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : ResGeo.PFC p))
          (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResGeo.PFC p)))
      hNeA hU hF
    exact ⟨_, hOW p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using honeA
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SubmodZModMatrixBotData ξ κ Z w top bot N s a
      (∑ x ∈ S, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2 +
          (a - addEqMin top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, iSupConstZero_3 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ hU hF hinj
          (topEq_45 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, shift6 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← addEqMin, add_tsub_cancel_of_le (topLeA top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_62

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
/-- 逐点验证 IsFrame (matrixAux_190 t w)。 -/
theorem matrixAux_297 {A : Type} (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) :
    IsFrame (matrixAux_190 t w) := by
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixAux_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixAux_190, matrixAux_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have bindEqAdd := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := bindEqAdd false
  have h1 := bindEqAdd true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem subMembershipEq_24 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithmeticAllDegreesForm_4
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem subMembershipEqAdd_3 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithmeticAllDegreesForm_4
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNeA]

theorem falseEqTrueGt {n : ℕ} (j : Fin n) :
    SubMem (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i => arithmeticAllDegreesForm_4 j (true, i) := by
  intro l
  rw [subMembershipEq_24, subMembershipEq_24, subMembershipEqAdd_3]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

/-- 利用外延性证明差的等式。 -/
theorem subEq_169 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ
        (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  have hX : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = (j : ℕ) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNeA]
  rw [hX, hY]; ring

theorem gramHwEq {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittVectorSubfieldCarrier p)} (j : Fin n) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w)
    (hw' : IsFrame w') :
    radius (ξ Z w (arithmeticAllDegreesForm_4 j)) = radius (ξ Z w' (arithmeticAllDegreesForm_4 j)) := by
  have h := hR.gram Z w (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw
  have h' := hR.gram Z w' (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h

theorem distEqMul_4 {X : Type*} [MetricSpace X] [RMA X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end PrimeNeZeroCond_62

open PrimeNeZeroCond_62 in
/-- 化简后得到条件 PrimeNeZeroCond_62。 -/
theorem injInjective_3 : PrimeNeZeroCond_62 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hZImpl hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hZImpl hw inj
    (fun _ => falseEqTrueGt j) hN hs
  have dualAux_3 : ∀ t : WittVectorSubfieldCarrier p, radius (ξ Z (matrixAux_190 t w) (arithmeticAllDegreesForm_4 j)) =
      radius (ξ Z w (arithmeticAllDegreesForm_4 j)) :=
    fun t => gramHwEq hR Z j hZImpl (matrixAux_297 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, subEq_169]
  change _ = ∑ v, radius (ξ Z w (arithmeticAllDegreesForm_4 j)) * (radius (ξ Z w (arithmeticAllDegreesForm_4 j)) -
    dist (c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
        (ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))) - κ
  simp only [distEqMul_4 (hc _), dualAux_3, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end
end

/- P.M18427 -/
section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm

theorem lamFull_2 : LamGamCond_2 :=
  lamFull_3 pullSubmodZMod hruleOfForall subfieldFrobeniusEquiv lamToNat
      lamGam
    lamFull

end Arithmetic.AllDegreesForm.ModuleRealization

namespace Arithmetic.AllDegreesForm

theorem hunitDistKeyMatrix : PrimeNeZeroCond_50 :=
  ModuleRealization.SaturatedFil.hunitDist ModuleRealization.SaturatedFil.isUnitNeg ModuleRealization.SaturatedFil.keyMatrix
      ModuleRealization.SaturatedFil.distDistTriangle
    ModuleRealization.SaturatedFil.injInjective_3 ModuleRealization.SaturatedFil.injectiveZMod_4

end Arithmetic.AllDegreesForm

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC ResGG Core)

namespace PrimeNeZeroCond_63
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} (c : Core W) {n : ℕ}

theorem torAux_7 : FMS.SubAppH c.φ := c.logAbs

theorem torEq_8 (N : MatMod c.W'.M) (D : ℕ) (t : (PFC p)ˣ) (x : c.W'.M.F) :
    c.evalEqZero2 (sgSub (N.tor p D t) • x) = sgSub ((N.map (torAux_7 c)).tor p D t) • c.evalEqZero2 x := by
  rw [← N.unitsEqTor (torAux_7 c)]
  exact isHomEqSgSub (torAux_7 c) _ x

theorem iffTor {x y : c.W'.M.F} {δ : ℝ} : SuccH (c.evalEqZero2 x) (c.evalEqZero2 y) δ ↔ SuccH x y δ :=
  isHomIff (torAux_7 c)

theorem coneAux_29 (N : MatMod c.W'.M) {x : c.W'.M.F} (h : N.DifferentiableIcc x) :
    (N.map (torAux_7 c)).DifferentiableIcc (c.evalEqZero2 x) :=
  (ResGeo.cone4 c.φ ((torAux_7 c) Unit)).2 h

theorem coneMonoGt {ζ : BotCases c.W' n} {ξ : SubmodZModCarrier c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)} {l : A} {N : MatMod c.W'.M} (h : MatrixSubfieldCond ζ ξ Z l N) :
    MatrixSubfieldCond (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) Z l (N.map (torAux_7 c)) := by
  refine ⟨fun a => coneAux_29 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← torEq_8]
  exact (iffTor c).2 hD

variable [NeZero p]

theorem basePullGt {ζ : BotCases c.W' n} {ξ : SubmodZModCarrier c.W' n} (h : BaseSubmodZModRuleData ζ ξ) :
    BaseSubmodZModRuleData (backA c ζ) fun Z w a => c.evalEqZero2 (ξ Z w a) where
  base E a hE := congrArg c.evalEqZero2 (h.base E a hE)
  pull Z L w a hZImpl hL hw := congrArg c.evalEqZero2 (h.pull Z L w a hZImpl hL hw)
  zMod_5 Z w a g hZImpl hw := (c.smLocEq g _).symm.trans (congrArg c.evalEqZero2 (h.zMod_5 Z w a g hZImpl hw))
  congr Z w w' a hZImpl hw hd := congrArg c.evalEqZero2 (h.congr Z w w' a hZImpl hw hd)
  smLeSum Z l hZImpl := by
    obtain ⟨_, hN⟩ := h.smLeSum Z l hZImpl
    exact ⟨_, coneMonoGt c hN⟩
  indepFunGt := by
    intro _ B _ _ _ _ Z Z' hZImpl hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.indepFunGt (B := B) Z Z' hZImpl hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, coneMonoGt c k, coneMonoGt c k'⟩
  mvPDvdEval E a α γ i χ ne hE hl := congrArg c.evalEqZero2 (h.mvPDvdEval E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem cone21 {Ω : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom c.W'.M.toSMS} (h : FMS.SubAppH φ)
    (x : Ω.F) :
    FMS.mapF (c.φ.comp φ) (h.comp (torAux_7 c) Unit) x = c.evalEqZero2 (FMS.mapF φ (h Unit) x) :=
        L2F.ext rfl

def suppHN {ζ : BotCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
    (b : SmModules ζ κ j E) : SmModules (backA c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logAbs β := (b.logAbs β).comp (torAux_7 c)
  suppE β β' N N' ne hN hN' := by
    rw [cone21 c (b.logAbs β), cone21 c (b.logAbs β'), (c.isoEqEq2 _ _).1,
        b.suppE β β' N N' ne hN hN']
  zMod_27 β y i hi := by rw [cone21 c (b.logAbs β), b.zMod_27 β y i hi]; rfl
  pairA β i hi := by rw [cone21 c (b.logAbs β), b.pairA β i hi]; rfl

theorem monoKeyGt {ζ : BotCases c.W' n} {ξ : SubmodZModCarrier c.W' n} {κ : ℝ}
    (h : SubmodZModCond_8 ζ ξ κ) :
    SubmodZModCond_8 (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨suppHN c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (isHomIff (torAux_7 c)).2 (hD x hx)
  rw [isHomEqSgSub (torAux_7 c), unitsE _ _ (torAux_7 c)] at key
  exact key

end PrimeNeZeroCond_63

theorem torAux_2 : PrimeNeZeroCond_63 := fun _ _ _ _ c _ _ _ _ =>
  ⟨PrimeNeZeroCond_63.basePullGt c, PrimeNeZeroCond_63.monoKeyGt c⟩

end Arithmetic.AllDegreesForm

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM RMA ResGeo

section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l

private theorem isOpenSubmod : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem submodInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p :=
  Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem valuePos_55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, hValuePos_3, hLtA, l2A, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem gamSubmod (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSubmod.measurableSet (submodInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmodEq_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmodEq_14))
  pos := (mesPr4 h hl).1 ▸ valuePos_55 h hNeA

omit [NeZero p] in
private theorem gamEq_33 (h : IsDnsHj.ParSpan p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    wtInner p (gam (sm132 η Λ)) (gam (sm132 η Λ)) = zetaA η Λ ∧ wtMass p (gam (sm132 η Λ)) = zeta2 η Λ :=
  ⟨(mesPr4 h hl).1, (mesPr4 h hl).2.1⟩

open Classical in
/-- 逐步推得距离的比较关系。 -/
private theorem distLeLam_9 [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0} (ok : SrLam p (gam (sm132 η Λ)) lam)
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : LocU (fun ω α => E α ω)) :
    dist (S.gramEqDet (gam (sm132 η Λ)) n E a) (Ultralimits.limNe 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * winMass η)) := by
  obtain ⟨-, -, opTgt⟩ := mesPr4 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) :=
      WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))

end Windows

open Classical in
/-- 逐步推得条件 ArithAllDegreesFormCond_71。 -/
theorem coreExpBound : ArithAllDegreesFormCond_71 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have hw : IsDnsHj.ParSpan p η Λ := ⟨h, hd⟩
  refine ⟨zeta4, ⟨hK', fun hNeA hI lam hlam => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, APF.ResGeo.towerOfSubRead (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
  have ok := gamSubmod hw hNeA hI hlam
  obtain ⟨ξ, hξ⟩ := sc p W c D S (sm132 η Λ) lam m isOpenSubmod (submodInclusion hI) ok
  obtain ⟨zilberHeights, srMem3⟩ := gamEq_33 hw hlam
  have zeta := S.lam3 (n := m + 1) ok.pf ok.le
  rw [zilberHeights, srMem3] at zeta
  rw [zilberHeights] at hξ
  refine ⟨backA c (S.gramEqDet (gam (sm132 η Λ)) (m + 1)), ξ, smulGram c zeta, hξ, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e' _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le
    (distLeLam_9 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hlam E a hE)

end Arithmetic.AllDegreesForm

end

end
end

/- P.M56778 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_36

variable {p : ℕ} [Fact p.Prime]

theorem injGtMod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => oneCl (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem distBound_196 {W : ResGeo.ResGG p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (ResGeo.PFC p)) :
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u s) (evalE7 p (fun v => oneCl (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := injGtMod hN
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem amEqSupp [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) {w w' : Matrix σ A (WittVectorSubfieldCarrier p)} (a : σ × Fin n → ℝ≥0)
    (hZImpl : LocU (fun ω α => Z α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : radius (ξ Z w a) = radius (ξ Z w' a) := by
  have h := hR.gram Z w a a hZImpl hw
  have h' := hR.gram Z w' a a hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h

end PrimeNeZeroCond_36

open PrimeNeZeroCond_36 in
/-- 用线性估计证明条件 PrimeNeZeroCond_36。 -/
theorem topBot_12 : PrimeNeZeroCond_36 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hZImpl hw hinj hI hN hs
  set z : WittVectorSubfieldCarrier p → W.M.F := fun t => ξ Z (matrixAux_83 top bot t w) a
  set X := radius (ξ Z w a)
  have hX : 0 ≤ X := ZeroSpace.valNN _
  have hzs : radius (z s) = X :=
    amEqSupp hR Z a hZImpl (GaussianGeometryMethod.SubmodTopCond.matrixTop hinj s hw) hw
  have hex := hE Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hd := distBound_196 hN u (fun v => z (N v : WittVectorSubfieldCarrier p)) (onePointSubfield_2 s)
  have hip := matLeDist (z s) (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => z (N v : WittVectorSubfieldCarrier p))
      (onePointSubfield_2 s))
    (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
  rw [matE (z s), matE (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : WittVectorSubfieldCarrier p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) - topBot_3 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold topBot_3 at hex ⊢
  linarith

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_44

theorem matrixEqPow_23 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {ζ : BotCases W n}
    {ξ : SubmodZModCarrier W n} {κ : ℝ} (hR : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → MSS → ZMod (p ^ n)} (hZImpl : LocU (fun ω α => Z α ω))
    {w w' : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) (hw' : IsFrame w') (a : σ × Fin n → ℝ≥0) :
    cPair (ξ Z w' a) (ξ Z w' a) = radius (ξ Z w a) ^ 2 := by
  rw [← matEqPow, hR.gram Z w' a a hZImpl hw', hR.gram Z w a a hZImpl hw]

theorem sumLeMatrix_3 {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin k → OnePoint (ResGeo.PFC p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) (hc : c.MatEnd)
    (s : OnePoint (ResGeo.PFC p)) :
    ∑ v, c.intSubr (N v) (u v) - c.rHEqSupp ≤ cPair (evalE7 p N u s) (c.rHBd s) := by
  classical
  have hle := (ResGeo.sm52 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [BinFm.monEnd.TotalTop, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hSLeUniv := BinFm.monEnd.matBd5 c (ResGeo.sm34 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [ResGeo.smId2] at hSLeUniv
  unfold evalE7
  rw [matE]
  linarith

end PrimeNeZeroCond_44

open PrimeNeZeroCond_44 in
/-- 用线性估计证明条件 PrimeNeZeroCond_44。 -/
theorem topBot_16 : PrimeNeZeroCond_44 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hZImpl hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sumLeMatrix_3 W hK (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) c hc.fin
      (onePointSubfield_2 s)
  rw [hc.fib] at key
  have hdegAux := hc.deg
  simp only [matrixEqPow_23 hR hZImpl hw (GaussianGeometryMethod.SubmodTopCond.matrixTop hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdegAux
  linarith

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_51

theorem injectiveGt_8 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section ValFilter

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem topEq_62 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNeA
    have h : top β' ≠ top β := fun h => hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem matrixEqTop_2 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixAux_83 top bot t w α = matrixAux_163 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp
  · simp [matrixAux_83, matrixAux_163, hsep]

theorem topEq_22 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixAux_163 (top β) (bot β) (t' - u) (matrixAux_83 top bot u w) α =
        matrixAux_163 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp [hsep]
    ring
  · simp [matrixAux_83, matrixAux_163, hsep]

end ValFilter

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → MSS → ZMod (p ^ n)}

theorem rangeEmbeddingEq (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) (hM' : IsFrame M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZImpl hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a hZImpl hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end PrimeNeZeroCond_51

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end
end

/- P.M14689 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_69

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def extIffAux_3 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def extIffAux_2 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n κ x y * b y

def minAux_9 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem addEq_223 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ a (b + b') = extIffAux_2 κ a b + extIffAux_2 κ a b' := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem addEq_605 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ (θ • b + r) e = θ * extIffAux_2 κ b e + extIffAux_2 κ r e := by
  simp only [extIffAux_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      (add_mul),
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem applyIteNNRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    extIffAux_2 κ r (extIffAux_3 q) = κ * minAux_9 r q.1 q.2 := by
  simp only [extIffAux_2, extIffAux_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [minAux_9, Ultralimits.cardEqT, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [Ultralimits.cardEqT, hρ]
  · simp

omit [DecidableEq σ] in
theorem minEqSubMembership (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    minAux_9 r ρ 0 = (subMemL (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [minAux_9, subMemL]

omit [DecidableEq σ] in
theorem minEq_6 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    minAux_9 r ρ (k + 1) = minAux_9 r ρ k + (subMemL (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [minAux_9, subMemL, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem extIffEq_2 (α γ : σ) (h : 0 < n) :
    arithmeticAllDegreesForm_8 α γ (⟨0, h⟩ : Fin n) = extIffAux_3 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [arithmeticAllDegreesForm_8, extIffAux_3, Fin.ext_iff]

theorem addEq_402 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_8 α γ (⟨k + 1, h⟩ : Fin n) =
        extIffAux_3 (α, ⟨k + 1, h⟩) + extIffAux_3 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [arithmeticAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [arithmeticAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hl]
    · simp [arithmeticAllDegreesForm_8, extIffAux_3, hl, hl']

theorem nNRealToRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : subMemL (fun i => r (α, i)) j = subMemL (fun i => r (γ, i)) j) :
    extIffAux_2 κ r (arithmeticAllDegreesForm_8 α γ j) = extIffAux_2 κ r (arithmeticAllDegreesForm_8 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [extIffEq_2, extIffEq_2, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEqSubMembership]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [addEq_402 hαγ, addEq_402 hαγ.symm, addEq_223, addEq_223,
      applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEq_6]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem subMembershipEq_34 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [arithmeticAllDegreesForm_8, hαγ, hi]) (by simp)]
  simp [arithmeticAllDegreesForm_8]

theorem subMembershipEqAdd_4 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold subMemL
  cases k with
  | zero => simp [arithmeticAllDegreesForm_8, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [arithmeticAllDegreesForm_8, hαγ.symm]
      omega) (by simp)]
    simp [arithmeticAllDegreesForm_8, hαγ.symm]

theorem subMembershipEq_22 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    subMemL (fun i => θ * f i + g i) m = θ * subMemL f m + subMemL g m := by
  simp only [subMemL, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem subMembershipEq_13 (f : Fin n → ℝ≥0) (i : Fin n) : subMemL f i = f i + subMemL f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- 选取 θ 使 θ ≤ 1。 -/
theorem subMembershipEq_21 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : SubMem (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • arithmeticAllDegreesForm_8 X Y j + r ∧
      (∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) ∧
      subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j := by
  set e := arithmeticAllDegreesForm_8 X Y j with he
  set θ : ℝ≥0 := subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j with hθ
  have hToNNRealEqNNReal : (θ : ℝ) = subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, arithmeticAllDegreesForm_8]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have hlev : ∀ ρ m, (subMemL (fun i => a (ρ, i)) m : ℝ) =
      θ * subMemL (fun i => e (ρ, i)) m + subMemL (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := subMembershipEq_22 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := hlev X m
    have h2 := hlev Y m
    rw [he, subMembershipEq_34 hXY] at h1
    rw [he, subMembershipEqAdd_4 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases hmjAux : m ≤ (j : ℕ)
      · have sideAux_8 : m = j := by omega
        rw [ite_eq_left hmjAux] at h1
        subst sideAux_8
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right hmjAux] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := hlev X j
    have h2 := hlev Y j
    rw [he, subMembershipEq_34 hXY, ite_eq_left le_rfl] at h1
    rw [he, subMembershipEqAdd_4 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights

section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → MSS → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem matrixGtMul {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) (v : σ → WittVectorSubfieldCarrier p)
    (hvAux : ∀ α, IsUnit (v α)) :
    IsFrame (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (hvAux α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold IsFrame
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem updateRowEqMatrix {M : Matrix σ A (WittVectorSubfieldCarrier p)} {X Y : σ} (hXY : X ≠ Y) (d : WittVectorSubfieldCarrier p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l) Y +
          ((p : WittVectorSubfieldCarrier p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem isUnitGt {Y : σ} {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem updateRowAux {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y)
    {d : WittVectorSubfieldCarrier p}
    (hd : IsUnit d) : IsFrame (M.updateRow Y (d • M Y + M X)) := by
  rw [updateRowEqMatrix hXY d]
  exact GaussianGeometryMethod.TypCond_2.updateRowAux (matrixGtMul hM _ (isUnitGt hd)) (Ne.symm hXY) _

theorem updateRowEq (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [updateRowEqMatrix hXY d, hr.mvPDvdEval Z _ b Y X 0 1 (Ne.symm hXY) hZImpl
      (matrixGtMul hM _ (isUnitGt hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ hZImpl hM (isUnitGt hd)

/-- 分情况证明和的等式。 -/
theorem updateRowEq_3 (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) :
    ξ Z (matrixAux_163 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : IsFrame (matrixAux_163 X Y d M) :=
      GaussianGeometryMethod.SubmodTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) d hM
  rw [← updateRowEq hr hZImpl hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ hZImpl (updateRowAux hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp

/-- 分情况证明极化配对的等式。 -/
theorem matrixEq_851 (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j) :
    cPair (ξ Z M r) (ξ Z (matrixAux_163 X Y d M) (arithmeticAllDegreesForm_8 X Y j)) =
             extIffAux_2 κ r (arithmeticAllDegreesForm_8 X Y j) := by
  have he : ∀ m, subMemL (fun i => arithmeticAllDegreesForm_8 X Y j (Y, i)) m ≤
      subMemL (fun i => arithmeticAllDegreesForm_8 X Y j (X, i)) m := by
    intro m
    rw [subMembershipEq_34 hXY, subMembershipEqAdd_4 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => arithmeticAllDegreesForm_8 X Y j (Equiv.swap X Y q.1, q.2)) =
      arithmeticAllDegreesForm_8 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [arithmeticAllDegreesForm_8, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [arithmeticAllDegreesForm_8, hXY, Ne.symm hXY]
      · simp [arithmeticAllDegreesForm_8, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [updateRowEq_3 hr hZImpl hM hXY hd he, hswap, ← updateRowEq hr hZImpl hM hXY hd hr₁,
    hr.gram Z _ r _ hZImpl (updateRowAux hM hXY hd)]
  exact (nNRealToRealEq κ r hXY j hr₂).symm

end Frames

end PrimeNeZeroCond_69

open Classical in
/-- 用归纳法证明条件 PrimeNeZeroCond_69。 -/
theorem topBot_10 : PrimeNeZeroCond_69 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c hZImpl hw hinj hI hP
  obtain ⟨B₀, uniformPoints_4, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, IsFrame (matrixAux_83 top bot t w) :=
      fun t => GaussianGeometryMethod.SubmodTopCond.matrixTop hinj t hw
  have hTopEq_14 : ∀ (t : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)}, IsFrame M →
      IsFrame (matrixAux_163 (top β) (bot β) t M) :=
    fun t _ hM => GaussianGeometryMethod.SubmodTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := arithmeticAllDegreesForm_8 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, arithmeticAllDegreesForm_8]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have onePoint_33 : ∀ t, ξ Z (matrixAux_83 top bot t w) e = ξ Z (matrixAux_163 (top β) (bot β) t w) e :=
      fun t =>
    PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hframe t) (hTopEq_14 t hw)
        (PrimeNeZeroCond_51.matrixEqTop_2 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_self _ _)
  have hsmulA : ∀ t, ξ Z (matrixAux_83 top bot t w) (θ • e) = θ • ξ Z (matrixAux_83 top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e hZImpl (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (onePoint_33 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htBImpl
    apply ht
    rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (onePoint_33 _).symm)
  have torsionPoints : (θ • c).rHEqSupp ≤ θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).rHEqSupp = θ * c.rHEqSupp := by
      simp [BinFm.monEnd.rHEqSupp, BinFm.monEnd.mat64, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have hpmAux : topBot_3 κ top bot (θ • e) =
      θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i => e (bot β, i)) := by
    unfold topBot_3
    rw [Finset.sum_eq_single β]
    · simp only [Ultralimits.eNNRealLeMetric, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ hNeA
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNeA (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Ultralimits.eNNRealLeMetric, h1, h2]
    · simp
  have hvAux : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a)
      (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) e) ≤
      c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    set u : WittVectorSubfieldCarrier p := (N v : WittVectorSubfieldCarrier p) with hu
    set M := matrixAux_83 top bot u w with hM
    obtain ⟨realA3, r, hθ₁, hsplit, hr₁, hr₂⟩ := PrimeNeZeroCond_69.subMembershipEq_21 hXY (hI β) j
    have hptAux : oneCl (N v : ZMod p) = ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)) := by
      simp only [oneCl, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hSLeUniv := hB _ huB u rfl
    have sqrtLog_7 : radius (ξ Z M e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z M e e hZImpl (hframe u)
    have hLamEqAbsLeOfSqLeSq : radius (ξ Z w e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z w e e hZImpl hw
    have hHframe : radius c = radius (ξ Z M e) := by
      rw [← BinFm.monEnd.matMatEq c ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)), hSLeUniv.1,
          hM, onePoint_33]
    have hcon : PrimeNeZeroCond_69.extIffAux_2 κ e e ≤ c.intSubr (oneCl (N v : ZMod p)) (ξ Z M e) := by
      rw [← hLamEqAbsLeOfSqLeSq, hptAux, hM, onePoint_33]
      exact hSLeUniv.2
    have hlip := BinFm.monEnd.subLeDist c (oneCl (N v : ZMod p)) (ξ Z M e) (realA3 • ξ Z M e)
    have hdist : dist (ξ Z M e) (realA3 • ξ Z M e) = (1 - realA3) * radius (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - realA3 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (realA3 • ξ Z M e) ^ 2 = ((1 - realA3) * radius (ξ Z M e)) ^ 2 := by
        rw [intIoi, val3, matE2, matEqPow]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (valNN _)) two_ne_zero).1 h2
    have hcst : cPair (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z M r)) c =
        PrimeNeZeroCond_69.extIffAux_2 κ r e := by
      refine tendsto_nhds_unique (BinFm.monEnd.tendstoGtMat _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : ResGeo.PFC p => (t : OnePoint (ResGeo.PFC p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htBImpl
        apply hx
        have hMemInsertOfMemEq_2 : t ∉ B₀ := fun h => htBImpl (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => htBImpl (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hTopEq_14 (t' - u) (hframe u))
            (hTopEq_14 t' hw)
          (PrimeNeZeroCond_51.topEq_22 hinj β t' u w) he0
        beta_reduce
        rw [BinFm.monEnd.zId3, (hB t hMemInsertOfMemEq_2 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (PrimeNeZeroCond_69.matrixEq_851 hr hZImpl (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = (APF.RMA.box (realA3 • ξ Z M e) (ξ Z M r)) := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r hZImpl (hframe u), hr.smul Z _ realA3 e hZImpl (hframe u)]
    have prodMulDistribHprod := BinFm.monEnd.addBd8 c (oneCl (N v : ZMod p)) (realA3 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at prodMulDistribHprod
    have hip : cPair (ξ Z M a) (ξ Z M e) = realA3 * PrimeNeZeroCond_69.extIffAux_2 κ e e + PrimeNeZeroCond_69.extIffAux_2 κ
        r e := by
      rw [hr.gram Z M a e hZImpl (hframe u)]
      conv_lhs => rw [hsplit]
      exact PrimeNeZeroCond_69.addEq_605 κ realA3 e r e
    have hsq : (1 - (realA3 : ℝ)) * radius (ξ Z M e) * radius (ξ Z M e) =
        (1 - realA3) * PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [mul_assoc, ← sq, sqrtLog_7]
    rw [hdist, hHframe, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a)
      (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) (θ • e)) ≤
      (θ • c).intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    rw [hsmulA, matE2, BinFm.monEnd.mul37]
    exact mul_le_mul_of_nonneg_left (hvAux v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

/- P.M10358 -/
section
namespace Arithmetic.AllDegreesForm

theorem topBotLimRule : PrimeNeZeroCond_28 :=
  ModuleRealization.SaturatedFil.topBot_15 ModuleRealization.SaturatedFil.topBot_12 ModuleRealization.SaturatedFil.topBot_16
    ModuleRealization.SaturatedFil.topBot_14 ModuleRealization.SaturatedFil.topBot_13 ModuleRealization.SaturatedFil.topBot_10
        ModuleRealization.SaturatedFil.limRule_4
    ModuleRealization.SaturatedFil.limAux_2 ModuleRealization.huToFinset

end Arithmetic.AllDegreesForm
end

/- P.M57077 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm

/-- 组合剩余模各项相容条件，得到实现所需的完整数据。 -/
theorem hcongMatrixLamHZ : PrimeNeZeroCond_72 :=
  lamOdd_2 hyPos hcongMatrix matrixWittVector_3 huToFinset nilEventually
      limEpsilon limOutWord
    fixLineLamHa lamHZ lamCond_2 gramNormalLimRule limRule_3 lamCond_4 lamHZ_3
        lamFull_2 topBotLimRule
    hunitDistKeyMatrix torAux_2

/-- 从完整数据导出数域上的剩余模实现条件。 -/
theorem arithmeticAllDegreesForm_15 : PrimeNeZeroCond_68 := coreExpBound hcongMatrixLamHZ

end Arithmetic.AllDegreesForm.ModuleRealization
end
end

/- P.M49240 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

private theorem isoEqEq3 {K : Type} [Field K] (W : GsGeo K) (g : sgEquiv) (z : W.M.F) :
    radius (W.actFil g z).negShift = radius z.negShift := by
  have e : (W.actFil g z).negShift = W.actFil g z.negShift := by rw [L2F.negShift, W.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (W.isoAux2 g).dist_eq z.negShift 0, W.exFilter]

private theorem distLeMul_52 {K : Type} [Field K] (W : GsGeo K) (g : sgEquiv) (z : W.M.F) :
    dist z (W.actFil g z) ≤ 2 * radius z.negShift := by
  have e : dist z (W.actFil g z) = dist z.negShift (W.actFil g z.negShift) := by
    rw [← L2F.dist17 z (W.actFil g z) (-z.mom1)]
    rfl
  have e0 : dist 0 (W.actFil g z.negShift) = radius z.negShift := by
    rw [← W.exFilter g, (W.isoAux2 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.negShift (W.actFil g z.negShift) ≤ dist z.negShift 0 + dist 0 (W.actFil g z.negShift) := dist_triangle _ _ _
    _ = 2 * radius z.negShift := by rw [e0, two_mul]; rfl

private theorem resEq_32 {A : SmMask} (P : A.PrA) (y : A.M.F) :
    radius (A.reduceFil P y).negShift = radius y.negShift := by
  change radius ((A.reduceFil P y).shift (-(A.reduceFil P y).mom1)) = radius (y.shift (-y.mom1))
  rw [SmMask.resE2, ← SmMask.res9, SmMask.res3]

private def zMod_39 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem zModEq_169 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    zMod_39 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hvAux : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hvAux]
  simp [zMod_39, Finset.sum_apply]

private theorem surjectiveZMod {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ValFinty ψ) : Function.Surjective (zMod_39 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hvAux⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [zModEq_169 q hψ.1, hvAux]
  exact funext hk

/-- 逐点验证条件 HeightTransferCond_10。 -/
theorem arithmeticRep : HeightTransferCond_10 := by
  intro hM hT hEvalGtElim A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar, hVarArithVar_2, -⟩ :=
    Arithmetic.E.arithmeticElimInr
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP logHt8
    exact ⟨S.mvPEqEval w a P E, fun g hg => (hEvalGtElim S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨(APF.RMA.box u u'), fun g hg => ?_, ?_⟩
    · change (A.rkBd P).actFil g (APF.RMA.box u u') = (APF.RMA.box u u')
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (APF.RMA.box · ·) (hu g hg) (hu' g hg)
    · have powInj := RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box u u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := Arithmetic.E.UnivFilterH.WinWt.MatAlg.pushNegEq
        (⟨((A.rkBd P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.rkBd P).M.Sub Unit →o (A.rkBd P).M.Sub Unit) ((A.rkBd P).rank_act g Unit)
        (((A.rkBd P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
    · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
        Arithmetic.E.UnivFilterH.WinWt.MatAlg.pushNegEq (A.polyE P) (A.finrankBoundPolynomialIdentity P) (A.redEqTop2 P) hφ
          hL.continuous y
      rw [e1]
      refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hgEImpl := resAux_22 _ (submodAux_21 g F) (eNNRealId φ F) _ p p' (hVarArithVar _ F E p hE hloc g) hoff
    have hEImpl := hVarArithVar_2 _ (eNNRealId φ F) (fun α => moveVar g (E α)) (p + p') F (zMod_39 _ ψ) hgEImpl
      (surjectiveZMod _ hψ) fun ω => by
        rw [zModEq_169 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => eNNRealId φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hEImpl
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change zMod_39 _ ψ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          zMod_39 _ ψ (fun α => moveVar g (E α) ω) β
        refine congrArg (fun v => zMod_39 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((Arithmetic.E.UFRep.locEq_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y from SmMask.res5 P g⁻¹ y, dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.reduceFil P (g • y) = g • A.reduceFil P y := SmMask.res5 P g y
    have hd' : dist (g • A.reduceFil P y) (g • u) ≤ e := by rwa [dist_smul]
    refine ⟨_, fun ω α => moveVar g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, moveVar (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [moveVar] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := distLeMul_52 (A.rkBd P) g' (g • A.reduceFil P y)
      rw [show (A.rkBd P).actFil g' (g • A.reduceFil P y) = g' • g • A.reduceFil P y from rfl] at hz
      have hc : radius (g • A.reduceFil P y).negShift = radius y.negShift :=
        (isoEqEq3 (A.rkBd P) g (A.reduceFil P y)).trans (resEq_32 P y)
      have h1 := dist_triangle4 (g • u) (g • A.reduceFil P y) (g' • g • A.reduceFil P y) (g' • g • u)
      have h2 : dist (g' • g • A.reduceFil P y) (g' • g • u) ≤ e := by rwa [dist_smul]
      rw [dist_comm] at hd'
      linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
open APF.ResGeo (pairV SameLaw)

namespace SubmodLocCond_4
variable {Γ : Type}
theorem allInjEq {E₁ E₂ E₃ E₄ : MSS → Γ} (h : Indep (pairV E₄ E₃) (pairV E₂ E₁))
    (indepAux_50 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pairV (pairV E₄ E₃) (pairV E₂ E₁))
        (pairV (pairV E₄ E₁) (pairV E₂ E₃)) := by
  have all : ∀ a b c d : Γ, eventProb (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      eventProb (fun ω => E₄ ω = a) * eventProb (fun ω => E₁ ω = b) *
               (eventProb (fun ω => E₂ ω = c) * eventProb fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, indepAux_50.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (ResGeo.ExpDep.propextSmEq fun ω => by tauto)))
  ring

theorem eIdL (g : sgEquiv) (E : MSS → Γ) : moveVar g⁻¹ (moveVar g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end SubmodLocCond_4
open SubmodLocCond_4

/-- 逐点验证条件 HeightTransferCond_19。 -/
theorem locFix : HeightTransferCond_19 := by
  intro K _ W Γ E x δ loc fix cardBd
  have statement_eq_proof_type : ∀ a b : sgEquiv, moveVar a E = moveVar b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (moveVar b⁻¹) e).trans (eIdL b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have mat15 : ∀ a b : sgEquiv, Indep (moveVar a E) (moveVar b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.locA b⁻¹
    rw [eIdL] at h'
    have := cardBd (b⁻¹ * a) h'
    rwa [← dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResGeo.ExpDep.exDependsOn loc (loc.locA h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResGeo.exDisjoint I ∅
    rw [Finset.union_empty] at disjointSpan
    have hg := elimNeZero.dependsOn4 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := cardBd g (ResGeo.indepA hg hE disjointSpan)
    have d₂ := mat15 g h (ResGeo.indepA hg hh disjointSpan)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pairV (moveVar (g' * g) E) (moveVar g' E)) (pairV (moveVar g E) E) := h
    have hDistEqMono : dist x (g' • x) ≤ δ :=
      cardBd g' (h'.mono (ResGeo.ExpDep.smInj2 _ _)
          (ResGeo.ExpDep.smInj2 _ _))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ :=
      mat15 _ g (h'.mono (ResGeo.ExpDep.smInj _ _)
          (ResGeo.ExpDep.smInj _ _))
    obtain ⟨γ, hγ⟩ := ResGeo.conj' (h'.1.evalEqZero h'.2.1)
        (((loc.locA (g' * g)).evalEqZero loc).evalEqZero ((loc.locA g).evalEqZero (loc.locA g')))
      (allInjEq h' (h₂₁.locA g') h₂₁ (ResGeo.ExpDep.locA6 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : sgEquiv) (y z : W.M.F), a • (APF.RMA.box y z) = (APF.RMA.box (a • y) (a • z)) := W.sgAbsEq2
    have diag : dist (APF.RMA.box (g' • x) (g • x)) (APF.RMA.box x ((g' * g) • x)) =
        dist (APF.RMA.box x (g • x)) (APF.RMA.box (g' • x) ((g' * g) • x)) := by
      rw [← dist_smul γ (APF.RMA.box x (g • x)), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (APF.RMA.box x z) (APF.RMA.box (g' • x) z) ≤ δ := fun z =>
      (distBd _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (APF.RMA.box y (g • x)) (APF.RMA.box y ((g' * g) • x)) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((distBd _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistEqMono
    have q := distBd4 (APF.RMA.box x (g • x)) (APF.RMA.box (g' • x) (g • x)) (APF.RMA.box x ((g' * g) • x)) (APF.RMA.box (g' • x) ((g' * g) • x))
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA

namespace RenamingInvSmulEqIffTheory

theorem transLe_2 {A : SmMask} {n : ℕ} (S : SubRead A n) {y : A.M.F} (hy : S.SmH y) (g : sgEquiv) :
    S.SmH (g • y) :=
  ⟨hy.1.valStrictBd g, TransIsLtOne.mapTopBot hy.2.1 g, (A.actAbsEq g hy.1).trans_le hy.2.2⟩

end RenamingInvSmulEqIffTheory

open RenamingInvSmulEqIffTheory in
/-- 分情况证明条件 HeightTransferCond_27。 -/
theorem subgroupEquivArith : HeightTransferCond_27 := by
  classical
  intro hM hT num5 A n S I y δ e m finrankLog_3 withTopAux_4
  have hK := hM S
  have algMap147 : ∀ (P : A.PrA) (k : sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y := fun P k => A.res5 P k y
  refine ⟨?_, fun hAddLeFoldl h => ?_⟩
  · obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
    obtain ⟨N₀, hN₀⟩ := Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.val6 S.W (fun P J => P ∉ B1A →
        ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F), DependsOn V (J : Set MAI) ∧
        Indep V (ResGeo.smSz I) ∧
        (∀ h : sgEquiv, moveVar h V = V → h • w = w) ∧ (∀ g : sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.reduceFil P y) w ≤ e)
      (fun P J J' hJA hq hP => by
        obtain ⟨Γ, V, w, hE, hrestA⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.dependsOnAux_10 hE hJA, hrestA⟩)
      (fun P hP => by
        by_cases logHt8 : P ∈ B1A
        · exact ⟨∅, fun h => absurd logHt8 h⟩
        · obtain ⟨Γ, V, w, overIndep_2, hrestA⟩ := h1 P hP logHt8
          obtain ⟨J, hJA⟩ := overIndep_2.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJA, overIndep_2, hrestA⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1Aux : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have oneInfty2 : Arithmetic.E.UnivFilterH.DisjointRenamingCond I g := ⟨(I ∪ N₀) \ I ∪ K', hd1Aux, (ResGeo.EquivPermH.renaming hEx).1⟩
    refine ⟨g, oneInfty2, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) finrankLog_3 (transLe_2 S finrankLog_3 g)
    have hSubmodFinrankBound : S.EvalGtNcard m fun P => ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F),
        DependsOn V (N₀ : Set MAI) ∧ Indep V (ResGeo.smSz I) ∧
        (∀ h : sgEquiv, moveVar h V = V → h • w = w) ∧
        (∀ g : sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧ dist (A.reduceFil P y) w ≤ e :=
      ⟨B1A, hB1, fun P hP logHt8 => hN₀ P hP logHt8⟩
    refine hK.mono (hK.and hSubmodFinrankBound hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, primesAux_23, overIndep_2, hfix, homMove, hdist⟩, -, h2b, -⟩ := hQ
    rw [algMap147 Q g] at h2b
    have hDependsOnEq_6 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset MAI) : Set MAI) :=
      Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.dependsOnAux_10 primesAux_23 (Finset.subset_union_right.trans hsub)
    have hGDivisibility := Arithmetic.E.UnivFilterH.WinWt.Indep.disjointMonoRight V I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl hDependsOnEq_6 hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g V) V, (APF.RMA.box w (g • w)), hGDivisibility.2, fun h hh => ?_,
      fun g' => (num5 (A.rkBd Q) V w δ overIndep_2.1 hfix homMove).2 g g' hGDivisibility.1, ?_⟩
    · have hA : moveVar h (moveVar g V) = moveVar g V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h V = V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change moveVar g⁻¹ (moveVar h (moveVar g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (APF.RMA.box w (g • w)) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.rkBd Q) h w (g • w)
        _ = (APF.RMA.box w (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q (APF.RMA.box y (g • y))) (APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y)) (APF.RMA.box w (g • w))
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) finrankLog_3 (transLe_2 S finrankLog_3 h)
    obtain ⟨P, hPW, ⟨Γ, V, x, overIndep_2, hfix, homMove, hdist⟩, -, -, distAux_13, -⟩ :=
      hK.cardAux_4 (hK.and withTopAux_4 hTr) hAddLeFoldl
    rw [algMap147 P h] at distAux_13
    have hx := (num5 (A.rkBd P) V x δ overIndep_2.1 hfix homMove).1 h
    have a1 := dist_triangle4 (A.reduceFil P y) x (h • x) (h • A.reduceFil P y)
    have b1A := dist_smul h x (A.reduceFil P y)
    have b2A := dist_comm x (A.reduceFil P y)
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA

namespace SubgroupEquivCond

private theorem negAddRevEq {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

private theorem mulBoundAux_113 {A : SmMask} (g : sgEquiv) (y : A.M.F) :
    RMA.radius (APF.RMA.box y (g • y)).negShift ≤ 2 * RMA.radius y.negShift := by
  have hg : dist (g • y).negShift 0 = dist y.negShift 0 := by
    change dist (A.toGsGeo.actFil g y).negShift 0 = _
    rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq]
    change dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) 0 = _
    calc _ = dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) (A.toGsGeo.actFil g 0) := by
          rw [A.toGsGeo.exFilter]
      _ = _ := (A.toGsGeo.isoAux2 g).dist_eq _ _
  have hb := RMA.distBd y.negShift (g • y).negShift 0 0
  rw [RMA.boxEqTop] at hb
  unfold RMA.radius
  rw [← negAddRevEq]
  linarith

private theorem powEq_200 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end SubgroupEquivCond

open SubgroupEquivCond in
/-- 用归纳法证明条件 HeightTransferCond_20。 -/
theorem haBGt : HeightTransferCond_20 := by
  intro hT num5 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.bGt.nonneg
  have submodAux_243 : 0 ≤ S.lamBinEnt := by unfold SubRead.lamBinEnt; positivity
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algMap8⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.SmH y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have homMove := (num5 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.algIndepEqZero := by linarith
    have hle := hΦ.le y _ low hε fun l => homMove (h l)
    have k1A : a₁ * (2 * δ + 2 * e + S.algIndepEqZero) ≤ a₁ * (2 * δ + 2 * (e + S.algIndepEqZero)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algMap8⟩ := hy
    have D0Aux : 0 ≤ A.D y := A.valNonneg4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algMap151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hD2Aux : 2 ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) ≤ S.TrdegOverCondition := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) = 2 ^ (j + 1) * (D + S.lamBinEnt) := by ring
      rw [e2]; exact hD
    have hMaxBound_2 : D + S.lamBinEnt ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SmH y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨⟨g, hoff, hIsSymmEqMatrix⟩, -⟩ := num5 S I y δ e m low hsym
    have fg : A.IsFinGenerated (g • y) := xEqZero.valStrictBd g
    have logAbs : BinFm.IntStep (g • y) ρ := Ultralimits.TransIsLtOne.mapTopBot ly g
    have Dg : A.D (g • y) = A.D y := A.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, logAbs.mono hRStrictBound, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hMonoEq_8
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have two : BinFm.IntStep (APF.RMA.box y (g • y)) (2 * ρ) := by rw [two_mul]; exact ly.box logAbs
    have SizedSubringUnivDescPochhammerClass : A.D (APF.RMA.box y (g • y)) ≤ 2 * D + S.lamBinEnt := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have hLe_2 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.lamBinEntropy_2 + ((j : ℝ) + 1) * S.lamBinEntropy_2 < S.card := by linarith
    have IH := ih (APF.RMA.box y (g • y)) (2 * ρ) (2 * D + S.lamBinEnt) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
      ⟨xEqZero.box fg, two, SizedSubringUnivDescPochhammerClass⟩ algMap151 hD2Aux hIsSymmEqMatrix hLe_2 heAux hm'
    rw [powEq_200] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := RMA.radius y.negShift
    have hY : 0 ≤ Y := RMA.valNN _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1A : (a₀ + j * a') * RMA.radius (APF.RMA.box y (g • y)).negShift ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (mulBoundAux_113 g y) hc
    have k2A : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
end

/- P.M60593 -/
section
section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace PrimesSupportMonomCond_7

variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)

theorem subEqZero5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot, CSys.subEqZero2 n.pt.2]

theorem subEqZero4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) :
    A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).realizeTop, top]
  exact mul_eq_zero_of_right _ hn

theorem ioc3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IntStep y R) {n : A.X ℓ}
    (hn : (A.natNeEval2 ℓ).intE n = 0) :
    (A.natNeEval2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpPrimes ℓ (y.step i) n := by
  rw [(A.natNeEval2 ℓ).grpOver2 y ((suppMonomialIff.2 hy).finFldRange one_pos) n hn]
  simp only [← A.B.realize_eq_pl]
  exact hy.stepEqIoc (fun S => A.B.grpPrimes ℓ S n) (subEqZero5 A ℓ n) (subEqZero4 A ℓ hn)

theorem matrixEq_728 (u : ℤ) (e : ℕ) : matZ A.F (PadicPure.ev u e) = monomialRow ((u : A.F), 1) e := by
  ext r i
  simp [monomialRow]

theorem iocEqRange3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR - i).toNat) (fun e => E.sumR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem rangeEqSum2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matZMod (e + 1) = E.sumR + ∑ v, (E.z v).mom1 := by
  have largeAux := E.addEqSum2 0
  have zero : FMS.rank (E.sections 0) = 0 := by rw [SMS.Sub.sId2 (E.sections 0) ⊥, FMS.rank_bot]
  rw [zero_add (2 * E.sumR)] at largeAux
  refine (Finset.sum_range_sub (fun e => FMS.rank (E.sections e)) _).trans ?_
  rw [zero, largeAux, A.eNNRealLeMetric, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]

theorem valEqZero243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matUnder 1 z R = 0 := by
  have e : E.saturatedHull 0 = SatF.const ⊥ := SatF.ext
      (funext fun e' => (E.bot3 e').trans (SatF.constEqBot2 e').symm)
  rw [e, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqBot6, bot_inf_eq, FMS.rank_bot,
      FMS.rank_bot,
    mul_zero, sub_zero]

theorem topConstEq {z : A.M.F} {R : ℕ} (hz : IntStep z R) {e : ℕ} (he : 2 * E.sumR < e) :
    (E.saturatedHull e).matUnder 1 z R = z.mom1 := by
  have top : E.saturatedHull e = SatF.const ⊤ := SatF.ext
      (funext fun e' => (E.top5 he e').trans (SatF.constEqTop e').symm)
  rw [top, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqTop, top_inf_eq, mulEqPr, sum7,
    Fin.sum_univ_eq_sum_range fun i => FMS.rank (z.step (R - i)), ← hz.addEqRange, FMS.mass,
        (add_sub_cancel_right)]

/-- 求出 (E.h A.eNNRealLeMetric).matUnder 1 z R 的等价表达式。 -/
theorem massEqRange {z : A.M.F} {R : ℕ} (hz : IntStep z R) : (E.h A.eNNRealLeMetric).matUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matUnder 1 z R - E.sumR * z.mom1 := by
  have ae : (fun a : ℝ => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a < 0 then z.mom1 else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a ≤ 0 then z.mom1 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (if (i : ℝ) ≤ 0 then z.mom1 else 0) =
      E.sumR * z.mom1 := by
    have : (Finset.Ioc (-(E.sumR : ℤ)) E.sumR).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [intEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange3 A E fun e => (E.saturatedHull e).matUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq A E hz (by rw [Data.sectionAt]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionAt a = 0 by rw [Data.sectionAt]; omega, valEqZero243,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end PrimesSupportMonomCond_7

open PrimesSupportMonomCond_7 in
/-- 改写后证明条件 PrimesSupportMonomCond_7。 -/
theorem finLab (h : PrimesSupportMonomCond) : PrimesSupportMonomCond_7 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have lab := E.oneInfty hoff.1
  rw [E.stepVarEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.sumR)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [ioc3 A ℓ lab ((A.natNeEval2 ℓ).intgIdL _ 0).2.1]
  simp only [E.stepEqComapNe hoff, ← matrixEq_728]
  rw [iocEqRange3 A E fun e => A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (PadicPure.ev u e))) _,
      massEqRange A E hz, rangeToReal]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    rangeEqSum2 A E]
  ring

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.BinFm RMA APF.SMS.Sub Arithmetic.AllDegreesForm

/-- 利用外延性证明条件 SupportMonomStepCond_2。 -/
theorem matrixDet_13 : SupportMonomStepCond_2 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : oneMat g = (s, 1) := by simp [hg, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map
      (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesRelCond

theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem matrixEq_387 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem supportMonomEqMatrix {R : Type} [CommRing R] (a : R) (e : ℕ) :
    BinFm.monomialRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]

theorem supportMonomBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]

variable (A : SmMask) (ℓ : Nat.Primes)

theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl) {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).realizeTop, ← A.B.realize_eq_pl]
  exact (A.B.grpOver ℓ).mono le_top

theorem matrixLeV (a : A.psIdl) (V : A.M.Sub Unit) :
    V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx

end PrimesRelCond

open PrimesRelCond in
/-- 在给定条件下推出 PrimesRelCond。 -/
theorem hsSub : ∀ (h : SupportMonomStepCond_2), PrimesRelCond := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.grpOver ℓ ((E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natNeEval2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.psIdl :=
      fun i => BinFm.coordA A.psIdl (j + 1) i * BinFm.symMat g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.grpOver ℓ (E.sections (j + 1))) ≤ A.B.grpOver ℓ (V i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SMS.Sub.monoE _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.psIdl A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl (j + 1) i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F (j + 1) i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (C i) * BinFm.symMat !![1, -(s : A.F); 0, 1] (j + 1) =
        BinFm.coordA A.F (j + 1) i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hg,
          BinFm.matEqOne3,
        Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomBound_2 _ i
  have htRank : matZ A.psIdl (PadicPure.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g (j + 1) = 1 := by
      rw [← BinFm.matE16]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinFm.matEqOne3]
    have h0 : matZ A.psIdl (PadicPure.ev 0 (j + 1)) = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) := by
      simpa [matZ] using BinFm.mat69 (Int.castRingHom A.psIdl) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matZ A.psIdl (PadicPure.ev 0 (j + 1))
        = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) * BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = BinFm.monomialRow (-s, 1) (j + 1) * BinFm.symMat g (j + 1) := by
          rw [BinFm.mat38]
          simp
      _ = _ := by
          rw [supportMonomEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixEq_324]
  have key : (A.B.grpOver ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrixAux_101, htRank]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (E.sections (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.psIdl))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (coef i)).trans ((A.B.matrixSub_2 ℓ _ _).trans
        ((A.B.grpOver ℓ).mono ((matrixLeV A _ _).trans (L2F.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrixEq_387, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (opSupSupEqRightLe A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact grpOverBound_7 A ℓ _ _
  have e0 : (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) =
      (E.sections (j + 1)).map (matZ A.F (PadicPure.ev 0 (j + 1))) := by
    rw [RedEmptyLeft.stepEqAdd E.toData h₀ j]
    congr 1
    simpa [matZ] using (BinFm.mat69 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Y
      ≤ (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
          ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        (A.natNeEval2 ℓ).T.rel ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Y :=
        MSys.relBd2 _ _ _ _
    _ = A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace KposCeilNatCastTheory

theorem powEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) :
    radius (E.rHBd p).negShift ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.sumR), FMS.rank (E.sections (e + 1)) -
        (2 * E.sumR + 1) * ∑ v, (E.z v).mom1 - E.sumR *
            (E.sumR + 1) * A.M.mass - (∑ v, (E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum E.toData hp.1
  have b := BinFm.Data.sum3 E.toData hp.1
  rw [BinFm.Data.stepVarEq E.toData hp] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  rw [L2F.pow3 hm, b]
  linarith

theorem sqrtSqValueNonnegEq (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p p' : A.F × A.F} (hp : E.saMvP p)
    (hp' : E.saMvP p') :
    radius (E.rHBd p).negShift = radius (E.rHBd p').negShift := by
  rw [← Real.sqrt_sq (valNN (E.rHBd p).negShift), ← Real.sqrt_sq (valNN (E.rHBd p').negShift),
    powEqRange_2 A E hp, powEqRange_2 A E hp']

end KposCeilNatCastTheory

open KposCeilNatCastTheory in
/-- 清除分母后证明条件 PrimesLogCond_5。 -/
theorem kposSupportMonom (hclosedAux : PadicValIntENNRealTheory.PrimesLogCond_4) (hOneEq_19 : PadicValIntENNRealTheory.PrimesSupportMonomCond_7) : PrimesLogCond_5 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hs0 : ∀ v, (0 : A.psIdl) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hAlgClosId2 : C.E.saMvP (0, 1) := by simpa using SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hs0
  have powMemSubmod_2 : A.IsFinGenerated (C.E.rHBd (0, 1)) := by
    simpa [SmMask.MvPBall.rHBd] using SubBigOperatorsTheory.SupportMonomCond_3.fin C hs0
  have isIntegralAux_15 : BinFm.IntStep (C.E.rHBd (0, 1)) (k * R) := by
    simpa [SmMask.MvPBall.rHBd] using SubBigOperatorsTheory.SupportMonomCond_3.mulGeVal C hs0
  refine ⟨PadicValIntENNRealTheory.rangeToReal A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (hclosedAux A C.E hAlgClosId2 s).trans ?_
    have hD := A.valNonneg4 powMemSubmod_2
    have diffExp : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logAux_6, C.lab, hCardLeR, C.diteEqLeftConstEq]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) diffExp]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have vMemSubmodule_2 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hsuAux : ∀ v, (((q : ℕ) ^ m : ℕ) : A.psIdl) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hKposAux : C.E.saMvP ((u : A.F), 1) := by simpa [hu] using SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hsuAux
  have e0 : C.rHBd 0 = C.E.rHBd (0, 1) := by simp [SmMask.MvPBall.rHBd]
  have e1 : C.rHBd ((q : ℕ) ^ m) = C.E.rHBd ((u : A.F), 1) := by simp [SmMask.MvPBall.rHBd, hu]
  obtain ⟨z', sr8, isIntegralAux, -, totalDegreeEqElim⟩ := A.suppLeDist powMemSubmod_2 (BinFm.IntStep.exComputableCase isIntegralAux_15) ((k : ℝ≥0)⁻¹)
  have hSupportMonomEqBy : BinFm.IntStep z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at isIntegralAux
  have G := hOneEq_19 A C.E q hAlgClosId2 vMemSubmodule_2.ne' hKposAux sr8 hSupportMonomEqBy
  rw [hvu] at G
  push_cast at G
  have addBd2 := BinFm.addBd2 A.eNNRealLeMetric C.E.toData hk 1 (by simp) (by simpa using hAlgClosId2) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hSupportMonomEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBd2
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have short := L2F.distBd2 hm z' ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (C.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (C.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (C.E.rHBd (0, 1)).negShift ≤
      (C.E.h A.eNNRealLeMetric).matUnder 1 z' (R + 1) - z'.mom1 * ∑ v, (C.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) ContainsSpecialLinearPtsCondition]
  have hb : ((m : ℝ≥0) : ℝ) * ((radius (C.E.rHBd (0, 1)).negShift / k) ^ 2 - 2 *
      (radius (C.E.rHBd (0, 1)).negShift / k)) -
      2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k ≤
      (A.natNeEval2 q).b ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z')) := by
    have h := (A.natNeEval2 q).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z'))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClBallMem : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, sqrtSqValueNonnegEq A C.E hKposAux hAlgClosId2, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : radius (C.E.rHBd (0, 1)).negShift / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := CastSeparable.rBd7 hm (Nat.cast_nonneg _) (suppMonomialIff.2 isIntegralAux_15)
    push_cast at h
    linarith
  have step := Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPrimesCond.midMem (A.natNeEval2 q) _ _ z' (m : ℝ≥0) _ _ hClBallMem hX1 totalDegreeEqElim hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hinAux : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) =
        4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hinAux]

end Arithmetic.AllDegreesForm.ColumnAxioms

end

end
end

/- P.M67430 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomScalarColumnImage

theorem scalarNonneg (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.scalarIm ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem summGtLog2 (eq : PrimesSupportMonomCond_3) (fin : SupportMonomSummableCond) {A : SmMask} {y z : A.M.F} {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.scalarIm ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i xEqZero sr8 hy hz).2

theorem stepEqIoc_3 {A : SmMask} {y : A.M.F} {R : ℝ} (hy : StepLog y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.idlEqP (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.idlEqP (y.step (i * 1)) :=
  StepLog.stepEqIoc one_pos hy A.idlEqP A.degEqZero A.degEqZero2 (by rwa [mul_one])

/-- 用线性估计证明对数的比较关系。 -/
theorem primesLeLog (merge : ConvIndexTheory.SubPrimesCond) (sup : SummableNeTopOfTsumNeTopTheory.SubCond_5) {A : SmMask} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.scalarIm ℓ y z ≤
      A.D y + A.D z - A.D (APF.RMA.box y z) + 96 * R * Real.log (2 * R) := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) xEqZero sr8 my idealMvPolynomial A.idlEqP A.degEqZero (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have isIntegralZMod := stepEqIoc_3 my (r := R) le_rfl
  have isIntegralAux := stepEqIoc_3 idealMvPolynomial (r := R) le_rfl
  have hBoxEq_4 := stepEqIoc_3 (my.box one_pos idealMvPolynomial) (r := 2 * R) (by push_cast; linarith)
  push_cast at hBoxEq_4
  simp only [SmMask.D, isIntegralZMod, isIntegralAux, hBoxEq_4]
  linarith

end SupportMonomScalarColumnImage

open SupportMonomScalarColumnImage in
theorem finSumLeTsum (merge : ConvIndexTheory.SubPrimesCond) (sup : SummableNeTopOfTsumNeTopTheory.SubCond_5) (eq : PrimesSupportMonomCond_3)
    (fin : SupportMonomSummableCond) : SupportMonomScalarColumnImage := by
  intro A y z R hR xEqZero sr8 hy hz
  refine ⟨fun ℓ => scalarNonneg A ℓ y z, fun s => ?_⟩
  have hs := (summGtLog2 eq fin xEqZero sr8 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg A ℓ y z)
  have ht := primesLeLog merge sup hR xEqZero sr8 hy hz
  have diffExp : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.scalarIm _ y z)]
  nlinarith

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M68670 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.E.ValMvP

/-- 用多项式估计证明条件 PrimesSupportMonomCond_2。 -/
theorem submodHN_2 (evalEqEvalDistinct : ConvIndexTheory.PrimesIntegralEqCond_2) : PrimesSupportMonomCond_2 := by
  intro A q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.natNeEval2 q).intE ((A.natNeEval2 q).isUnitIffEval (m • w)) = 0 := ((A.natNeEval2 q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) :=
    (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := evalEqEvalDistinct A one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.natNeEval2 q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.natNeEval2 q).distBd13 (APF.RMA.box ((N : ℝ≥0) • w) Θ) ((A.natNeEval2 q).isUnitIffEval (m • w)))).2
  rw [(A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.natNeEval2 q).natAbsEqMul m 0 Θ ((A.natNeEval2 q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, boxNegShiftEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift) (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold NumFieldPrimesPlaceDegData.matrixSupportMonom
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.natNeEval2 q).b Θ ((A.natNeEval2 q).isUnitIffEval (m • w)) ≤ A.B.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M07654 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomBelowCond

def measureRes (A : SmMask) (P : A.PrA) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))

theorem distLeMeasureRes (A : SmMask) (P : A.PrA) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2 ≤ 4 * R * measureRes A P y z ∧
      cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z ≤ 2 * R * measureRes A P y z := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have hAddEqBy_67 : StepLog (APF.RMA.box y z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos idealMvPolynomial
  have m₁ : StepLog (A.reduceFil P (APF.RMA.box y z)) 1 ((R + R : ℕ) : ℝ) :=
    suppMonomialIff.2 (A.suppRes P (suppMonomialIff.1 hAddEqBy_67))
  have m₂ : StepLog (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) 1 ((R : ℝ) + R) :=
    (suppMonomialIff.2 (A.suppRes P hy)).box one_pos (suppMonomialIff.2 (A.suppRes P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := L2F.distLeMes m₁.exComputableCase m₂.exComputableCase
  rw [powEqMat, A.res3 P, A.res3 P, A.res3 P, powEqMat] at h₂
  unfold measureRes
  constructor <;> linarith

end SupportMonomBelowCond

open SupportMonomBelowCond in
theorem primesCastNonneg (l1 : PrimesSupportMonomCond_4) : SupportMonomBelowCond := by
  intro A y z R _ xEqZero sr8 hy hz
  have hPrimesEq_3 := fun (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) => l1 A y z R P s xEqZero sr8 hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.matBd4 P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.reduceFil ⟨P, τ⟩ (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z)) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.scalarIm P y z)) := mul_le_mul_of_nonneg_left (hPrimesEq_3 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.scalarIm P y z) := by ring
  · calc ∑ τ ∈ s, (cPair (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z) - cPair y z)
        ≤ ∑ τ ∈ s, 2 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.scalarIm P y z)) := mul_le_mul_of_nonneg_left (hPrimesEq_3 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.scalarIm P y z) := by ring

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M40764 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomCond_4

theorem res11 (A : SmMask) (P : A.PrA) {y : A.M.F} {δ R : ℝ} (hy : StepLog y δ R) : StepLog (A.reduceFil P y) δ R :=
  hy.isoOfDistEq _ _ _

theorem measureEqIoc (A : SmMask) (P : A.PrA) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        RLat.rel ((A.reduceFil P (APF.RMA.box y z)).step (i : ℝ)) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)).step (i : ℝ)) := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have hw := res11 A P (my.box one_pos idealMvPolynomial)
  have hw' := (res11 A P my).box one_pos (res11 A P idealMvPolynomial)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [L2F.mesEqRel (by simp only [SmMask.resE2, L2F.addE]),
    intEqIoc one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => RLat.relEqZero (by rw [hw'.exComputableCase.low a (two ▸ ha)]; exact le_top))
      (fun a ha => RLat.relEqZero (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end PrimesSupportMonomCond_4

open PrimesSupportMonomCond_4 in
theorem boundSumLeSum (step : PrimesSupportMonomCond_5) (eq : PrimesSupportMonomCond_3) : PrimesSupportMonomCond_4 := by
  intro A y z R P s xEqZero sr8 hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i xEqZero sr8 hy hz
  rw [← Finset.mul_sum] at bound
  simp only [measureEqIoc A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end
