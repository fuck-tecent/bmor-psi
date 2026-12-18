import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.HeightTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.PrimeReduction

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

/-! 利用二元齐次型的消失阶，比较分式的高度与赋值满足限制的素理想之和。 对整系数剪切变换取平均，控制互素条件与阿拉凯洛夫次数的变化。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 -/

/- P.M35069 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.AlgA (depAevalEq_2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- 逐步推得系数的归属条件。 -/
private theorem wittVectorMemSubmodDep (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittVector_14 p K r m g₀ θ v).coeff 0 ∈ smDep p (arithmeticAux_2 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aevalId p (arithmeticAux_2 r m) K l).coeff 0 ∈ smDep p (arithmeticAux_2 r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using Arithmetic.BinaryForms.AlgA.PrimeDepCond.aevalEqMemDep (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring).coeff 0 -
      C ((θ u).coeff 0) * (aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4).coeff 0 ∈ smDep p (arithmeticAux_2 r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mulDep (Arithmetic.BinaryForms.AlgA.PrimeDepCond.depMembership_5 ((θ u).coeff 0)) (hu _))
  have hprodA := Arithmetic.BinaryForms.AlgA.PrimeDepCond_9.prodMemDep_3 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprodA
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVector_14, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine Arithmetic.BinaryForms.AlgA.PrimeDepCond.depBound ?_
    (mulDep (Arithmetic.BinaryForms.AlgA.PrimeDepCond.depMembership_5 (g₀.coeff 0)) hprodA)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpmAux.le

/-- 逐步推得条件 PrimeWittVectorCond_3。 -/
theorem wittVectorCoeff (hP : PrimeWittVectorCond_14) (hH : PrimeMvPolyCond_4) : PrimeWittVectorCond_3 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hMvPolyEqZero_2 hN hValueEqZero_19 hΛ hΓ hx0 hx1 hNatDegreeEq_11
  set y := wittVector_14 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
    ![WittVector.teichmuller p c * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
          Y * w] with hx
  set e : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
      ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] with he
  have evalEqNatDegree : c ^ N₀ * ev K _ (aevalEq_29 p K r m) P = ev K _ (x + e) P := by
    rw [← depAevalEq_2 p K (depA 2 (m + 1)) _ (aevalEq_29 p K r m) c N₀ P hMvPolyEqZero_2]
    refine congrArg (fun f => f P) (evalId5L (K := K) (dep := depA 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * aevalEq_29 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, aevalEq_29, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, aevalEq_29, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show depA 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hpowA : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hAddBd17 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (Arithmetic.BinaryForms.AlgA.PrimeWittVectorCond_3.pMemSubmodDep_3 hMvPolyEqZero_2 hN) hValueEqZero_19 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hNatDegreeEq_11
  have hFinrankIntermediateField : c ^ (p ^ m * D - N₀) ∈ smDep p (arithmeticAux_2 r m) K 1 ((m + 1) * q * D) := by
    have h1 := powDep (powDep (wittVectorMemSubmodDep r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine Arithmetic.BinaryForms.AlgA.PrimeDepCond.depBound ?_ h1
    have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hEImpl : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpmAux]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hEImpl (by positivity)
  have hmul := Arithmetic.BinaryForms.AlgA.PrimeWittVectorCond_3.mulMemDep_2 hFinrankIntermediateField hAddBd17
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpowA, mul_assoc (c ^ (p ^ m * D - N₀)), evalEqNatDegree, ← mul_sub]
  exact hmul

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm

namespace PrimeWittVectorCond_14

theorem prodEqWittVector (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ v) * aevalId p
          (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) *
        wittVector_14 p K r m g₀ θ v := by
  simp only [wittVector_16, wittVector_14, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, aevalEq_29,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end PrimeWittVectorCond_14

/-- 改写后证明条件 PrimeWittVectorCond_14。 -/
theorem mulAssocMapAdd : PrimeWittVectorCond_14 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [PrimeWittVectorCond_14.prodEqWittVector, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (psIdl K (arithmeticAux_2 r m))) = t
  generalize aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring = b
  generalize aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.AlgA (supportFilter)
open Arithmetic.BinaryForms.AlgA.PrimeMvPolyCond_4 (ElimInrCarrier supportSup_2 elimAux_53 wittVectorMvPoly wittVectorMvPoly_2 mvPolyAux_244 finsuppEquivFunOnFinite_3
  mvPolyAux_255
  weightEqPowP79 finsuppEq_29 depBound prodMemSubmodDep_6 depMemDep)

namespace PrimeMvPolyCond_4

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithmeticAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def special (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (w : WittVector p (psIdl K (arithmeticAux_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] psIdl K (arithmeticAux_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalEq p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

/-- 逐步推得维特向量的等式。 -/
theorem wittVectorEq_54 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (special p K m r ρ w : MvPolynomial (ElimInrCarrier m) K →+* psIdl K (arithmeticAux_2 r m))
            (mvPolyAux_244 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] :
            Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m))) l) := by
  fin_cases l
  · simp [Pt.map, mvPolyAux_244]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * wittVectorMvPoly p K m j₀ * wittVectorMvPoly_2 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WVD.wittIffCoeff.2 fun j
        hj => ?_
    · simp [special]
    · simp only [wittVectorMvPoly, special, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittVectorMvPoly_2, special, hj]

theorem wittVectorEqMonom (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] :
        Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)))
        (monomial I 1) =
      special p K m r ρ w (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)) := by
  rw [sfE, evalId5L (fun l => (wittVectorEq_54 l).symm)]

theorem monomialEq_7 (d : ElimInrCarrier m →₀ ℕ) :
    special p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [special, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppEquivFunOnFinite_3]

theorem coeffMemFinsupp {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : ElimInrCarrier m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      smDep p (arithmeticAux_2 r m) K 1 (Γ * ((Finsupp.weight (elimAux_53 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemSubmodDep_6 Finset.univ _ _ fun j _ => powDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [elimAux_53, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end special

section sumNeClosedBall
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {w : WittVector p (psIdl K (arithmeticAux_2 r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomialMembership {d : ElimInrCarrier m →₀ ℕ} (h1 : 1 ≤ idlEqP p 1 (finsuppEquivFunOnFinite_3 d))
    (hk : idlEqP p 1 (finsuppEquivFunOnFinite_3 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ)
        (monomial (finsuppEquivFunOnFinite_3 d) 1) ∈ submodAux_76 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

/-- 逐步推得维特向量的归属条件。 -/
theorem wittMemAdd {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (I : ProjH (depA 2 (m + 1)))
    (h1 : 1 ≤ idlEqP p 1 I) (hID : idlEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : psIdl K (arithmeticAux_2 r m)}
    (hQ : Q ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * (D' - idlEqP p 1 I))) :
    Q * ev K (depA 2 (m + 1))
        (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)))
            (monomial I 1) ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := mvPolyAux_255 (K := K) (w := supportSup_2 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hValuedStrictBound := mvPolyAux_255 (K := K) (w := elimAux_53 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [wittVectorEqMonom, (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegAux : idlEqP p 1 (finsuppEquivFunOnFinite_3 d) = idlEqP p 1 I := by rw [finsuppEq_29, weightEqPowP79 hrel I hd]
  have hWittVector_5 := coeffMemFinsupp hw d
  rw [weightEqPowP79 hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, monomialEq_7, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (monomialMembership (hdegAux ▸ h1) (hdegAux ▸ hID.trans hD'))
    (depBound ?_ (mulDep hWittVector_5 hQ)))
  nlinarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end sumNeClosedBall

end PrimeMvPolyCond_4

open PrimeMvPolyCond_4 in
/-- 分情况证明条件 PrimeMvPolyCond_4。 -/
theorem wittVector_29 : PrimeMvPolyCond_4 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [eval10 x _ P (subset_refl _), supportFilter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => idlEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ idlEqP p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : idlEqP p 1 I ≤ D'
  · exact wittMemAdd hΛ hΓ hw I h1 hID hD'
      (depMemDep (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (depMem I hP))
  · have hzeroA : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : idlEqP p 1 a ≤ D' - idlEqP p 1 I := depMem I hP ha
      rw [not_le] at hID
      linarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzeroA, map_zero, zero_mul]
    exact zero_mem _

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_85)
open Arithmetic.BinaryForms.AlgA (supportFilter residualPow depAux_2)

/-- 用多项式估计证明条件 PrimeWittVectorCond_6。 -/
theorem keySupport (hF : PrimeWittVectorCond_11) : PrimeWittVectorCond_6 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
      ∃ R : psIdl K (arithmeticAux_2 r m), ev K (depA 2 (m + 1))
        ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U] (D p K I P) =
            grpOver_2 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ idlEqP p 1 I := degNonneg (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
    (if hI : I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter
        (fun I => idlEqP p 1 I < 1) then R I hI else 0) *
      ev K (depA 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [supportFilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (finrankEqDep submodAux_85)

namespace PrimeWittVectorCond_11

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

/-- 利用外延性证明维数的等式。 -/
theorem addEqWittVector (θ : WittVector p K) (e : ℕ) (y : IhCases r)
    (L U : WittVector p (psIdl K (arithmeticAux_2 r m)))
    (Q : psIdl K (depA 2 (m + 1))) :
    ev K (depA 3 (m + 1)) ![L, aevalId p (arithmeticAux_2 r m) K y, U]
        (ev K (depA 2 (m + 1)) (finrankEqDep p K m θ e) Q) =
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U] Q := by
  set φ := ev K (depA 3 (m + 1)) ![L, aevalId p (arithmeticAux_2 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithmeticAux_2 r m))
      (aevalId p (depA 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, aevalId p (arithmeticAux_2 r m) K y, U] l) :=
    fun l => wittVecE2 (dep := depA 3 (m + 1)) _ l
  have hC : WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithmeticAux_2 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  fin_cases l
  · exact h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithmeticAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithmeticAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aevalId p (arithmeticAux_2 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithmeticAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithmeticAux_2 r m))
        (WittVector.map C θ * aevalId p (depA 3 (m + 1)) K 0 +
          aevalId p (depA 3 (m + 1)) K 1 ^ e * aevalId p (depA 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

/-- 分情况证明关于乘方的断言。 -/
theorem powDvdAdd_3 (y : IhCases r) (L U : WittVector p (psIdl K (arithmeticAux_2 r m))) {N : ℕ} {s : ℝ}
    {Q : psIdl K (depA 3 (m + 1))} (hQ : Q ∈ sm101 p K m s) (hs : (N : ℝ) ≤ s) :
    grpOver_2 p K r m y ^ N ∣ ev K (depA 3 (m + 1)) ![L, aevalId p (arithmeticAux_2 r m) K y, U] Q := by
  have hb : grpOver_2 p K r m y ^ N = (aevalId p (arithmeticAux_2 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [grpOver_2, grpOver, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (succPos m) := by
    have h : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (succPos m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (succPos m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, aevalId p (arithmeticAux_2 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end PrimeWittVectorCond_11

theorem submodSubmod_5 : PrimeWittVectorCond_11 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (finrankEqDep p K m θ e) (D p K I P) ∈ sm101 p K m (g - (e + m + 1) * idlEqP p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := PrimeWittVectorCond_11.powDvdAdd_3 y L U hQ hN
  exact ⟨R, by rw [← PrimeWittVectorCond_11.addEqWittVector, hR]⟩

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm

namespace PrimeInjectiveCond

theorem monomialIffSupport {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def elimInr_30 (r m : ℕ) (y : IhCases r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (elimInr_30 r m y) ^ p ^ m := by
  simp only [grpOver_2, grpOver, aeval_X, aevalId, WittVector.coeff_mk, elimInr_30, arithmeticAux_2, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end PrimeInjectiveCond

open PrimeInjectiveCond in
/-- 分情况证明条件 PrimeInjectiveCond。 -/
theorem injectiveElimInr : PrimeInjectiveCond := by
  intro p _ K _ r m n y N Q hy hQ
  have hvAux : Function.Injective fun j => elimInr_30 r m (y j) := fun i j h =>
    hy (congrArg (fun v : inrE (arithmeticAux_2 r m) => v.1.1) h)
  have hpowA : ∀ j, grpOver_2 p K r m (y j) ^ N j =
      monomial (Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]
  have hprodA : (∏ j, grpOver_2 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [hpowA, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, hprodA, monomialIffSupport]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, elimInr_30 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (hvAux h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, hpowA, monomialIffSupport] at hj
    simpa using hj a ha (elimInr_30 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end Arithmetic.AllDegreesForm.FpDual.AlgA

end
end

/- P.M15284 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_78 submodAux_143 submodMaxBeta submodAux_99 submodAux_77 submodMaxBeta_2 totalDegreeNatDegree cardAux)
open Arithmetic.BinaryForms.AlgA (depAux_2 cardAux_10 residualPow)
open Arithmetic.BinaryForms.AlgA.PrimeCondCond_6 (qMemDep2 algebraMapMemSubmodDep submodDepBound_2 xMemSubmodDep
  mulMemDep_2
  sumMemRange_2 powBoundAux_317)

namespace PrimeCharPCond_44

section IntermediateFieldAlgCond_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

/-- 选取 A、B 使 (u + v) ^ (g + G) = u ^ g * A + v ^ G * B。 -/
theorem powEqSubmodDep {u v : psIdl K dep} {c : ℝ} (hu : u ∈ smDep p dep K 1 c) (hvAux : v ∈ smDep p dep K 1 c)
    (g G : ℕ) :
    ∃ A B : psIdl K dep, (u + v) ^ (g + G) = u ^ g * A + v ^ G * B ∧ A ∈ smDep p dep K 1 (G * c) ∧
      B ∈ smDep p dep K 1 (g * c) := by
  set n := g + G with hn
  refine ⟨∑ i ∈ (Finset.range (n + 1)).filter (fun i => g ≤ i),
      (n.choose i) • (u ^ (i - g) * v ^ (n - i)),
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬g ≤ i), (n.choose i) • (u ^ i * v ^ (n - i - G)),
        ?_, ?_, ?_⟩
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => g ≤ i)]
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have e : u ^ i = u ^ g * u ^ (i - g) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2Aux⟩ := Finset.mem_filter.1 hi
      have hOneBound_48 := Finset.mem_range.1 hi1
      have e : v ^ (n - i) = v ^ G * v ^ (n - i - G) := by rw [← pow_add]; congr 1; omega
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (qMemDep2 (le_of_eq ?_)
      (mulDep (powDep hu (i - g)) (powDep hvAux (n - i))))
    have hi' := (Finset.mem_filter.1 hi).2
    have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [← add_mul, ← Nat.cast_add, show i - g + (n - i) = G by omega]
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (qMemDep2 (le_of_eq ?_)
      (mulDep (powDep hu i) (powDep hvAux (n - i - G))))
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← add_mul, ← Nat.cast_add, show i + (n - i - G) = g by omega]

/-- 用线性估计证明子模的归属条件。 -/
theorem submodMembership_54 {N : Submodule K (psIdl K dep)} {a z b ρ φ ψ Pt E : psIdl K dep} {s : K}
    (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ smDep p dep K 1 1) (hz : z ∈ smDep p dep K 1 1) (hb : b ∈ smDep p dep K 1 1)
    (hρ : ρ ∈ smDep p dep K 1 1) (hφ : φ ∈ smDep p dep K 1 1) (hψ : ψ ∈ smDep p dep K 1 Ψ)
    (hEvalGtElim : Pt ∈ smDep p dep K 1 c)
    (hzb : z * b + ρ * φ - algebraMap K (psIdl K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * Pt ∈ N * smDep p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * smDep p dep K 1 c) :
    Pt ∈ (Submodule.span K {φ ^ G} ⊔ N) *
      smDep p dep K 1 (c + 2 * g + 2 * G + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (psIdl K dep) s with hxs
  have hMulEq_78 : (0 : ℝ) ≤ K' * G := by positivity
  have hAddEq_71 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hu : z * b ∈ smDep p dep K 1 2 := by
    have := mulDep hz hb
    norm_num at this
    exact this
  have hvAux : ρ * φ ∈ smDep p dep K 1 2 := by
    have := mulDep hρ hφ
    norm_num at this
    exact this
  obtain ⟨A, B, hAB, hA, hB⟩ := powEqSubmodDep hu hvAux g G
  have hG1Aux := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have hG2Aux := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * Pt = (z * b + ρ * φ - x) * -(S₁ * Pt) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * Pt) * (z ^ g * A)) + e *
          (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G *
          (d * (z ^ g * A) + ρ ^ G * (B * Pt)) := by
    rw [pow_mul]
    linear_combination (-Pt) * hG1Aux - (d * (z ^ g * A)) * hG2Aux + Pt * hAB
  have hMvPolyEq_25 : Pt = (s ^ (g + G))⁻¹ • (x ^ (g + G) * Pt) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ smDep p dep K 1 2 := qMemDep2 (by norm_num) (algebraMapMemSubmodDep 1 s)
  have hw : z * b + ρ * φ ∈ smDep p dep K 1 2 := add_mem hu hvAux
  have hzAImpl : z ^ g * A ∈ smDep p dep K 1 (g + G * 2) := by simpa using mulDep (powDep hz g) hA
  have haK : a ^ (K' * G) ∈ smDep p dep K 1 (K' * G) := by simpa using powDep ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have hSubmodDepEqBy_3 : a ^ K' * ψ ∈ smDep p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ smDep p dep K 1 K' := by simpa using powDep ha K'
    exact qMemDep2 (by linarith) (mulDep h1 hψ)
  have hφ' : φ ∈ smDep p dep K 1 (K' + Ψ + 1) :=
      qMemDep2 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have hBBound_9 : ρ ^ G * (B * Pt) ∈ smDep p dep K 1 (G * 1 + (g * 2 + c)) :=
      mulDep (powDep hρ G) (mulDep hB hEvalGtElim)
  rw [hMvPolyEq_25, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine xMemSubmodDep _ _ (Submodule.mul_mem_mul hzb (qMemDep2 ?_ (neg_mem (mulDep
      (sumMemRange_2 (by norm_num) hx0 hw (g + G)) hEvalGtElim))))
    push_cast
    linarith
  · exact xMemSubmodDep _ _ (neg_mem (submodDepBound_2 _ (by linarith) (mulMemDep_2 _ hx hzAImpl)))
  · exact xMemSubmodDep _ _ (submodDepBound_2 _ (by linarith) (mulMemDep_2 _ he (mulDep haK hzAImpl)))
  · refine xMemSubmodDep _ _ (Submodule.mul_mem_mul hφψ (qMemDep2 ?_ (neg_mem (mulDep
      (sumMemRange_2 hC hSubmodDepEqBy_3 hφ' G) (mulDep hd hzAImpl)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (qMemDep2 (by linarith) (mulDep hd hzAImpl)) (qMemDep2 (by linarith) hBBound_9))

end IntermediateFieldAlgCond_2

section RedData
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem grpOverEq_18 (h : MvPolynomial (Fin 2) K) :
    ev K _ (aevalEq_29 p K r m) (grpOver p (depA 2 (m + 1)) K h) =
      grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) := by
  have e : (ev K _ (aevalEq_29 p K r m)).comp (grpOver p (depA 2 (m + 1)) K) =
      (grpOver p (arithmeticAux_2 r m) K).comp (aeval
          ![(X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring]) := by
    have hu : ∀ l : Fin 2, (aevalId p (depA 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ :=
        fun l => by
      simp only [aevalId, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, grpOver, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem coeffMemSubmodDep_11 (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aevalEq_29 p K r m i).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have hvAux : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (aevalEq_29 p K r m i).coeff j =
      X (⟨(![IhCases.polynomialMvPoly_4, IhCases.valuationEqSubring] i, j), hvAux⟩ : inrE (arithmeticAux_2 r m)) := by
    fin_cases i <;> simp [aevalEq_29, aevalId, hj] <;> rfl
  rw [e]
  refine depIffSupp.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show idlEqP p 1 (Finsupp.single _ 1) ≤ _
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, one_smul, arithmeticAux_2, pow_succ]
  field_simp
  rfl

theorem submodDepMembership_11 {γ : ℝ} {Q : psIdl K (depA 2 (m + 1))} (hQ : Q ∈ smDep p _ K 1 γ) :
    ev K _ (aevalEq_29 p K r m) Q ∈ smDep p (arithmeticAux_2 r m) K 1 γ := by
  simpa using Arithmetic.BinaryForms.AlgA.depAsSum p K (arithmeticAux_2 r m) m 1 2
      (aevalEq_29 p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => coeffMemSubmodDep_11 i hj) hQ

theorem grpOverMemSubmodDep_9 (y : IhCases r) : grpOver_2 p K r m y ∈ smDep p (arithmeticAux_2 r m) K 1 1 := by
  have h := Arithmetic.BinaryForms.AlgA.CardPrimeCond_6.grpOverMemSubmodDep_3 (p := p) (dep := arithmeticAux_2 r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (IhCases r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

/-- 分情况证明乘方的归属条件。 -/
theorem grpOverMemSubmodDep_12 :
    grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ∈ smDep p (arithmeticAux_2 r m) K 1
            (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine Arithmetic.BinaryForms.AlgA.CardPrimeCond_6.grpOverMemSubmodDep_3 (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (IhCases.zRange j) ^ (APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.ex r j - 1) :
      MvPolynomial (IhCases r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end RedData

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem grpOverEq_20 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithmeticAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 2)) =
      grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
          grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead -
        algebraMap K _ (residualPow p K m s₀) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2]

theorem grpOverEq_22 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithmeticAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 3)) =
      grpOver_2 p K r m IhCases.lead - grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ K' * grpOver p (arithmeticAux_2 r m) K
          (mvPolyAux_93 K r) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2, mvPolyAux_93]

end Relations

end PrimeCharPCond_44

open PrimeCharPCond_44 in
/-- 用反证法证明条件 PrimeCharPCond_44。 -/
theorem submodLinearIndependent : PrimeCharPCond_44 := by
  intro hIso mulPos_21 mulPos_20 arithmeticAllDegreesForm q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h
      δ _ hδ hO
  classical
  set I := submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)
  set liA := cardAux_10 q r s l m κ
  set w := depAux_2 p (depA 2 (m + 1))
  have hcap := powBoundAux_317 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hLinearIndependent : (liA : ℝ) + 2 * (submodAux_99 r s l m : ℕ) + 2 * (submodAux_77 s l m : ℕ) +
      (submodMaxBeta_2 q m : ℕ) * (submodAux_77 s l m : ℕ) +
      (submodAux_77 s l m : ℕ) * ((submodMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤
          4 * liA := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (submodAux_77 s l m : ℝ) ≤ (submodAux_77 s l m : ℕ) *
        ((submodMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (submodMaxBeta_2 q m),
              Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (submodAux_99 r s l m),
      Nat.cast_nonneg (α := ℝ) (submodMaxBeta_2 q m * submodAux_77 s l m)]
  have hk1Aux : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold cardAux submodMaxBeta_2
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
      grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead - algebraMap K _
          (residualPow p K m s₀) ∈ I := by
    rw [← grpOverEq_20 (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithmeticAllDegreesForm p K r m k _ 2 hk1Aux
  have hφψ : grpOver_2 p K r m IhCases.lead -
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta_2 q m * grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ∈ I := by
    rw [← grpOverEq_22 (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithmeticAllDegreesForm p K r m k _ 3 hk1Aux
  have hs : residualPow p K m s₀ ≠ 0 := (hs₀.map (residualPow p K m)).ne_zero
  have hRoot := wittVectorCoeff mulAssocMapAdd wittVector_29
  have finrankLog_3 := keySupport submodSubmod_5
  have nonnegativeLeMax : ∀ P' : psIdl K (depA 2 (m + 1)),
      P' ∈ submodAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ Pt : psIdl K (arithmeticAux_2 r m),
        grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P' -
            grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt ∈ I * smDep p (arithmeticAux_2 r m) K 1
                (liA : ℝ) ∧
          Pt ∈ smDep p (arithmeticAux_2 r m) K 1 (2 * liA : ℝ) ∧
          (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
            Pt ∈ smDep p (arithmeticAux_2 r m) K τ
              ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ
                  IhCases.beta)) ∧
          Pt ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submodAux_77 s l m} ⊔ I) *
            smDep p (arithmeticAux_2 r m) K 1 (4 * liA : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨Pt, hx, hEvalGtElim, hτ⟩ := mulPos_21 Arithmetic.BinaryForms.AlgA.depArith
        Arithmetic.BinaryForms.AlgA.depLam hRoot finrankLog_3
      Arithmetic.BinaryForms.AlgA.depSubmod primeCond_2 Arithmetic.BinaryForms.mvPolyAevalEq_2 q s l m κ r k
          hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := mulPos_20 Arithmetic.BinaryForms.AlgA.depArith Arithmetic.BinaryForms.AlgA.depLam hRoot finrankLog_3
        injectiveElimInr
      Arithmetic.BinaryForms.mvPolyAevalEq_2 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM
          P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ liA := Nat.cast_nonneg _
    refine ⟨Pt, hx, qMemDep2 (by linarith) hEvalGtElim, hτ, ?_⟩
    exact submodDepBound_2 _ (by linarith) (submodMembership_54 (K' := submodMaxBeta_2 q m)
        (G := submodAux_77 s l m)
      (g := submodAux_99 r s l m) hs (Nat.cast_nonneg _) (grpOverMemSubmodDep_9 _) (grpOverMemSubmodDep_9 _) (grpOverMemSubmodDep_9 _)
          (grpOverMemSubmodDep_9 _)
      (grpOverMemSubmodDep_9 _) grpOverMemSubmodDep_12 hEvalGtElim hzb hφψ hx hE)
  obtain ⟨n, f, univEqMemSpan, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA absoluteValueAux_13 using fun i => (univEqMemSpan i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have err14 : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNS
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => hNS ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose Pt hEvalGtElim using fun x : Fin n × S => nonnegativeLeMax _ (hIso _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → psIdl K (arithmeticAux_2 r m) :=
      fun x => f x.1 • ev K _ (aevalEq_29 p K r m) (A x.1) with starProjectionAux_2
  have hA' : ∀ x, A' x ∈ smDep p (arithmeticAux_2 r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (submodDepMembership_11 (qMemDep2 (Nat.cast_le.2 hδ) (hA x.1)))
  have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
      grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) =
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
        ev K _ (aevalEq_29 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← grpOverEq_18, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, absoluteValueAux_13 i, map_mul]
    conv_lhs => rw [← err14 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [starProjectionAux_2, Algebra.smul_def]
    ring
  have hdiff : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
      grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) -
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt x * A' x ∈
        I * smDep p (arithmeticAux_2 r m) K 1 (2 * liA : ℝ) := by
    rw [hEq34, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact submodDepBound_2 _ (by linarith) (mulMemDep_2 _ (hEvalGtElim x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => Pt (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (hEvalGtElim (e j)).2.1, (hEvalGtElim (e j)).2.2.1, (hEvalGtElim (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt x * A' x)

end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M69619 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.BinaryForms (submodAux_143 submodMaxBeta submodAux_99 totalDegreeNatDegree submodAux_77 submodMaxBeta_2 cardAux stageDegreeBound)
open Arithmetic.BinaryForms.AlgA (cardAux_10)
open Arithmetic.BinaryForms.AlgA.ArithCondCond_3 (qMemDep xMemMul depBound depMembership_4
  xMemArith finrankBound_10)

private theorem betaEq (q r s l m κ : ℕ) (τ : IhCases r → ℝ) :
    stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r) 0 =
      (submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta := by
  simp only [stageDegreeBound, Arithmetic.BinaryForms.maxBeta, maxBeta, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

/-- 用线性估计证明条件 PrimeLocalResolutionDataCond。 -/
theorem finrankBoundLeRfl : PrimeLocalResolutionDataCond := by
  intro hIso mulPos_21 mulPos_20 inverseAux_4 hOne q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ hEq34 τ hτ
  obtain ⟨-, hS2, -⟩ := finrankBound_10 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso mulPos_21 mulPos_20 inverseAux_4 q s l m κ r k hq hr hl hk p
      (ResGeo.PFC p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hEq34
  have hc : 16 * cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := by unfold cardAux_10; omega
  have hTotalLePow : (4 * cardAux_10 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * cardAux_10 q r s l m κ ≤ k by omega)
  have hN : (2 * cardAux_10 q r s l m κ : ℝ) + submodAux_99 r s l m + κ ≤
      ((cardAux 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * cardAux_10 q r s l m κ + submodAux_99 r s l m + κ ≤
        cardAux 1 q r s l m κ / 2 by omega)
  have hEvalGtElim : ∀ j, Pt j ∈ submodSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, valuationAux_91, hlead⟩ := h2 j
    refine xMemArith (j := 0) (γ := stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r))
      (qMemDep hd (by linarith)) ?_ fun _ => xMemMul le_sup_left (depBound hTotalLePow) hlead
    rw [betaEq]
    exact valuationAux_91 τ hτ
  have hy : grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
        aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) =
      grpOver_2 p (ResGeo.PFC p) r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
        grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p) (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submodAux_99 r s l m * Pt j * A j)]
  refine add_mem (xMemMul le_sup_right (depBound (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submodAux_99 r s l m * Pt j * A j =
    Pt j * (grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submodAux_99 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hEvalGtElim j))
    (qMemDep (mulDep (powDep (depMembership_4 m IhCases.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open MvPolynomial Arithmetic.AllDegreesForm.FpDual

namespace MvPolyIsHomogCond_29

theorem renameEqAeval_4 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem elimInlEq_3 (r : ℕ) : elimInl r BinaryForms.IhCases.polynomialMvPoly_4 = IhCases.polynomialMvPoly_4 := rfl

theorem elimInlEq_2 (r : ℕ) : elimInl r BinaryForms.IhCases.valuationEqSubring = IhCases.valuationEqSubring := rfl

theorem elimInlEqInlInr_2 (r : ℕ) : elimInl r BinaryForms.IhCases.inlInr_9 = IhCases.inlInr_9 := rfl

theorem elimInlEqInlInr (r : ℕ) : elimInl r BinaryForms.IhCases.inlInr_12 = IhCases.inlInr_12 := rfl

end MvPolyIsHomogCond_29

open MvPolyIsHomogCond_29 in
/-- 逐点验证条件 MvPolyIsHomogCond_29。 -/
theorem arithmeticAlg_2 : MvPolyIsHomogCond_29 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    Arithmetic.BinaryForms.AlgA.mvPolyTotalDegreeNeg K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => elimInl r y.1) Q₁, rename (fun y => elimInl r y.1) Q₂,
    rename (fun y => elimInl r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : BinaryForms.IhCases r × Fin 1 => elimInl r y.1)) hQ
  simp only [Arithmetic.BinaryForms.AlgA.mvPolyAux_63, Arithmetic.BinaryForms.AlgA.mvPolyAux_157, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, renameEqAeval_4, elimInlEq_3, elimInlEq_2, elimInlEqInlInr_2,
    elimInlEqInlInr] at hR
  have hvAux : (fun i => rename (fun y : BinaryForms.IhCases r × Fin 1 => elimInl r y.1)
      (![X (BinaryForms.IhCases.polynomialMvPoly_4, 0), X (BinaryForms.IhCases.valuationEqSubring, 0)] i)) =
      ![(X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring] := by
    funext i
    fin_cases i <;> simp [elimInlEq_3, elimInlEq_2]
  rw [hvAux] at hR
  exact hR

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.BinaryForms (submodMaxBeta cardAux submodMaxBeta_3 submodMaxBeta_5 submodMaxBeta_2)
open Arithmetic.BinaryForms.AlgA (residualPow)

namespace CardPrimeCond_9

theorem grpOverMemSubmodDep_3 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (IhCases r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : grpOver p (arithmeticAux_2 r m) K f ∈ smDep p (arithmeticAux_2 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupp.2 fun b hb => ?_
  rw [depIffSupp2.1 (grpDep (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem grpOverMemSubmodDep_14 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (psIdl K (arithmeticAux_2 r m))}
    {x f : MvPolynomial (IhCases r) K} {n : ℕ} (hx : grpOver p (arithmeticAux_2 r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    grpOver p (arithmeticAux_2 r m) K (x * f) ∈ S * smDep p (arithmeticAux_2 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (grpOverMemSubmodDep_3 f hf)

theorem totalDegreeLeAdd_2 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem finrankBound_10 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submodAux_151 q s l m κ 1 = 8 * submodMaxBeta_5 q s l m κ ∧ 24 * submodMaxBeta_5 q s l m κ ≤
        cardAux 1 q r s l m κ / 2 := by
  refine ⟨by simp [submodAux_151, submodMaxBeta_3], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold cardAux
  simp only [submodMaxBeta_3]
  set T := submodMaxBeta_2 q m + BinaryForms.submodMaxBeta_4 s l m + submodMaxBeta q s l m
  set S := submodMaxBeta_5 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end CardPrimeCond_9

open CardPrimeCond_9 in
/-- 借助整数运算证明条件 CardPrimeCond_9。 -/
theorem finrankBoundSubfield : CardPrimeCond_9 := by
  intro arithmeticAllDegreesForm hL0Aux q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := finrankBound_10 q s l m κ r hq hr
  set PFC := ResGeo.PFC p
  set depAux_5 := submodMaxBeta q s l m with hAsIdealIffVal
  set B := submodMaxBeta_5 q s l m κ with hB
  set G := submodAux_151 q s l m κ 1
  set N := cardAux 1 q r s l m κ / 2
  set c := residualPow p PFC m M
  have hc : c ≠ 0 := (hM.map (residualPow p PFC m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hL0Aux PFC r h δ G c h0 hh hc
  set a := (X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) PFC)
  set u := (C c⁻¹ ^ G : MvPolynomial (IhCases r) PFC) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (depAux_5 + δ) = a ^ depAux_5 * aeval ![a, X IhCases.valuationEqSubring] h * (u * Q₁) + a ^ G *
      (u * a ^ depAux_5 * Q₂) +
      (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * (u * a ^ depAux_5 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ depAux_5) * hE - (a ^ δ * a ^ depAux_5) * hu1
  have hB1 : depAux_5 + κ + 1 ≤ B := by rw [hAsIdealIffVal, hB, submodMaxBeta_5]
  have hk1Aux : 1 ≤ k := by omega
  have hrootsAux_8 : grpOver p (arithmeticAux_2 r m) PFC (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X
      IhCases.valuationEqSubring - C c) ∈
      submodAux_76 p PFC r m k (mvPolyWittVector_4 p PFC r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    have e : (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c :
        MvPolynomial (IhCases r) PFC) =
        map (residualPow p PFC m) (mvPolyWittVector_4 p PFC r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, mvPolyWittVector_4, mvPolyAux_33]
    rw [e]
    exact arithmeticAllDegreesForm p PFC r m k _ 4 hk1Aux
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ depAux_5).totalDegree ≤ depAux_5 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (grpOverMemSubmodDep_14 ?_ ?_) (grpOverMemSubmodDep_14 ?_ ?_)) (grpOverMemSubmodDep_14 ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := totalDegreeLeAdd_2 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hrootsAux_8)
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h3
    omega

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.BinaryForms (submodMaxBeta cardAux stageDegreeBound)

namespace PrimeGrpOverCond_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev elimInrDep_8 (r m : ℕ) (y : IhCases r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem grpOverEqMonom_3 (y : IhCases r) (N : ℕ) :
    grpOver p (arithmeticAux_2 r m) K (X y ^ N) = monomial (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [grpOver, aevalId, arithmeticAux_2, elimInrDep_8, ← pow_mul]

private theorem finsuppEqMul (y : IhCases r) (N : ℕ) (ω : IhCases r → ℝ) :
    idlEqP p ω (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natBd, arithmeticAux_2]
  push_cast
  field_simp
  ring

private theorem grpOverMembership_2 (y : IhCases r) (N : ℕ) {ω : IhCases r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    grpOver p (arithmeticAux_2 r m) K (X y ^ N) ∈ smDep p (arithmeticAux_2 r m) K ω γ := by
  rw [grpOverEqMonom_3]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]
  exact h

private theorem addBound_396 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submodMaxBeta q s l m + κ ≤ cardAux 1 q r s l m κ := by
  unfold cardAux
  have hr4 : 0 < r ^ 4 := by positivity
  have hst : submodMaxBeta q s l m + κ ≤ Arithmetic.BinaryForms.submodMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [Arithmetic.BinaryForms.submodMaxBeta_3, Arithmetic.BinaryForms.submodMaxBeta_5]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hr4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end PrimeGrpOverCond_2

open PrimeGrpOverCond_2 in
theorem addBoundOneApply : PrimeGrpOverCond_2 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : submodMaxBeta q s l m + δ ≤ submodMaxBeta q s l m + κ := by omega
  have hS := addBound_396 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨grpOverMembership_2 _ _ ?_, grpOverMembership_2 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ IhCases.polynomialMvPoly_4 ≤ Arithmetic.BinaryForms.maxBeta q r (τ ∘ elimInl r) := le_max_left _ _
    have h0 : 0 ≤ τ IhCases.polynomialMvPoly_4 := hτ _
    have hN' : ((submodMaxBeta q s l m + δ : ℕ) : ℝ) ≤ (submodMaxBeta q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [stageDegreeBound, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

namespace Arithmetic.AllDegreesForm.FpDual.AlgA

theorem arithmeticAlg : PrimeIsUnitCond :=
  mulPosUnfold Arithmetic.BinaryForms.AlgA.supportNonemptyWeightedHomog hRootZeroMem hRootZeroLeOne haveICharP submodLinearIndependent finrankBoundLeRfl
      arithmeticAlg_2
    finrankBoundSubfield addBoundOneApply

end Arithmetic.AllDegreesForm.FpDual.AlgA
end

/- P.M39488 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH

def SubmodCondCond_5 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodInjectiveCond
def SubmodCondCond_10 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14
def SubmodCondCond_19 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → ArithCond_65
def SubmodCondCond_24 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond
def SubmodCondCond_13 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodCond_18
def SubmodCondCond_4 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodCond_18 → SubmodPrimesCond
def SubmodCondCond_18 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → NumFieldFinrankCond_14
def SubmodCondCond_3 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodPminCond
def SubmodCondCond_6 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodCond_18 → ArithCond_65 →
    NumFieldFinrankCond_14 → SubmodPminCond → SubmodLocCond_3
def ArithCond_112 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCondCond → SubmodContainsSpecialLinear

end Arithmetic.E.PminBigOperatorsTheory
end

/- P.M55892 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPrimesCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

/-- 以 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) 为上界。 -/
theorem midMem {L : Type} [CRL L] (v : GeoPlace L) (x0 x1 z : L2F L) (m : ℝ≥0) (X c : ℝ)
    (hClBallMem : radius x0.negShift = X) (hX1 : radius x1.negShift = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hClBallMem ▸ valNN _
  have m0 : (0 : ℝ) ≤ m := m.2
  have opTgt : dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) ≤ 2 * m := by
    refine (v.intgIdL _ _).1.trans ?_
    rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE]
    have h : dist x0.negShift z.negShift ≤ 2 := (L2F.distBd2 v.totalRank_eq_one x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.isUnitIffEval (m • x0)) L2Pt.o = m * X := by
    rw [v.dist5, L2F.eqNeSimpEq, RMA.val3, hClBallMem]
  have ho : dist (v.isUnitIffEval (m • z)) L2Pt.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0)) L2Pt.o,
        dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0))]
  have hvol := (v.intgIdL (m • z) (m • z)).2.1
  have limTop := (v.matEqDist (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.isUnitIffEval (m • z)) = m * v.b x1 (v.isUnitIffEval (m • z)) := by
    have h := v.natAbsEqMul m 0 x1 (v.isUnitIffEval (m • z))
    rwa [L2F.natAbsEqX] at h
  rw [bs, L2F.eqNeSimpEq, RMA.val3, hX1] at limTop
  have d0 := dist_nonneg (x := v.isUnitIffEval (m • z)) (y := L2Pt.o)
  have sq : dist (v.isUnitIffEval (m • z)) L2Pt.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1))]

/-- 清除分母后证明条件 SubmodPrimesCond。 -/
theorem kposIsCoprimeZeroLeft (oneInfty2 : SubmodCond_14) (onePtD : SubmodSupportMonomCond) (submodCond_69 : SubmodCond_18) : SubmodPrimesCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have valuationBound_17 : F.SrLam (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hAlgClosId2 := oneInfty2 F (0, 1) valuationBound_17
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.stepBd2 F.E (by simpa [atTopElim] using hAlgClosId2)
  have hCardLeR : F.E.sumR = k * ρ := by simp [BinFm.Data.sumR, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.lab]; exact d.actAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq,
        Datum.suppLeUniv]
    push_cast
    ring
  dsimp only
  have hIsCoprimeOneRightEq : F.SrLam ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hKposAux := oneInfty2 F ((u : ℤ), 1) hIsCoprimeOneRightEq
  obtain ⟨powMemSubmod_2, isIntegralAux_15, -, -⟩ := onePtD F S (0, 1) hy valuationBound_17
  obtain ⟨z, sr8, -, totalDegreeEqElim, isIntegralAux⟩ := TransIsLtOne.exAlgRange d powMemSubmod_2 ((k : ℝ≥0)⁻¹)
  have hSupportMonomEqBy : BinFm.IntStep z (ρ + 1) := by
    have h := isIntegralAux _ isIntegralAux_15
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [atTopElim] using hKposAux) sr8 hSupportMonomEqBy
  have addBd2 := BinFm.addBd2 A.mass F.E.toData hk 1 (by simp) (by simpa [atTopElim] using hAlgClosId2) k (by simp)
      (by positivity) z (ρ + 1) hSupportMonomEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBd2
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have e0 : F.rHBd (0, 1) = F.E.rHBd (0, 1) := by
    simp only [Datum.rHBd, atTopElim, Int.cast_zero, Int.cast_one]
  have e1 : F.rHBd ((u : ℤ), 1) = F.E.rHBd (((u : ℤ) : ℚ), 1) := by
    simp only [Datum.rHBd, atTopElim, Int.cast_one]
  have hDistEq_12 : dist z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1)) ≤ 2 := by rw [← e0]; exact totalDegreeEqElim
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (F.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift ≤
      (F.E.h A.mass).matUnder 1 z (ρ + 1) - z.mom1 * ∑ v, (F.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans hDistEq_12) ContainsSpecialLinearPtsCondition]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((radius (F.rHBd (0, 1)).negShift / k) ^ 2 - 2 * (radius (F.rHBd (0, 1)).negShift / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.rHBd ((u : ℤ), 1))
          ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (F.rHBd ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.rHBd (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClBallMem : radius ((k : ℝ≥0)⁻¹ • F.rHBd (0, 1)).negShift = radius (F.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • F.rHBd ((u : ℤ), 1)).negShift = radius (F.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, submodCond_69 F _ _ hIsCoprimeOneRightEq valuationBound_17, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (midMem (A.pl ℓ) _ _ z m _ _ hClBallMem hX1 totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem arithmeticFilter_7 : SubmodCondCond_4 := fun _ _ _ oneInfty2 onePtD submodCond_69 => kposIsCoprimeZeroLeft oneInfty2 onePtD submodCond_69

end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPrimesCond
end
end

/- P.M11380 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodLocCond_3
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

/-- 改写后证明 let EsImpl。 -/
theorem sEval (resAux_25 : NeZeroSubmodCond_5) (resAux_22 : NeZeroSubmodCond_4) (submodCond_68 : SubmodCond_29) (hCA : NumFieldFinrankCond_14)
    {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (hAddLePmin : 2 * k + 8 ≤ S.pmin)
    (hint : SubMem (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26 : ∀ (g : sgEquiv) E, ZMod2 ((P : ℕ) ^ n) (submodAux_21 g Z) E p →
        dist (A.reduceFil P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hred : dist (A.reduceFil P (F.rHBd s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P
        (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (hE : ZMod2 ((P : ℕ) ^ n) Z E (p - π')) :
    let EsImpl := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := radius (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ cPair (A.reduceFil P (F.rHBd s)) (S.ζ P EsImpl a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFil P (F.rHBd s)) (S.ζ P EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius (A.reduceFil P (F.rHBd s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.reduceFil P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := resAux_25 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := resAux_22 ((P : ℕ) ^ n) _ (submodAux_21 (F.g v) Z) _ (p - π') π' h1 (submodCond_68 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := subgroupEquiv_26 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.lab v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.srScale2 k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.reduceFil P (F.E.z v)) (A.reduceFil P (F.rHBd s))
    (S.lam3 P hP) (S.cbA P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd hu hred

theorem isUnitZMod_2 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

/-- 逐步推得条件 SubmodCondCond_6。 -/
theorem arithmeticFilter_6 : SubmodCondCond_6 := by
  intro hV hW hR _ _ _ _ hCA injectiveAlgebraMap_26
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, -, -, resAux_25, hRes_10, -,
      submodCond_68, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hRes_9, -, hRes_7, -⟩ := hW
  obtain ⟨-, -, -, -, -, transferAux_6, -, -, -, transferAux_5, -, -, transferAux_7, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmAux ep3 hT
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmAux
  intro δ μ m'
  have h1 := transferAux_7 S Z (fun P E => S.ζ P E a) y e p m hrep (transferAux_5 S a).1 hLoc
  have h2 := injectiveAlgebraMap_26 F S s T ep3 hLogEqLogLeLog_2 hT
  obtain ⟨B, hB, hgood⟩ := hRes_9 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHt8 E' hEImpl => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHt8
    obtain ⟨E, hE, rfl⟩ := hRes_10 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (isUnitZMod_2 P n s.2 hnd) hEImpl
    have hc := sEval resAux_25 resAux_22 submodCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    show dist (A.reduceFil P ((k : ℝ≥0)⁻¹ • F.rHBd s)) _ ≤ _
    rw [AGG.resE]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      hRes_7 S _ _ (hRes_9 S _ _ _ _ ⟨B, hB', hgood⟩ hF) hcard
    have hc := sEval resAux_25 resAux_22 submodCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    obtain ⟨c1, -, c3A⟩ := hc
    have submodSpanAux_53 := (resAux_25 _ Z E (p - π') α γ s.2 s.1 hE hαγ (isUnitZMod_2 P n s.2 hnd)).1
    obtain ⟨EsImpl, hUpdate_14⟩ : ∃ EsImpl, EsImpl = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hUpdate_14] at submodSpanAux_53 c1
    have hr : radius (S.ζ P E a) = valLtOne S a 0 := (transferAux_6 S P E a a hP hE.1).2.1
    have hrs := (transferAux_6 S P _ a a hP submodSpanAux_53).2.1
    have spanUniv_33 := (S.lam3 P hP).mean _ a submodSpanAux_53
    have hip := L2F.matE23 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P (F.rHBd s))
        (S.ζ P EsImpl a)
    rw [spanUniv_33, mul_zero, sub_zero] at hip
    have e2 : radius (A.reduceFil P (F.rHBd s)).negShift = radius (F.rHBd s).negShift := by
      rw [← ResGeo.Lift.res6, AGG.res3]
    rw [hr] at c1 c3A
    refine ⟨c1.trans ?_, (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((matLeMul _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (L2F.rBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (valNN _)
    · rw [← AGG.res3 P (F.rHBd s)]
      exact c3A

end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodLocCond_3
end
end

/- P.M13151 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.Datum
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

theorem castAux_19 : SubmodCond_14 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [atTopElim] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = matZ ℚ (PrimesMass.exMvIdeal (N v)) := by rw [F.E.cast v, F.exIsFac v]
  have hl := PrimesMass.mul160 F.E.toData hg s.1 s.2
  change F.E.toData.degNeEval v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem castAux_25 : SubmodCondCond_10 := fun _ _ _ => castAux_19

theorem smEqZ {σ : Type} [DecidableEq σ] (Z : σ → sm16) (α γ : σ) : sm42 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [sm42]
  · simp [sm42, Function.update_of_ne h]

/-- 分情况证明条件 SubmodInjectiveCond。 -/
theorem keySubgroupEquiv (hV : SubmodCondZSubmod) : SubmodInjectiveCond := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, primesCond_5,
      botAux_3, hEx⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (sm42 Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := botAux_3 Z z π hC α γ hαγ (N v)
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have hexpAux := Real.exp_pos (z γ - z α)
    have h2 := primesCond_5 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right aevalAux_81 hexpAux.le])
    obtain ⟨g, hg⟩ := hEx Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose g0A hg0 using key
  let g : Fin k → sgEquiv := fun v => if N v = 0 then 1 else g0A v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : AGG.SuppDeg A k :=
    { g := fun v => matZ ℚ (PrimesMass.exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v w hvw e => hvw (hinj (by
        simp [matZ] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TransIsLtOne.mapTopBot (A := A.toGsGeo) hint (g v)
      exIsFac := fun v => PrimesMass.exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.valStrictBd (g v)
      H := H
      bound := fun v => by
        unfold maxAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => ite_eq_left h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  -- 按条件 h 是否成立分支。
  by_cases h : N v = 0
  · have e : g v = 1 := ite_eq_left h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [eventProb]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, smEqZ]
    change eventProb (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [eventProb] using h0
  · have e : g v = g0A v := ite_eq_right h
    rw [e]
    exact hg0 v

theorem arithmeticFilter_4 : SubmodCondCond_5 := fun hV _ _ => keySubgroupEquiv hV

end Arithmetic.E.PminBigOperatorsTheory.WinWt.Datum
end
end

/- P.M07680 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPminCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

theorem sumEqMul_6 {A : AGG} (d : ArakDeg A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.actAbsEq (F.g v)⁻¹ (F.E.fin v)
    rw [F.lab v] at e ⊢
    have back : A.toGsGeo.actFil (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem mulEq_120 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') :
    (F.E.sumR : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

/-- 逐步推得条件 SubmodCondCond_3。 -/
theorem completionEqGoodReduction : SubmodCondCond_3 := by
  intro _hV hW fibreAux_2 backAux_2 hPresheafEq_2
  obtain ⟨-, -, -, -, -, -, -, -, -, primesCard, -, -, filterLeDivIff, filterPrimes_3, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hok hH hT
  obtain ⟨-, hs2Aux, elimNode⟩ := hok
  obtain ⟨evalA2, hEvalCompletionEq_2, hEvalCompletionEq, completionE⟩ := S.hA.goodReduction F.E
  have hCardLeR : (F.E.sumR : ℝ) = k * ρ := mulEq_120 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, evalA2 P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.suppLeUniv S := by
    intro t
    refine (hEvalCompletionEq t).trans (le_of_eq ?_)
    rw [hCardLeR, sumEqMul_6 d F, F.diteEqLeftConstEq]
    unfold Datum.suppLeUniv
    ring
  have m1 := filterLeDivIff S evalA2 (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) S.η hEvalCompletionEq_2 S.hValuePos_2 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hs2Aux) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have diffExp : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul aevalAux_81 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a4A := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have prodEqMul := filterPrimes_3 S s.2 T hs2Aux (by push_cast; exact hb2)
  have maxLeMaxRightMap := primesCard S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => filterPrimes_3 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimNode v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨B1A, c1, h1⟩ := m1
  obtain ⟨B2A, c2, h2⟩ := prodEqMul
  obtain ⟨MatDet, c3A, h3⟩ := maxLeMaxRightMap
  refine ⟨B1A ∪ B2A ∪ MatDet, ?_, ?_⟩
  · have u1 := Finset.card_union_le (B1A ∪ B2A) MatDet
    have primrecGtUnpair := Finset.card_union_le B1A B2A
    have hc : ((B1A ∪ B2A ∪ MatDet).card : ℝ) ≤ B1A.card + B2A.card + MatDet.card := by
      have : (B1A ∪ B2A ∪ MatDet).card ≤ B1A.card + B2A.card + MatDet.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at c3A
    calc ((B1A ∪ B2A ∪ MatDet).card : ℝ) ≤ B1A.card + B2A.card + MatDet.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hB2⟩, frameAux_3⟩ := hB
    have q1A : evalA2 P ≤ S.η := h1 P hP hB1
    obtain ⟨q2A, -⟩ := h2 P hP hB2
    have q3A := h3 P hP frameAux_3
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => q2A ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (q3A v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨b1A, b2A⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have opTgt := PrimesMass.distRes F.E F.exIsFac P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((completionE P E' red).2 s off).trans (by
        rw [hCardLeR]
        exact mul_le_mul_of_nonneg_left q1A (by positivity))) hinj hP2 hP1
    exact ⟨q2A, hinj, hP1, Real.le_sqrt_of_sq_le opTgt⟩

end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPminCond
end
end

/- P.M07946 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH

/-- 化简后得到条件 SubmodCondCond。 -/
theorem offData_2 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_79 : SubmodCondCond_5)
    (argumentAux_89 : SubmodCondCond_10)
    (argumentAux_70 : SubmodCondCond_19)
    (argumentAux_76 : SubmodCondCond_24)
    (argumentAux_63 : SubmodCondCond_13)
    (argumentAux_61 : SubmodCondCond_4)
    (argumentAux_75 : SubmodCondCond_18)
    (argumentAux_78 : SubmodCondCond_3)
    (argumentAux_82 : SubmodCondCond_6) :
    SubmodCondCond := by
  have keySubgroupEquiv : SubmodInjectiveCond := argumentAux_79 hV hW hR
  have castAux_19 : SubmodCond_14 := argumentAux_89 hV hW hR
  have mulSubSumSubDistrib : ArithCond_65 := argumentAux_70 hV hW hR
  have offData : SubmodSupportMonomCond := argumentAux_76 hV hW hR castAux_19
  have hsDistNonneg : SubmodCond_18 := argumentAux_63 hV hW hR castAux_19
  have kposIsCoprimeZeroLeft : SubmodPrimesCond := argumentAux_61 hV hW hR castAux_19 offData hsDistNonneg
  have dsimpZMod : NumFieldFinrankCond_14 := argumentAux_75 hV hW hR
  have resAux_2 : SubmodPminCond := argumentAux_78 hV hW hR castAux_19 offData
  have hCastEq_2 : SubmodLocCond_3 := argumentAux_82 hV hW hR castAux_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resAux_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem arithmeticAux_149 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) (hF : SubmodCondCond)
    (argumentAux_65 : ArithCond_112) : ArithCond_74 :=
  argumentAux_65 hV hW hR hF

end Arithmetic.E.PminBigOperatorsTheory
end

/- P.M62913 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.MassSqrtSqTheory
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

theorem powEqRange_2 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.saMvP (atTopElim t)) :
    radius (F.rHBd t).negShift ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.sumR), FMS.rank (F.E.sections (e + 1)) -
        (2 * F.E.sumR + 1) * ∑ v, (F.E.z v).mom1 - F.E.sumR * (F.E.sumR + 1) * A.M.mass -
        (∑ v, (F.E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum F.E.toData ht.1
  have b := BinFm.Data.sum3 F.E.toData ht.1
  rw [BinFm.Data.stepVarEq F.E.toData ht] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2F.pow3 hm, Datum.rHBd]
  rw [b]
  linarith

theorem hsDistNonneg (oneInfty2 : SubmodCond_14) : SubmodCond_18 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ radius (F.rHBd s).negShift := dist_nonneg
  have n2A : 0 ≤ radius (F.rHBd s').negShift := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq n2A, powEqRange_2 F s (oneInfty2 F s hs),
      powEqRange_2 F s' (oneInfty2 F s' hs')]

theorem arithmeticFilter_5 : SubmodCondCond_13 := fun _ _ _ oneInfty2 => hsDistNonneg oneInfty2

end Arithmetic.E.PminBigOperatorsTheory.WinWt.MassSqrtSqTheory
end
end

/- P.M81860 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.NumFieldFinrankCond_14
open Arithmetic.E.PminBigOperatorsTheory

theorem formMonic : SubmodCondCond_18 := fun _ _ _ => WinWt.CoeIntIsUnitIffIsCoprimePrimeIffTheory.dsimpZMod

end Arithmetic.E.PminBigOperatorsTheory.WinWt.NumFieldFinrankCond_14
end

/- P.M01980 -/
section
open scoped NNReal BigOperators

namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeSumSumFilterTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

theorem inrLeMul (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, subMemL a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Ultralimits.subMemL
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMemL a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (inrLeMul n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mulSubSumSubDistrib : ArithCond_65 := by
  intro n κ a a' hκ ilImpl
  simp only [matEqRange]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (subMemL a l : ℝ) - subMemL a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (ilImpl l).1)
  have h1 : ∀ l ∈ Finset.range n, (subMemL a l : ℝ) - subMemL a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (ilImpl l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((subMemL a l : ℝ) - subMemL a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

/-- 用线性估计证明条件 SubmodSupportMonomCond。 -/
theorem offData (hoff : SubmodCond_14) : SubmodSupportMonomCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.saMvP (atTopElim s) := hoff F s hs
  have dEqAdd : F.E.sumR = k * ρ := by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨AGG.imSubset F.E.toData F.E.fin (atTopElim s), ?_, ?_, ?_⟩
  · have h := IsCoprimeInt.oneInfty F.E off
    rw [dEqAdd] at h
    exact h
  · show (F.E.rHBd (atTopElim s)).mom1 = k * y.mom1
    rw [IsCoprimeInt.sum3 F.E off]
    have e : ∀ v, (F.E.z v).mom1 = y.mom1 := fun v => by
      rw [F.lab v]
      exact GsGeo.sgMatEq A.toGsGeo (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.clsA F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actAbsEq (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dEqAdd,
        F.diteEqLeftConstEq] at h
    show d.D (F.E.rHBd (atTopElim s)) ≤ _
    unfold Datum.suppLeUniv
    push_cast at h ⊢
    linarith

end Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeSumSumFilterTheory
end

/- P.M60837 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodSupportMonomCond
open Arithmetic.E.PminBigOperatorsTheory Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeSumSumFilterTheory

theorem arithmeticFilter_8 : SubmodCondCond_19 := fun _ _ _ => mulSubSumSubDistrib

theorem offData_3 : SubmodCondCond_24 := fun _ _ _ hoff => offData hoff

end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodSupportMonomCond
end

/- P.M46179 -/
section
namespace Arithmetic.E.InlH

/-- 化简后得到条件 HeightTransferSubmodCond。 -/
theorem arithmeticFilter_2 : HeightTransferSubmodCond :=
  transferHeightTransfer_2 arithmeticElimInr arithmeticAux_83
    WinWt.FamA.unfoldFam_2
    WinWt.FamA.unfoldFam_3
    WinWt.FamA.unfoldFam
    WinWt.HtTransferA.transferAux_3
    WinWt.SubmodPrimesCond_2.hEHu
    WinWt.EqSelfIffTrueSqrtEqZeroTheory.gramKeyUnfold
    WinWt.EqSelfIffTrueSqrtEqZeroTheory.keyUnfold_2
    WinWt.ArithInlCondCond_3.arithmeticInlCond_5
    WinWt.SubmodSizesCond_2.hCompAux_2
    WinWt.SubmodSizesCond.hcardAux_2
    WinWt.DistLeMulMassTheory.liftResDistTriangle_2
    WinWt.DistLeMulMassTheory.liftResDistTriangle
    WinWt.SubmodSubgroupEquivCond_6.submodEEq
    WinWt.SubmodSubgroupEquivCond_6.arithmeticInlCond_6
    WinWt.DistLeMulMassTheory.distTriangle_2
    WinWt.DistLeMulMassTheory.distTriangle_4
    WinWt.DistLeMulMassTheory.distTriangle_3
    WinWt.SubmodPrimesCond_3.hBCard_2
    WinWt.SubmodCond_34.arithmeticInlCond_9
    WinWt.SubmodCond_34.mHy_4
    WinWt.HCompMeanTheory.lamMean
    WinWt.HCompMeanTheory.hCompHE
    WinWt.UnitSpecIsUnitOfDvdUnitTheory.castAbs
    WinWt.UnitSpecIsUnitOfDvdUnitTheory.castAbs_2
    WinWt.SubmodFamCond_2.hyDist
    WinWt.HCompMeanTheory.dsimpResEq
    WinWt.SubmodFamCond_2.mHy_3
    WinWt.SubmodFamCond_2.mAddGt
    WinWt.HCompMeanTheory.dsimpDist
    WinWt.SubmodPrimesCond_4.arithmeticInlCond_4
    WinWt.SubmodMCond.mHy_2
    WinWt.SmH.arithmeticInlCond_8
    WinWt.SmH.arithmeticInlCond_7

theorem arithmeticArithFilter : ArithInlCondCond_2 :=
  arithmeticInlCond arithmeticElimInr arithmeticAux_83 arithmeticFilter_2 WinWt.PowSqLe.hclosureHcard WinWt.PowSqLe.arithmeticInlCond_3

end Arithmetic.E.InlH
end

/- P.M67426 -/
section
section

open scoped NNReal
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits APF.PPM APF.PPM.SideWindows
open Arithmetic.E.LeIffPrimes (srMem lePrimes PrimesResErr)
open APF.Ultralimits.BddDeg (cardLI)

theorem existsLam_3 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : ResGeo.ExpSr W n η Λ} (h : LamCond_5 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, ResGeo.window η l ⊆ PPM.windowRange p)
    (card : Λ.card * ResGeo.winMass η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, ResGeo.hiEnd η l ≤ lam) :
    ∃ (ζ' : BotCases W n) (ξ : SubmodZModCarrier W n),
      PrNeZeroSide η Λ lam ζ' (limNe 𝒥) ∧ ModuleRealization ζ' ξ (zetaA η Λ) lam := by
  obtain ⟨ζ', ξ, lam3, cont, opTgt⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨lam3, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((opTgt E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem ModuleRealization.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : BotCases W n} {ξ finIdx : SubmodZModCarrier W n} (h : ModuleRealization ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @finIdx = @ξ) : ModuleRealization ζ' finIdx κ lam := by
  subst hζ hξ
  exact h

/-- 构造满足素数条件的 ζ、ζ'。 -/
theorem primesRes_2 {A : AGG} {d : ArakDeg A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * srMem t < 1 - θ)
    (range : t ^ b ≤ J) (hJA : 2 ≤ J)
    (matNeZero : Arithmetic.Reg.resLog d (fun p _ _ _ 𝒥 => LamCond_5 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.res P) n),
      PrimesResErr d b C J t (cardLI θ (srMem t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem t) (cardLI θ (srMem t) (t ^ b)) (lePrimes b t) (ζ' P) (ζ P) ∧
        ModuleRealization (ζ' P) (ξ P) (zetaA (srMem t) (cardLI θ (srMem t) (t ^ b))) (lePrimes b t) := by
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
  have hAddBd17 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let StepH (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ hComapSubmodEq_2 hcont using fun (P : Nat.Primes) (h : StepH P) =>
    existsLam_3 (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowSubset h0 h1 hη existsCongr hlowAux (hAddBd17.trans h.1)) (cardBd21 h0 h1 hη existsCongr)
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
  · refine (hComapSubmodEq_2 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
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

private theorem castNonnegLe {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.containsSpecialLinearLog.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem powBoundAux_865 {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.containsSpecialLinearLog.hBBd2
  exact (pow_le_pow_right₀ (by linarith [castNonnegLe W]) (by omega)).trans W.containsSpecialLinearLog.hPowLeJ_3

/-- 以 (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 为上界。 -/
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
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) hZModEq_12
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * BddDeg.idealNeZero J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 := by linarith

/-- 逐步推得 0 ≤ W.srCard2 等条件。 -/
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

/-- 选取 S 使 PowSqLe S W.b W.J W.t。 -/
theorem sizesEqSubringMembership (sizes7 : ExpBd) (isInt182 : LeIffPrimes.PrimesMonomial6) (sizes6 : LeIffPrimes.Primes3)
    (hZImpl : LeIffPrimes.SrMemSm) (hK : LeIffPrimes.SrMem)
    {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : PrimesPmin d n, PowSqLe S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primes5 W.J ∧ S.κ' = PPM.zetaA (srMem W.t) W.Λ ∧ S.lam = (lePrimes W.b W.t : ℝ≥0) := by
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
        ∀ P ∈ primes5 W.J, P ∉ B → ∃ E,
          ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧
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
  obtain ⟨hcard, hIcoInclusion⟩ := sizes7 W.J hPowEqBy_246 suppLeLog hUnivGtGood
  have hsub : primes5 W.J \ suppLeLog ⊆ primes5 W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primes5 W.J \ suppLeLog
    pmin := ⌈W.J ^ 10⌉₊
    real18 := 11 * W.t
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
    srScale2 := W.srCard4
    cbA := fun P hP => (sizes6 W).1 P (hsub hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg ht0Aux 2) (h𝔖 z hz).1
    hEvenA := W.srMem7
    hL := W.srMem2
    logAck := W.srCard2
    eL := W.srCard
    real26 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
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
      real18 := rfl
      c₀ := hB.hPowBd14.2.2
      lam := NNReal.coe_natCast _
      zilberHeights := ?_
      eXA := ?_
      srScale2 := ?_
      hEvenA := Nat.floor_le (pow_nonneg ht0Aux _)
      hL := rfl
      logAck := ?_
      eL := ?_
      real26 := ⟨by positivity, le_rfl⟩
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

/- P.M64945 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH

def ArithCond_106 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodSubgroupEquivCond_4
def ArithCond_113 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → MetricSpaceMulActionCond
def ArithCond_85 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubgroupEquivDisjointCond
def ArithCond_108 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodSubgroupEquivCond_4 → MetricSpaceMulActionCond → SubgroupEquivDisjointCond →
    SubgroupEquivCardCond
def SubmodCondCond_15 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → ArithCond_81
def SubmodCondCond_16 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubgroupEquivCardCond → SubgroupEquivCond
def SubmodCondCond_23 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → NeZeroSubmodCond_3
def SubmodCondCond_21 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodSubgroupEquivCond_7
def SubmodCondCond_7 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodPrimesCond_5
def SubmodCondCond_8 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_42
def SubmodCondCond_11 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_26
def SubmodCondCond_12 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodDistCond
def SubmodCondCond_27 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_24
def ArithCond_92 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodLipschitzWithCond

end Arithmetic.E.UnivFilterH
end

/- P.M34584 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH

theorem negAddRevEq_3 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

theorem dependsOnAux_10 {Γ : Type} {E : MSS → Γ} {J J' : Finset MAI} (h : DependsOn E (J : Set MAI))
    (hJA : J ⊆ J') :
    DependsOn E (J' : Set MAI) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hJA (Finset.mem_coe.1 hi)))

theorem val6 {ι : Type} (W : Finset ι) (q : ι → Finset MAI → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset MAI, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hJA⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hJA
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem xLeSqrt_3 {X r D δ : ℝ} (hClBallMem : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hAddNeZero : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hAddNeZero 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hClBallMem hB two_ne_zero).1 hsq

theorem powEqDist {A : AGG} (g : sgEquiv) (y : A.M.F) :
    radius (APF.RMA.box y (g • y)).negShift ^ 2 = 4 * radius y.negShift ^ 2 - dist y (g • y) ^ 2 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hnm : radius (g • y).negShift = radius y.negShift := CastSeparable.isoEqEq3 g y
  have spanUniv_33 : (g • y).mom1 = y.mom1 := GsGeo.sgMatEq A.toGsGeo g y
  have e1 := RMA.powEqMat y.negShift (g • y).negShift
  have e2 := RMA.intIoi y.negShift (g • y).negShift
  have e3A : dist y (g • y) ^ 2 = dist y.negShift (g • y).negShift ^ 2 := by
    rw [L2F.distE12 hm y (g • y), spanUniv_33]; ring
  rw [← negAddRevEq_3]
  rw [hnm] at e1 e2
  linarith

/-- 用反证法证明条件 SubgroupEquivCardCond。 -/
theorem heightTransferHlocMon (hR : HeightTransferSubmodCond) (hX : SubmodSubgroupEquivCond_4) (hD : MetricSpaceMulActionCond) (hF : SubgroupEquivDisjointCond) : SubgroupEquivCardCond := by
  classical
  have hT : HtTransferA := hR.2.2.2.1
  have hlocMon : SubgroupEquivSupportMonom := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m finrankLog_3 withTopAux_4 he hAddLeFoldl
  obtain ⟨onePtD, cAux_3, hDy⟩ := id finrankLog_3
  have transferAux_4 : ∀ g : sgEquiv, S.SmH (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hlocMon d y S.ratFuncSubmodule g onePtD cAux_3
    exact (show A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) S.ratFuncSubmodule ∧ d.D (g • y) ≤
        S.TrdegOverCondition from ⟨a, b, c.le.trans hDy⟩)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have algMap147 : ∀ (P : Nat.Primes) (k : sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y :=
      fun P k => A.res5 P k y
  obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
  obtain ⟨N₀, hN₀⟩ := val6 S.W (fun P J => P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧ (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧
      dist (A.reduceFil P y) w ≤ e)
    (fun P J J' hJA hq hP => by
      obtain ⟨Γ, E, w, hE, hrestA⟩ := hq hP
      exact ⟨Γ, E, w, dependsOnAux_10 hE hJA, hrestA⟩)
    (fun P hP => by
      by_cases logHt8 : P ∈ B1A
      · exact ⟨∅, fun h => absurd logHt8 h⟩
      · obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := h1 P hP logHt8
        obtain ⟨J, hJA⟩ := overIndep_2.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hJA, overIndep_2, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset MAI) : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧
      (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e := fun P hP logHt8 => by
    obtain ⟨Γ, E, w, hE, hrestA⟩ := hN₀ P hP logHt8
    exact ⟨Γ, E, w, dependsOnAux_10 hE Finset.subset_union_right, hrestA⟩
  obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hd1Aux : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hsub1Impl : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have oneInfty2 : DisjointRenamingCond I g := by
    unfold DisjointRenamingCond; exact ⟨(I ∪ N₀) \ I ∪ K', hd1Aux, (ResGeo.EquivPermH.renaming hEx).1⟩
  obtain ⟨g', N', hNN', hfarAux, homMove⟩ := hF y onePtD (I ∪ N₀)
  obtain ⟨MatDet, frameAux_3, h3⟩ := hT S y (g' • y) finrankLog_3 (transferAux_4 g')
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B1A ∪ MatDet := by
    by_contra hno
    push Not at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ B1A ∪ MatDet from fun P hP => hno P hP)
    have hc2Aux := Finset.card_union_le B1A MatDet
    have hc : (S.W.card : ℝ) ≤ B1A.card + MatDet.card := by exact_mod_cast hc1.trans hc2Aux
    have h0 : (0 : ℝ) ≤ MatDet.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at logHt8
  obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN P hPW logHt8.1
  obtain ⟨-, -, lamAux_82, -⟩ := h3 P hPW logHt8.2
  rw [algMap147 P g'] at lamAux_82
  have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl (dependsOnAux_10 primesAux_23 hsub1Impl) hEx overIndep_2
  have hIndepEqHNN : Indep (moveVar g' E) E := ResGeo.indepA (homMove E primesAux_23) primesAux_23 hNN'.symm
  have heq := hD E w g g' hfix hGDivisibility.1 hIndepEqHNN
  have hlip : dist (A.reduceFil P y) (A.reduceFil P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.distBd3 P).dist_le_mul y (g • y)
  rw [algMap147 P g] at hlip
  have a1 := dist_triangle4 w (A.reduceFil P y) (g • A.reduceFil P y) (g • w)
  have a2 := dist_triangle4 (A.reduceFil P y) w (g' • w) (g' • A.reduceFil P y)
  have b1A := dist_smul g (A.reduceFil P y) w
  have b2A := dist_smul g' w (A.reduceFil P y)
  have b3A := dist_comm w (A.reduceFil P y)
  have hd' : Real.sqrt 2 * radius y.negShift ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * radius y.negShift := mul_nonneg (Real.sqrt_nonneg _) (RMA.valNN _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hfarAux, mul_pow, hs]
  have hchain : Real.sqrt 2 * radius y.negShift - (4 * e + S.algIndepEqZero) ≤ dist y (g • y) := by linarith
  have hnorm : radius (APF.RMA.box y (g • y)).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) :=
    xLeSqrt_3 (RMA.valNN _) (RMA.valNN _) (by linarith) dist_nonneg
        (powEqDist g y) hchain
  obtain ⟨B2A, hB2, h2⟩ := hT S y (g • y) finrankLog_3 (transferAux_4 g)
  refine ⟨g, oneInfty2, hnorm, ?_⟩
  unfold SmBd2 PrimesPmin.EvalGtNcard
  refine ⟨B1A ∪ B2A, ?_, fun Q hQ hQLeB => ?_⟩
  · have hc := Finset.card_union_le B1A B2A
    have hc' : ((B1A ∪ B2A).card : ℝ) ≤ B1A.card + B2A.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQLeB
    obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN Q hQ hQLeB.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQLeB.2
    rw [algMap147 Q g] at h2b
    have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl (dependsOnAux_10 primesAux_23 hsub1Impl) hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g E) E, (APF.RMA.box w (g • w)), hGDivisibility.2, fun h hh => ?_, ?_⟩
    · have hA : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h E = E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show moveVar g⁻¹ (moveVar h (moveVar g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (APF.RMA.box w (g • w)) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.res Q) h w (g • w)
        _ = (APF.RMA.box w (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q (APF.RMA.box y (g • y))) (APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y)) (APF.RMA.box w (g • w))
      linarith

theorem arithmeticFilter_3 : ArithCond_108 := fun _ _ hR hX hD hF => heightTransferHlocMon hR hX hD hF

end Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
end
end

/- P.M99027 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.Indep
open APF APF.ResGeo Arithmetic.E.UnivFilterH

def elimBound_3 (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) (ω : MSS) : MSS :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem elimBoundEq_20 (I : Finset MAI) (ω : MSS) : elimBound_3 I (smSz I ω) ω = ω :=
  funext fun n => by
    unfold elimBound_3
    split_ifs with h
    · rfl
    · rfl

theorem elimBoundEq_19 {I : Finset MAI} {t : (n : I) → Fin (CoordAlph.size (n : MAI))} {ω : MSS}
    (h : smSz I ω = t) :
    elimBound_3 I t ω = ω := h ▸ elimBoundEq_20 I ω

theorem dependsOnGtElimBound {Γ : Type} {E : MSS → Γ} {I K : Finset MAI}
    (hE : DependsOn E ((I ∪ K : Finset MAI) : Set MAI))
    (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    DependsOn (fun ω => E (elimBound_3 I t ω)) (K : Set MAI) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold elimBound_3
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem submodSizePos (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    0 < eventProb (fun ω => smSz I ω = t) :=
  ExpDep.valPos22 ((ExpDep.locSmSz I).comp (· = t)) (ω := extendZero I t)
      (ExpDep.smSzEqX I t)

/-- 逐步推得条件 SubmodSubgroupEquivCond_4。 -/
theorem disjointMonoRight : SubmodSubgroupEquivCond_4 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK : Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hGDivisibility : moveVar g (smSz I) = smSz I :=
    ResGeo.Renaming.zId2 (ResGeo.EquivPermH.renaming hex).1 hDisjointEqDisjointUnionRight.symm
        (ExpDep.dependsSz I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (fun ω => E (elimBound_3 I t ω) = b) (K : Set MAI) := fun b t =>
    ExpDep.dependsOn3 (dependsOnGtElimBound hDepPos_3 t) (ExpDep.dependsGt _ (· = b))
  have integralClosureAdjoin : ∀ (a : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (moveVar g fun ω => E (elimBound_3 I t ω) = a) (K' : Set MAI) := fun a t => by
    have := ResGeo.EquivPermH.dependsOn4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (elimBound_3 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have algebraicClosureAux_18 : ∀ t : (n : I) → Fin (CoordAlph.size (n : MAI)),
      DependsOn (fun ω => smSz I ω = t) (I : Set MAI) := fun t =>
    ExpDep.dependsOn3 (ExpDep.dependsSz I)
        (ExpDep.dependsGt _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => E (elimBound_3 I t ω) = b) = eventProb (fun ω => E ω = b) := fun b t => by
    have h1 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => E ω = b) * eventProb (fun ω => smSz I ω = t) :=
      hind.2.2 b t
    have h2 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => smSz I ω = t) * eventProb (fun ω => E (elimBound_3 I t ω) = b) := by
      rw [← ExpDep.mul115 (algebraicClosureAux_18 t) (hB b t) hIK]
      exact ExpDep.propextSmEq fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [elimBoundEq_19 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [elimBoundEq_19 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (submodSizePos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t) * (eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b)) :=
                 fun a b t => by
    have hDependsOnEqLoc : DependsOn (fun ω => E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)
        ((K ∪ K' : Finset MAI) : Set MAI) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (integralClosureAdjoin a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t ∧ (E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)) := by
      refine ExpDep.propextSmEq fun ω => and_congr_right fun x => ?_
      have x' : smSz I (g.1.symm ω) = t := (congrFun hGDivisibility ω).trans x
      have s1 : (moveVar g E ω = a) ↔ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (elimBound_3 I t (g.1.symm ω)) = a
        rw [elimBoundEq_19 x']
      rw [s1, elimBoundEq_19 x, and_comm]
    rw [e1, ExpDep.mul115 (algebraicClosureAux_18 t) hDependsOnEqLoc hDisjointEqDisjointUnionRight,
      ExpDep.mul115 (hB b t) (integralClosureAdjoin a t) hKInclusion.symm,
      locE2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProb fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => moveVar g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.locA g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have valLtOne7 : ∀ a b : Γ, eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) =
      eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b) := fun a b => by
    rw [← ExpDep.sum27 (ExpDep.locSmSz I) (hLoc a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      ExpDep.iccEqW (ExpDep.locSmSz I) fun _ => Finset.mem_univ _, one_mul]
  have sr22 : ∀ a : Γ, eventProb (fun ω => moveVar g E ω = a) = eventProb (fun ω => E ω = a) := fun a =>
    locE2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locA g, hind.1, fun a b => by rw [valLtOne7, sr22]⟩,
    (hind.1.locA g).evalEqZero hind.1, ExpDep.locSmSz I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b) ∧ smSz I ω = t) =
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExpDep.propextSmEq fun ω => by rw [Prod.ext_iff, and_comm]
  have e3A : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b)) =
      eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExpDep.propextSmEq fun ω => Prod.ext_iff
  rw [e2, e3A, triple, valLtOne7, mul_comm]

/-- 逐点验证条件 MetricSpaceMulActionCond。 -/
theorem locAux_39 : MetricSpaceMulActionCond := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExpDep.locA6 h1.2.1 g c).trans (ExpDep.locA6 h1.2.1 g' c).symm
  obtain ⟨γ, hSubMemIdeal_2, vecVec⟩ := ExpDep.residualEqLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExpDep.extIffHE h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ vecVec
  have hk : moveVar (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hSubMemIdeal_2 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hCardLeG_3 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hCardLeG_3]

theorem arithmeticCond_31 : ArithCond_106 := fun _ _ => disjointMonoRight

theorem locAux_31 : ArithCond_113 := fun _ _ => locAux_39

end Arithmetic.E.UnivFilterH.WinWt.Indep
end
end
