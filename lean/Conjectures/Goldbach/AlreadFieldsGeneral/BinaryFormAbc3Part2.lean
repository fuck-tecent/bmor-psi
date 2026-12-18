import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives2
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry2
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials4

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

/- P.M35069 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond.AlgA (depAevalEq_2)
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明属于smDep。 -/
private theorem wittVectorMemSubmDep (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittVector_14 p K r m g₀ θ v).coeff 0 ∈ smDep p (arithAux_2 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aevalId p (arithAux_2 r m) K l).coeff 0 ∈ smDep p (arithAux_2 r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.aevalEqMemDep (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring).coeff 0 -
      C ((θ u).coeff 0) * (aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4).coeff 0 ∈ smDep p (arithAux_2 r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mulDep (Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depMembership_5 ((θ u).coeff 0)) (hu _))
  have hprodA := Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond_9.prodMemDep_3 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprodA
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVector_14, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depBound ?_
    (mulDep (Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depMembership_5 (g₀.coeff 0)) hprodA)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpmAux.le
/-- 由线性关系推出该结论。 -/
theorem wittVectorCoeff (hP : PrimeWittVectorCond_14) (hH : PrimeMvPolyCond_4) : PrimeWittVectorCond_3 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hMvPolyEqZero_2 hN hValueEqZero_19 hΛ hΓ hx0 hx1 hNatDegreeEq_11
  set y := wittVector_14 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (psIdl K (arithAux_2 r m)) :=
    ![WittVector.teichmuller p c * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) +
          Y * w] with hx
  set e : Pt p (Fin 2) (psIdl K (arithAux_2 r m)) :=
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
  have hAddBound_17 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (Arithmetic.HomogSquarefreeCond.AlgA.PrimeWittVectorCond_3.pMemSubmDep_3 hMvPolyEqZero_2 hN) hValueEqZero_19 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hNatDegreeEq_11
  have hFinrankIntermediateField : c ^ (p ^ m * D - N₀) ∈ smDep p (arithAux_2 r m) K 1 ((m + 1) * q * D) := by
    have h1 := powDep (powDep (wittVectorMemSubmDep r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depBound ?_ h1
    have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hEImpl : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpmAux]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hEImpl (by positivity)
  have hmul := Arithmetic.HomogSquarefreeCond.AlgA.PrimeWittVectorCond_3.mulMemDep_2 hFinrankIntermediateField hAddBound_17
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpowA, mul_assoc (c ^ (p ^ m * D - N₀)), evalEqNatDegree, ← mul_sub]
  exact hmul
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
namespace PrimeWittVectorCond_14
/-- 整理多项式得乘积恒等式。 -/
theorem prodEqWittVector (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ v) * aevalId p
          (arithAux_2 r m) K IhCases.polynomialMvPoly_4) *
        wittVector_14 p K r m g₀ θ v := by
  simp only [wittVector_16, wittVector_14, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, aevalEq_29,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring
end PrimeWittVectorCond_14
/-- 整理多项式得该结论。 -/
theorem mulAssocMapAdd : PrimeWittVectorCond_14 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [PrimeWittVectorCond_14.prodEqWittVector, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (psIdl K (arithAux_2 r m))) = t
  generalize aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring = b
  generalize aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond.AlgA (supportFilter)
open Arithmetic.HomogSquarefreeCond.AlgA.PrimeMvPolyCond_4 (ElimInrCarrier supportSup_2 elimAux_53 wittVectorMvPoly wittVectorMvPoly_2 mvPolyAux_244 finsuppEquivFunOnFinite_3
  mvPolyAux_255
  weightEqPowP79 finsuppEq_29 depBound prodMemSubmDep_6 depMemDep)
namespace PrimeMvPolyCond_4
section formallySmoothIsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}
variable (p K m) in
/-- 逐点定义该量。 -/
def formallySmoothIsLocalRing (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (w : WittVector p (psIdl K (arithAux_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] psIdl K (arithAux_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalEq p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)
/-- 改写后证明和式恒等式。 -/
theorem wittVectorEq_54 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (formallySmoothIsLocalRing p K m r ρ w : MvPolynomial (ElimInrCarrier m) K →+* psIdl K (arithAux_2 r m))
            (mvPolyAux_244 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] :
            Pt p (Fin 2) (psIdl K (arithAux_2 r m))) l) := by
  fin_cases l
  · simp [Pt.map, mvPolyAux_244]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * wittVectorMvPoly p K m j₀ * wittVectorMvPoly_2 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WVD.wittIffCoeff.2 fun j
        hj => ?_
    · simp [formallySmoothIsLocalRing]
    · simp only [wittVectorMvPoly, formallySmoothIsLocalRing, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittVectorMvPoly_2, formallySmoothIsLocalRing, hj]
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEqMonomial (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] :
        Pt p (Fin 2) (psIdl K (arithAux_2 r m)))
        (monomial I 1) =
      formallySmoothIsLocalRing p K m r ρ w (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)) := by
  rw [sfE, evalId5L (fun l => (wittVectorEq_54 l).symm)]
/-- 改写后证明monomial恒等式。 -/
theorem monomialEq_7 (d : ElimInrCarrier m →₀ ℕ) :
    formallySmoothIsLocalRing p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [formallySmoothIsLocalRing, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppEquivFunOnFinite_3]
/-- 整理多项式得属于smDep。 -/
theorem coeffMemFinsupp {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithAux_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : ElimInrCarrier m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      smDep p (arithAux_2 r m) K 1 (Γ * ((Finsupp.weight (elimAux_53 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemSubmDep_6 Finset.univ _ _ fun j _ => powDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [elimAux_53, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end formallySmoothIsLocalRing
section sumNeClosedBall
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {w : WittVector p (psIdl K (arithAux_2 r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}
/-- 改写后证明属于submAux_76。 -/
theorem monomialMembership {d : ElimInrCarrier m →₀ ℕ} (h1 : 1 ≤ idlEqP p 1 (finsuppEquivFunOnFinite_3 d))
    (hk : idlEqP p 1 (finsuppEquivFunOnFinite_3 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ)
        (monomial (finsuppEquivFunOnFinite_3 d) 1) ∈ submAux_76 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk
/-- 由多项式不等式推出属于submAux_76。 -/
theorem wittMemAdd {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithAux_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (I : ProjH (depA 2 (m + 1)))
    (h1 : 1 ≤ idlEqP p 1 I) (hID : idlEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : psIdl K (arithAux_2 r m)}
    (hQ : Q ∈ smDep p (arithAux_2 r m) K 1 (Λ * (D' - idlEqP p 1 I))) :
    Q * ev K (depA 2 (m + 1))
        (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] : Pt p (Fin 2) (psIdl K (arithAux_2 r m)))
            (monomial I 1) ∈
      submAux_76 p K r m k ρ * smDep p (arithAux_2 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := mvPolyAux_255 (K := K) (w := supportSup_2 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hValuedStrictBound := mvPolyAux_255 (K := K) (w := elimAux_53 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [wittVectorEqMonomial, (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).as_sum, map_sum,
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
/-- 分情形证明PrimeMvPolyCond_4。 -/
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
open Arithmetic.HomogSquarefreeCond (submAux_85)
open Arithmetic.HomogSquarefreeCond.AlgA (supportFilter residualPow depAux_2)
/-- 由多项式不等式推出该结论。 -/
theorem keySupport (hF : PrimeWittVectorCond_11) : PrimeWittVectorCond_6 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
      ∃ R : psIdl K (arithAux_2 r m), ev K (depA 2 (m + 1))
        ![L, WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U] (D p K I P) =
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
open Arithmetic.HomogSquarefreeCond (finrankEqDep submAux_85)
namespace PrimeWittVectorCond_11
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 用外延性验证维数恒等式。 -/
theorem addEqWittVector (θ : WittVector p K) (e : ℕ) (y : IhCases r)
    (L U : WittVector p (psIdl K (arithAux_2 r m)))
    (Q : psIdl K (depA 2 (m + 1))) :
    ev K (depA 3 (m + 1)) ![L, aevalId p (arithAux_2 r m) K y, U]
        (ev K (depA 2 (m + 1)) (finrankEqDep p K m θ e) Q) =
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U] Q := by
  set φ := ev K (depA 3 (m + 1)) ![L, aevalId p (arithAux_2 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
      (aevalId p (depA 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, aevalId p (arithAux_2 r m) K y, U] l) :=
    fun l => wittVecE2 (dep := depA 3 (m + 1)) _ l
  have hC : WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  fin_cases l
  · exact h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aevalId p (arithAux_2 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (WittVector.map C θ * aevalId p (depA 3 (m + 1)) K 0 +
          aevalId p (depA 3 (m + 1)) K 1 ^ e * aevalId p (depA 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]
/-- 分情形证明grpOver_2。 -/
theorem powDvdAdd_3 (y : IhCases r) (L U : WittVector p (psIdl K (arithAux_2 r m))) {N : ℕ} {s : ℝ}
    {Q : psIdl K (depA 3 (m + 1))} (hQ : Q ∈ sm101 p K m s) (hs : (N : ℝ) ≤ s) :
    grpOver_2 p K r m y ^ N ∣ ev K (depA 3 (m + 1)) ![L, aevalId p (arithAux_2 r m) K y, U] Q := by
  have hb : grpOver_2 p K r m y ^ N = (aevalId p (arithAux_2 r m) K y).coeff 0 ^ (p ^ m * N) := by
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
        ((![L, aevalId p (arithAux_2 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)
end PrimeWittVectorCond_11
/-- 改写后证明该结论。 -/
theorem submSubm_5 : PrimeWittVectorCond_11 := by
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
/-- 改写后证明monomial的等价刻画。 -/
theorem monomialIffSupport {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)
/-- 取elimInr_30为⟨(y, 0), Nat.succ_pos m⟩。 -/
def elimInr_30 (r m : ℕ) (y : IhCases r) : inrE (arithAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
/-- 化简后证明grpOver_2恒等式。 -/
theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (elimInr_30 r m y) ^ p ^ m := by
  simp only [grpOver_2, grpOver, aeval_X, aevalId, WittVector.coeff_mk, elimInr_30, arithAux_2, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]
end PrimeInjectiveCond
open PrimeInjectiveCond in
/-- 分情形证明PrimeInjectiveCond。 -/
theorem injectiveElimInr : PrimeInjectiveCond := by
  intro p _ K _ r m n y N Q hy hQ
  have hvAux : Function.Injective fun j => elimInr_30 r m (y j) := fun i j h =>
    hy (congrArg (fun v : inrE (arithAux_2 r m) => v.1.1) h)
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
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_78 submAux_143 submMaxBeta submAux_99 submAux_77 submMaxBeta_2 totalDegreeNatDegree cardAux)
open Arithmetic.HomogSquarefreeCond.AlgA (depAux_2 cardAux_10 residualPow)
open Arithmetic.HomogSquarefreeCond.AlgA.PrimeCondCond_6 (qMemDep2 algebraMapMemSubmDep submDepBound_2 xMemSubmDep
  mulMemDep_2
  sumMemRange_2 powBoundAux_317)
namespace PrimeCharPCond_44
section IntermediateFieldAlgebraicCond_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由整数约束推出所需的A存在。 -/
theorem powEqSubmDep {u v : psIdl K dep} {c : ℝ} (hu : u ∈ smDep p dep K 1 c) (hvAux : v ∈ smDep p dep K 1 c)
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
      obtain ⟨hi1, hi2Core⟩ := Finset.mem_filter.1 hi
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
/-- 由线性关系推出属于Submodule.span。 -/
theorem submMembership_54 {N : Submodule K (psIdl K dep)} {a z b ρ φ ψ Pt E : psIdl K dep} {s : K}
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
  obtain ⟨A, B, hAB, hA, hB⟩ := powEqSubmDep hu hvAux g G
  have hG1Core := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have hG2Core := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * Pt = (z * b + ρ * φ - x) * -(S₁ * Pt) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * Pt) * (z ^ g * A)) + e *
          (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G *
          (d * (z ^ g * A) + ρ ^ G * (B * Pt)) := by
    rw [pow_mul]
    linear_combination (-Pt) * hG1Core - (d * (z ^ g * A)) * hG2Core + Pt * hAB
  have hMvPolyEq_25 : Pt = (s ^ (g + G))⁻¹ • (x ^ (g + G) * Pt) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ smDep p dep K 1 2 := qMemDep2 (by norm_num) (algebraMapMemSubmDep 1 s)
  have hw : z * b + ρ * φ ∈ smDep p dep K 1 2 := add_mem hu hvAux
  have hzACore : z ^ g * A ∈ smDep p dep K 1 (g + G * 2) := by simpa using mulDep (powDep hz g) hA
  have haK : a ^ (K' * G) ∈ smDep p dep K 1 (K' * G) := by simpa using powDep ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have hSubmDepEqBy_3 : a ^ K' * ψ ∈ smDep p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ smDep p dep K 1 K' := by simpa using powDep ha K'
    exact qMemDep2 (by linarith) (mulDep h1 hψ)
  have hφ' : φ ∈ smDep p dep K 1 (K' + Ψ + 1) :=
      qMemDep2 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have hBBound_9 : ρ ^ G * (B * Pt) ∈ smDep p dep K 1 (G * 1 + (g * 2 + c)) :=
      mulDep (powDep hρ G) (mulDep hB hEvalGtElim)
  rw [hMvPolyEq_25, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine xMemSubmDep _ _ (Submodule.mul_mem_mul hzb (qMemDep2 ?_ (neg_mem (mulDep
      (sumMemRange_2 (by norm_num) hx0 hw (g + G)) hEvalGtElim))))
    push_cast
    linarith
  · exact xMemSubmDep _ _ (neg_mem (submDepBound_2 _ (by linarith) (mulMemDep_2 _ hx hzACore)))
  · exact xMemSubmDep _ _ (submDepBound_2 _ (by linarith) (mulMemDep_2 _ he (mulDep haK hzACore)))
  · refine xMemSubmDep _ _ (Submodule.mul_mem_mul hφψ (qMemDep2 ?_ (neg_mem (mulDep
      (sumMemRange_2 hC hSubmDepEqBy_3 hφ' G) (mulDep hd hzACore)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (qMemDep2 (by linarith) (mulDep hd hzACore)) (qMemDep2 (by linarith) hBBound_9))
end IntermediateFieldAlgebraicCond_2
section RedData
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
theorem grpOverEq_18 (h : MvPolynomial (Fin 2) K) :
    ev K _ (aevalEq_29 p K r m) (grpOver p (depA 2 (m + 1)) K h) =
      grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) := by
  have e : (ev K _ (aevalEq_29 p K r m)).comp (grpOver p (depA 2 (m + 1)) K) =
      (grpOver p (arithAux_2 r m) K).comp (aeval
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
/-- 清分母后证明属于smDep。 -/
theorem coeffMemSubmDep_11 (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aevalEq_29 p K r m i).coeff j ∈ smDep p (arithAux_2 r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have hvAux : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (aevalEq_29 p K r m i).coeff j =
      X (⟨(![IhCases.polynomialMvPoly_4, IhCases.valuationEqSubring] i, j), hvAux⟩ : inrE (arithAux_2 r m)) := by
    fin_cases i <;> simp [aevalEq_29, aevalId, hj] <;> rfl
  rw [e]
  refine depIffSupp.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show idlEqP p 1 (Finsupp.single _ 1) ≤ _
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, one_smul, arithAux_2, pow_succ]
  field_simp
  rfl
/-- 化简后证明属于smDep。 -/
theorem submDepMembership_11 {γ : ℝ} {Q : psIdl K (depA 2 (m + 1))} (hQ : Q ∈ smDep p _ K 1 γ) :
    ev K _ (aevalEq_29 p K r m) Q ∈ smDep p (arithAux_2 r m) K 1 γ := by
  simpa using Arithmetic.HomogSquarefreeCond.AlgA.depAsSum p K (arithAux_2 r m) m 1 2
      (aevalEq_29 p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => coeffMemSubmDep_11 i hj) hQ
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_9 (y : IhCases r) : grpOver_2 p K r m y ∈ smDep p (arithAux_2 r m) K 1 1 := by
  have h := Arithmetic.HomogSquarefreeCond.AlgA.CardPrimeCond_6.grpOverMemSubmDep_3 (p := p) (dep := arithAux_2 r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (IhCases r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h
/-- 由整数约束推出属于smDep。 -/
theorem grpOverMemSubmDep_12 :
    grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ∈ smDep p (arithAux_2 r m) K 1
            (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine Arithmetic.HomogSquarefreeCond.AlgA.CardPrimeCond_6.grpOverMemSubmDep_3 (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (IhCases.zRange j) ^ (APF.PPM.RadicalEqProdPrimeFactorsRadical.ex r j - 1) :
      MvPolynomial (IhCases r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold APF.PPM.RadicalEqProdPrimeFactorsRadical.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp
end RedData
section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}
/-- 化简后证明grpOver恒等式。 -/
theorem grpOverEq_20 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 2)) =
      grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
          grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead -
        algebraMap K _ (residualPow p K m s₀) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2]
/-- 化简后证明grpOver恒等式。 -/
theorem grpOverEq_22 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 3)) =
      grpOver_2 p K r m IhCases.lead - grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ K' * grpOver p (arithAux_2 r m) K
          (mvPolyAux_93 K r) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2, mvPolyAux_93]
end Relations
end PrimeCharPCond_44
open PrimeCharPCond_44 in
/-- 用反证法证明PrimeCharPCond_44。 -/
theorem submLinearIndependent : PrimeCharPCond_44 := by
  intro hIso mulPos_21 mulPos_20 arithAllDegreesForm q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h
      δ _ hδ hO
  classical
  set I := submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M)
  set liA := cardAux_10 q r s l m κ
  set w := depAux_2 p (depA 2 (m + 1))
  have hcap := powBoundAux_317 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hLinearIndependent : (liA : ℝ) + 2 * (submAux_99 r s l m : ℕ) + 2 * (submAux_77 s l m : ℕ) +
      (submMaxBeta_2 q m : ℕ) * (submAux_77 s l m : ℕ) +
      (submAux_77 s l m : ℕ) * ((submMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤
          4 * liA := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (submAux_77 s l m : ℝ) ≤ (submAux_77 s l m : ℕ) *
        ((submMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (submMaxBeta_2 q m),
              Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (submAux_99 r s l m),
      Nat.cast_nonneg (α := ℝ) (submMaxBeta_2 q m * submAux_77 s l m)]
  have hk1Aux : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold cardAux submMaxBeta_2
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
      grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead - algebraMap K _
          (residualPow p K m s₀) ∈ I := by
    rw [← grpOverEq_20 (submMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithAllDegreesForm p K r m k _ 2 hk1Aux
  have hφψ : grpOver_2 p K r m IhCases.lead -
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta_2 q m * grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ∈ I := by
    rw [← grpOverEq_22 (submMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithAllDegreesForm p K r m k _ 3 hk1Aux
  have hs : residualPow p K m s₀ ≠ 0 := (hs₀.map (residualPow p K m)).ne_zero
  have hRoot := wittVectorCoeff mulAssocMapAdd wittVector_29
  have finrankLog_3 := keySupport submSubm_5
  have nonnegativeLeMax : ∀ P' : psIdl K (depA 2 (m + 1)),
      P' ∈ submAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ Pt : psIdl K (arithAux_2 r m),
        grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P' -
            grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt ∈ I * smDep p (arithAux_2 r m) K 1
                (liA : ℝ) ∧
          Pt ∈ smDep p (arithAux_2 r m) K 1 (2 * liA : ℝ) ∧
          (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
            Pt ∈ smDep p (arithAux_2 r m) K τ
              ((submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submAux_99 r s l m * τ
                  IhCases.beta)) ∧
          Pt ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submAux_77 s l m} ⊔ I) *
            smDep p (arithAux_2 r m) K 1 (4 * liA : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨Pt, hx, hEvalGtElim, hτ⟩ := mulPos_21 Arithmetic.HomogSquarefreeCond.AlgA.depArith
        Arithmetic.HomogSquarefreeCond.AlgA.depLam hRoot finrankLog_3
      Arithmetic.HomogSquarefreeCond.AlgA.depSubm primeCond_2 Arithmetic.HomogSquarefreeCond.mvPolyAevalEq_2 q s l m κ r k
          hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := mulPos_20 Arithmetic.HomogSquarefreeCond.AlgA.depArith Arithmetic.HomogSquarefreeCond.AlgA.depLam hRoot finrankLog_3
        injectiveElimInr
      Arithmetic.HomogSquarefreeCond.mvPolyAevalEq_2 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM
          P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ liA := Nat.cast_nonneg _
    refine ⟨Pt, hx, qMemDep2 (by linarith) hEvalGtElim, hτ, ?_⟩
    exact submDepBound_2 _ (by linarith) (submMembership_54 (K' := submMaxBeta_2 q m)
        (G := submAux_77 s l m)
      (g := submAux_99 r s l m) hs (Nat.cast_nonneg _) (grpOverMemSubmDep_9 _) (grpOverMemSubmDep_9 _) (grpOverMemSubmDep_9 _)
          (grpOverMemSubmDep_9 _)
      (grpOverMemSubmDep_9 _) grpOverMemSubmDep_12 hEvalGtElim hzb hφψ hx hE)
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
  set A' : Fin n × S → psIdl K (arithAux_2 r m) :=
      fun x => f x.1 • ev K _ (aevalEq_29 p K r m) (A x.1) with starProjectionAux_2
  have hA' : ∀ x, A' x ∈ smDep p (arithAux_2 r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (submDepMembership_11 (qMemDep2 (Nat.cast_le.2 hδ) (hA x.1)))
  have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
      grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) =
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
        ev K _ (aevalEq_29 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← grpOverEq_18, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, absoluteValueAux_13 i, map_mul]
    conv_lhs => rw [← err14 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [starProjectionAux_2, Algebra.smul_def]
    ring
  have hdiff : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
      grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) -
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt x * A' x ∈
        I * smDep p (arithAux_2 r m) K 1 (2 * liA : ℝ) := by
    rw [hEq34, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact submDepBound_2 _ (by linarith) (mulMemDep_2 _ (hEvalGtElim x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => Pt (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (hEvalGtElim (e j)).2.1, (hEvalGtElim (e j)).2.2.1, (hEvalGtElim (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt x * A' x)
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M10020 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
namespace MvPolyHomogCond_17
variable {R : Type} [CommRing R]
/-- 化简后证明mvPDvdEval恒等式。 -/
lemma polynomialEq_22 (j : R) : mvPDvdEval j (X 0) = X 0 - C j * X 1 := by
  simp [mvPDvdEval]
/-- 化简后证明mvPDvdEval恒等式。 -/
lemma algebraMapEqEq (j : R) : mvPDvdEval j (X 1) = X 1 := by
  simp [mvPDvdEval]
/-- 化简后证明mvPDvdEval恒等式。 -/
lemma polynomialEq_15 (j a : R) : mvPDvdEval j (C a) = C a := by
  simp [mvPDvdEval, algebraMap_eq]
/-- 化简后证明和式恒等式。 -/
lemma addEq_500 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPDvdEval j (p + q) =
    mvPDvdEval j p + mvPDvdEval j q := by
  simp [mvPDvdEval]
/-- 化简后证明乘积恒等式。 -/
lemma mulEq_251 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPDvdEval j (p * q) =
    mvPDvdEval j p * mvPDvdEval j q := by
  simp [mvPDvdEval]
/-- 用归纳法证明求值恒等式。 -/
lemma mvPolyEq_23 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]
/-- 逐点验证乘积恒等式。 -/
lemma rangeCoeffEq_13 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    rangeCoeff (mvPDvdEval j G) (x + j * y) y = rangeCoeff G x y := by
  unfold rangeCoeff mvPDvdEval
  rw [mvPolyEq_23]
  congr 2
  funext i
  fin_cases i <;> simp
/-- 化简后证明rangeCoeff恒等式。 -/
lemma rangeCoeffEq_12 (j : R) (G : MvPolynomial (Fin 2) R) :
    rangeCoeff (mvPDvdEval j G) 0 1 = rangeCoeff G (-j) 1 := by
  have h := rangeCoeffEq_13 j G (-j) 1
  simpa using h
/-- 改写后证明mvPDvdEval。 -/
lemma mvPolyHomog_11 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (mvPDvdEval j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold mvPDvdEval
  exact h
/-- 用归纳法证明map恒等式。 -/
lemma mvPolyInductionOnEq_2 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (mvPDvdEval j G) = mvPDvdEval (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialEq_15]
  | add p q hp hq => simp [addEq_500, hp, hq]
  | mul_X p n hp =>
    rw [mulEq_251, map_mul, hp, map_mul, mulEq_251, map_X]
    fin_cases n <;> simp [polynomialEq_22, algebraMapEqEq]
/-- 改写后证明mvPDvdEval恒等式。 -/
lemma polynomialEqAlgebraMapEqEq (j : R) : mvPDvdEval (-j) (mvPDvdEval j (X 0)) = X 0 := by
  rw [polynomialEq_22]
  simp [mvPDvdEval, algebraMap_eq]
/-- 用归纳法证明mvPDvdEval恒等式。 -/
lemma gEq_15 (j : R) (G : MvPolynomial (Fin 2) R) : mvPDvdEval (-j) (mvPDvdEval j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialEq_15]
  | add p q hp hq => simp [addEq_500, hp, hq]
  | mul_X p n hp =>
    rw [mulEq_251, mulEq_251, hp]
    fin_cases n
    · show p * mvPDvdEval (-j) (mvPDvdEval j (X 0)) = p * X 0
      rw [polynomialEqAlgebraMapEqEq]
    · simp [algebraMapEqEq]
end MvPolyHomogCond_17
open MvPolyHomogCond_17 in
/-- 由mvPolyHomog_11推出MvPolyHomogCond_17。 -/
theorem arithAux_47 : Arithmetic.HomogSquarefreeCond.MvPolyHomogCond_17 := by
  intro R _ j G
  exact ⟨mvPolyHomog_11 j G, rangeCoeffEq_13 j G, rangeCoeffEq_12 j G,
    fun S _ f => mvPolyInductionOnEq_2 f j G, gEq_15 j G⟩
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 要求存在性。 -/
def NumberFieldMvPolyCond_108 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → rangeCoeff G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, localHeight (G.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 ∧
      localHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)
/-- 要求该结论。 -/
def ArithCondCond_30 : Prop := MvPolyHomogCond_21 → CharZeroMvPolyCond_23 → NumberFieldPolyCond_4 → NumberFieldMvPolyCond_108
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
namespace NumberFieldMvPolyCond_36
/-- 用外延性验证rangeCoeff恒等式。 -/
theorem rangeCoeffEqCoeff {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : rangeCoeff G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [rangeCoeff, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeA
    have hdegAux : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hNeA
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]
end NumberFieldMvPolyCond_36
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
namespace ArithCond_184
/-- 由mvPDvdEval推出乘积恒等式。 -/
theorem mulEq_251 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    mvPDvdEval j (a * b) = mvPDvdEval j a * mvPDvdEval j b := by
  unfold mvPDvdEval
  exact map_mul _ a b
/-- 由mvPDvdEval推出mvPDvdEval。 -/
theorem unfoldMapDvdDvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    mvPDvdEval j a ∣ mvPDvdEval j b := by
  unfold mvPDvdEval
  exact map_dvd _ h
/-- 由mvPDvdEval推出IsUnit。 -/
theorem isUnitAux_60 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (mvPDvdEval j a) := by
  unfold mvPDvdEval
  exact h.map _
end ArithCond_184
open ArithCond_184 in
/-- 改写后证明ArithCond_184。 -/
theorem hbackMulEq : ArithCond_184 := by
  intro hA K _ j G hG x hx
  have hinv : mvPDvdEval j (mvPDvdEval (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hback : mvPDvdEval (-j) (mvPDvdEval j G) = G := (hA K j G).2.2.2.2
  have hd : mvPDvdEval (-j) x * mvPDvdEval (-j) x ∣ G := by
    rw [← mulEq_251, ← hback]
    exact unfoldMapDvdDvd (-j) hx
  rw [← hinv]
  exact isUnitAux_60 j (hG _ hd)
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
namespace MvPolyHomogCond_21
/-- 改写后证明polynomialAux_7恒等式。 -/
theorem supportEq_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    polynomialAux_7 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [polynomialAux_7, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEqSupport_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (polynomialAux_7 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [supportEq_12, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)
/-- 用外延性验证和式恒等式。 -/
theorem mEqFinsupp {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp
/-- 逐点验证polynomialAux_7恒等式。 -/
theorem polynomialEq_24 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    polynomialAux_7 (map f G) = (polynomialAux_7 G).map f := by
  rw [polynomialAux_7, polynomialAux_7, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp
end MvPolyHomogCond_21
open MvPolyHomogCond_21 in
/-- 由整数约束推出MvPolyHomogCond_21。 -/
theorem polynomialEqSupport : MvPolyHomogCond_21 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => polynomialEq_24 f G⟩
  have hdegAux : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coeffEqSupport_12]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [mEqFinsupp m (hdegAux m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := hdegAux m hm
    simp [show m 1 ≠ i by omega]
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
/-- 逐点验证求值恒等式。 -/
private lemma aevalEqPoly_9 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = polynomialAux_7 G := by
  rw [polynomialAux_7, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp
/-- 逐点验证rename恒等式。 -/
private lemma renameEqG_2 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hidAux : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hidAux, rename_id_apply]
/-- 由aevalEqPoly_9推出polynomialAux_7恒等式。 -/
private lemma polynomialEqRename_2 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (polynomialAux_7 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aevalEqPoly_9 G)
/-- 改写后证明求值恒等式。 -/
private lemma evalEqCoeff_12 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ existsDenCast hNeA
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp
/-- 逐点验证该结论。 -/
theorem polynomialCoeff_2 : CharZeroMvPolyCond_23 := by
  intro K _ _ q G hG hsq h01Aux
  have hH := polynomialEqRename_2 hG
  have hc : (polynomialAux_7 G).coeff q ≠ 0 := by
    rw [← evalEqCoeff_12, hH]
    rw [rangeCoeff, ← renameEqG_2 G, eval_rename] at h01Aux
    convert h01Aux using 3
    funext i
    fin_cases i <;> simp
  have hG0Aux : G ≠ 0 := by
    rintro rfl
    simp [rangeCoeff] at h01Aux
  have hle : (polynomialAux_7 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hG0Aux).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [polynomialAux_7] using h
  have hdegAux : (polynomialAux_7 G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨hdegAux, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have rEqZero : polynomialAux_7 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← hdegAux, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have hprodA : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      renameEqG_2]
  have hunit := (hsq _ ⟨_, hprodA⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [renameEqG_2] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.F
namespace ArithCondCond_30
/-- 逐点验证rangeCoeff恒等式。 -/
theorem rangeCoeffEq_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : rangeCoeff (map f G) 0 1 = f (rangeCoeff G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [rangeCoeff, rangeCoeff, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : localHeight (0 : 𝓞 F) = 0 := by
  simp [localHeight, house]
end ArithCondCond_30
open ArithCondCond_30 in
/-- 改写后证明ArithCondCond_30。 -/
theorem hBHcoef : ArithCondCond_30 := by
  intro hAC hASCore hRD F _ _ q G B' hq hG hsq h01Aux hB' hcoefCore
  obtain ⟨hHB, hPoint_4⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapDivEq : rangeCoeff (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [rangeCoeffEq_5]
    exact fun h => h01Aux (hinj (h.trans (map_zero _).symm))
  obtain ⟨hdegAux, hsep⟩ := hASCore F q _ (hG.map _) hsq hMapDivEq
  rw [hPoint_4] at hdegAux hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hdegAux
  refine hRD F q (polynomialAux_7 G) B' hq hdegAux hsep hB' fun i => ?_
  rw [hHB i]
  split_ifs
  · exact hcoefCore _
  · rw [valueEqZero_189]; exact hB'
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open NumberField Module Arithmetic.modularCard Arithmetic.F
namespace ArithCond_86
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明对数恒等式。 -/
theorem infinitePlaceEqLog (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = normFinrank y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold normFinrank
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
omit [NumberField F] in
/-- 改写后证明对数恒等式。 -/
theorem logEq_144 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]
end ArithCond_86
open ArithCond_86 in
/-- 改写后证明ArithCond_86。 -/
theorem hySumAddDistrib : ArithCond_86 := by
  intro hunitAux_7 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [hunitAux_7 F x y hy, ← infinitePlaceEqLog y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, logEq_144 w _ _ hy']
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M95293 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k)
/-- 由整数约束推出属于Finset.range。 -/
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
/-- 由线性关系推出属于A.localDefect。 -/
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
/-- 由多项式不等式推出该结论。 -/
theorem wordFin : MvPolyAlgebraicNumbers := by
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
  unfold inrEqSubm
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
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 逐点验证A.pl恒等式。 -/
theorem stepIocEq_2 {A : AGG} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).intE n = 0) :
    (A.pl q).b (L2F.ofLatEl T) n = A.grpPrimes q T n := by
  have e : (fun a => A.grpPrimes q ((L2F.ofLatEl T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.grpPrimes q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, subEqZero4 q hn, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, subEqZero5 q n, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.2.not_gt h₁]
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
/-- 由A.pl推出A.pl为零。 -/
theorem boundedDegreeMvPoly_7 {A : AGG} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h
/-- 由多项式不等式推出T2Core。 -/
theorem hnLog : T2Core := by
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
/-- 由线性关系推出该结论。 -/
theorem logLogNatCastNonneg_2 : SpanBoundArithActionCond := by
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
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 由toReal_mono推出relOver5的上界。 -/
theorem eNNRealToRealMonoLe_3 {A : AGG} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : AddNeTopLeAdd.relOver5 ℓ φ U U' ≤ AddNeTopLeAdd.relOver5 ℓ φ' U U' :=
  ENNReal.toReal_mono (AddNeTopLeAdd.relNe4 (A.isPurerank ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.relBd _ (StrictSupLeSupRight.shiftMonotoneLe h _))
/-- 由hq推出不属于valEqZero7。 -/
theorem qNotMem {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ valEqZero7 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))
/-- 由线性关系推出属于Real.log。 -/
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
  unfold boundCondPrimesLog BoundCond.primesLog_3
  linarith
/-- 改写后证明对数的上界。 -/
theorem logBound_231 {A : AGG} (d : ArakDeg A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.StepGen U) (hU' : A.StepGen U') :
    Real.log m * φ * rel U U' - BoundCond.logRel A m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m,
        Real.log ℓ * A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', BoundCond.SumSubtypeOfMemLogNatEqSum.logEq_13]
  simp only [BoundCond.logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ =>
    AddNeTopLeAdd.relLeAdd ℓ d (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ) hU hU'
/-- 由线性关系推出PrimesSubCond。 -/
theorem hUUnfold : PrimesSubCond := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold BoundCond.logRel
    exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ => eNNRealToRealMonoLe_3 ℓ (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := logBound_430 d q hU hU' (qNotMem hq)
    have hsup : BoundCond.logRel A m φ (U ⊔ U') V ≤
        BoundCond.logRel A m φ U V + BoundCond.logRel A m φ U' V + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BoundCond.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd76 ℓ d (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ) hU hU' V
    have hinf : BoundCond.logRel A m φ V (U ⊓ U') ≤
        BoundCond.logRel A m φ V U + BoundCond.logRel A m φ V U' + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BoundCond.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd75 ℓ d (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ) hU hU' V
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

/- P.M75175 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 由A.rank_red推出val恒等式。 -/
private theorem redEq_13 (A : AGG) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) =
    val U := A.rank_red P U
/-- 用外延性验证并的上界。 -/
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
/-- 由线性关系推出R1A。 -/
theorem boundRedBound : R1A := by
  intro A d P U U' h h'
  have bound := redBound_4 A d P h h'
  rw [supInfCommEq, subE3 ((A.red P).mono.le_map_sup U U'), subE3 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (A.red P U) (A.red P U')
  simp only [redEq_13] at bound below ⊢
  linarith
/-- 由线性关系推出并的上界。 -/
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
/-- 由线性关系推出交的上界。 -/
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
/-- 用归纳法证明A.StepGen。 -/
private theorem evalLeLevel (A : AGG) {α : Type} (f : α → A.M.Sub Unit) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a))) : A.StepGen (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact AGG.smsSup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact AGG.smsInf (ih hx.1) (ih' hx.2)
/-- 用归纳法证明该结论。 -/
theorem atomRed : CoefficientNormFamCond := by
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
      (submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submAux_191 A P f x + submAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := addBd31 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submAux_191 A P f x + submAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.2]
end Arithmetic.E.BoundCond
end
end
end

/- P.M10183 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 由线性关系推出boundCondPrimesLog非负。 -/
theorem valueNonneg_120 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.StepGen S)
    (hT : A.StepGen T) : 0 ≤ boundCondPrimesLog A q S T := by
  have h : Real.log q * A.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ S T := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold boundCondPrimesLog BoundCond.primesLog_3
  linarith
/-- 由线性关系推出该结论。 -/
theorem valueNonnegDegBound : ArithActionSpanBoundCond := by
  intro A d q n S T hS hT
  refine ⟨valueNonneg_120 d q hS hT, ?_⟩
  have hdegAux := d.degBd hS hT
  have hb := AGG.addBd86 q d hS hT n
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb diffExp
  simp only [Fintype.card_unit, Nat.cast_one] at hdegAux
  unfold poly2 boundCondPrimesLog BoundCond.primesLog_3
  linarith [hb', hdegAux]
end Arithmetic.E.ValMvP
end
end

/- P.M08232 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP MvPolynomial
/-- 逐点定义valuationBoundDep。 -/
def valuationBoundDep (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : Pt p ι (psIdl K fun _ : Fin d => n) :=
  Pt.valBd3 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (aevalId p (fun _ : Fin d => n) K) (Ξ l)
/-- 要求赋值恒等式。 -/
def PrimeCharPCond_89 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : psIdl K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (valuationBoundDep p n K dep Ξ) R) =
      ev K dep (Pt.valBd3 (fun l => n - dep l) fun l => eval z (Ξ l)) R
/-- 要求属于smDep。 -/
def PrimeCharPCond_111 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : psIdl K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ smDep p dep K 1 N →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep p (fun _ : Fin d => n) K 1 (e₀ * N)
/-- 要求属于smDep4。 -/
def PrimeCharPCond_90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : psIdl K dep),
    (∀ l, dep l ≤ n) → R ∈ smDep4 dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep4 (fun _ : Fin d => n) K y 1 θ
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP MvPolynomial
namespace EndImageCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEqEval_4 {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (aevalId p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]
/-- 逐点验证求值恒等式。 -/
theorem wittVectorEq_112 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i
end EndImageCond
open EndImageCond in
/-- 用外延性验证PrimeCharPCond_89。 -/
theorem depSubfieldEq : PrimeCharPCond_89 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [wittVectorEqEval_4]
    exact wittVectorEq_112 (fun i => wittVecE2 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, Pt.valBd3,
      WittVector.iterate_frobenius_coeff, Pt.map,
    WittVector.map_coeff, valuationBoundDep, Pt.valBd3, WittVector.iterate_frobenius_coeff, map_pow, hj]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP MvPolynomial
namespace ArakDeg
open APF.PPM.WCP.ArFm
variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WVD.MulSubgroups S} {m : ℕ}
  {σ : Type}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem mvPolyEval_10 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WVD.AnalyticAtH Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  have hc : WVD.AnalyticAtH Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
omit [Fact p.Prime] in
/-- 化简后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_72 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : ProjH dep) :
    Finsupp.weight (fun v => (dep3 p n T v : ℤ)) a = (Finsupp.weight (dep3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
end ArakDeg
open ArakDeg ArFm in
/-- 改写后证明PrimeCharPCond_111。 -/
theorem depOut_2 : PrimeCharPCond_111 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn powerSeriesCoeff_13 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (dep4 p (fun _ : Fin d => n) K n Finset.univ).F := WVD.monotoneMvP _
  have h : ev K dep (valuationBoundDep p n K dep Ξ) R ∈
      (dep4 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine depMem7 _ hm (fun c => WVD.mvPMem _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeffPow (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) l
        (mvPolyEval_10 hm (fun c => WVD.mvPMem _ c) zero_le_one (fun i => ?_) (powerSeriesCoeff_13 l)) (le_refl j)
      simpa using depMem3 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sumEqFinsupp hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (depIffSupp.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [finsuppEq_72, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP APF.PPM.WCP.ArFm MvPolynomial WVD
namespace CardCarrier
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : MulSubgroups S} {m : ℕ}
  {σ : Type}
/-- 用归纳法证明AnalyticAtH。 -/
theorem mvPolyEval_10 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtH Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).ofeqA (add_zero 0)
/-- 用归纳法证明AnalyticAtH。 -/
theorem mvPolySubm (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (hu : ∀ i, AnalyticAtH Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtH Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add
        (((mvPolyEval_10 hf hc P).mul (hu i)).ofeqA (zero_add γ))
end surjectiveEqCoeff
/-- 逐点验证Pt.valBd3恒等式。 -/
theorem valuationBoundEq_42 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : Pt p ι S) : Pt.valBd3 k (Pt.map f z) =
        Pt.map f (Pt.valBd3 k z) := by
  funext l
  ext j
  simp only [coeff22, Pt.map, WittVector.map_coeff, map_pow]
/-- 改写后证明eval₂恒等式。 -/
theorem evalEqWittVector {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (Pt.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl
end CardCarrier
open CardCarrier in
/-- 逐点验证PrimeCharPCond_90。 -/
theorem depOut : PrimeCharPCond_90 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := dep10 (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotoneMvP _ hxy hQ
  have hK : ∀ c : K, algebraMap K (psIdl K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change algIndepEqZero _ K y (algebraMap K _ c) ∈ (mvP14 K _).F 0
    rw [AlgHom.commutes]
    exact mvPMem _ c
  have hC : ∀ c : K, (C c : psIdl K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : Pt p ι (psIdl K fun _ : Fin d => n) := Pt.valBd3 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) =
      Pt.map (algebraMap K (psIdl K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [evalEqWittVector]
    rfl
  have e : valuationBoundDep p n K dep Ξ =
      Pt.map (algebraMap K _) (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, subE75, e1, valuationBoundEq_42, add_sub_cancel]
    rfl
  have h : ev K dep η (algIndepEqZero dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine depMem7 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeffPow (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine mvPolySubm hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [Pt.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := depMem9 (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sumEqFinsupp hn]
      exact mul_lt_mul_of_pos_right (depIffSupp5.1 hR a ha) (by positivity)
  rw [dep13, ← e] at h
  refine depIffSupp5.2 fun a ha => ?_
  have h1 := mvPIffSupp.1 h a ha
  have h2 : Finsupp.weight (fun v => -(dep3 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (dep3 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      finsuppEqPow3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
section
open MvPolynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP ConstTuple
/-- 由线性关系推出PrimeDepCond_8。 -/
theorem depSubfield_3 (h₁ : DepMapCoeff.PrimeCharPCond_89) (h₂ : DepMapCoeff.PrimeCharPCond_111) (h₃ : DepMapCoeff.PrimeCharPCond_90)
    {B : ℕ → ℕ → ℕ → ℕ}
    (normLePow : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : psIdl (ResGeo.PFC p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ smDep4 _ _ (wittVec2 p _ ω) 1 θ) → Q = 0) :
    PrimeDepCond_8 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I _ => ?_
  have hdegAux : D p (ResGeo.PFC p) I Q ∈ smDep p dep (ResGeo.PFC p) 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (ResGeo.PFC p) I Q ∈ smDep4 dep (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - dep l) fun l => eval (wittVec2 p (ResGeo.PFC p) ω) (Ξ l)) 1 θ :=
    fun ω h => depIffSupp5.2 fun a ha => by
      have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
      have h2 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
          suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
      linarith
  have h0 := normLePow d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn powerSeriesCoeff_13 hdegAux)
    fun ω h => h₃ p _ ι dep d n Ξ (wittVec2 p (ResGeo.PFC p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM.WCP in
/-- 改写后证明PrimeDepCond_8。 -/
theorem minGt_2 : PrimeDepCond_8 fun d n M =>
    min (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) := by
  refine depSubfield_3 DepMapCoeff.depSubfieldEq DepMapCoeff.depOut_2 DepMapCoeff.depOut fun d n M p _ => ?_
  rcases le_total (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => WittVan.arithAux_132 d n M p hp _ θ Q hθ
      (depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstTuple.qEqZero_4 d n M p hp _
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end

/- P.M93410 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 由ha'推出a.SrLam的上界。 -/
theorem arithAux_350 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : Arithmetic.IhCases ι V), a.SrLam k → a.SrLam k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))
/-- 验证l.sum的上界。 -/
theorem sumBound_158 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_158 l x hx).trans (Nat.le_add_left _ _)
/-- 由整数约束推出和式至少为一。 -/
theorem oneBound_440 {α : Type} : ∀ (x : sm6 α), 1 ≤ saMvP2 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
  | .inf x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
/-- 验证saMvP2的上界。 -/
theorem submBound_117 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), ∀ x ∈ l, saMvP2 x ≤ saMvP2 (sm6.sm45 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show saMvP2 x ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (submBound_117 x₀ l x hx).trans (Nat.le_add_left _ _)
/-- 由整数约束推出l.length的上界。 -/
theorem submBound_96 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), l.length ≤ saMvP2 (sm6.sm45 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    have h1 := submBound_96 x₀ l
    have h2 := oneBound_440 y
    omega
/-- 由线性关系推出ArithRulesCond。 -/
theorem ruleForAllData : ArithRulesCond := by
  intro T hT k' hk r hr
  have hValueEqZero_15 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hForAllDataEq : (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam T.k) := sm6.ForAllA.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hSubmAtom : (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))).ForAllA (Arithmetic.IhCases.SrLam T.k) := hForAllDataEq
  have hKs := (sm6.forAllD _ _ _).1 hSubmAtom
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have htLeRk : saMvP2 (r.K T.o) ≤ T.k :=
    (sumBound_158 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : saMvP2 (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := htLeRk
  refine ⟨sm6.ForAllA.mono (arithAux_350 hk) hS, sm6.ForAllA.mono (arithAux_350 hk) hForAllDataEq, htLeRk, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := submBound_96 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.ForAllA (Arithmetic.IhCases.SrLam T.k) ∧
        (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], sm6.ForAllA.mono (arithAux_350 hk) hw'.1, ?_, ?_⟩
    · have h1 := submBound_117 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ)) _ _ hmem
      have h2 : saMvP2 f.P ≤ saMvP2 (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (saMvP2 f.P) (saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))
end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M81095 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 由线性关系推出LatticeRelCond。 -/
theorem relAbsSub : LatticeRelCond := by
  intro L₁ L₂ _ _ _ _ a b a' b' α β ha hb
  have e : RLat.rel a b - RLat.rel a' b' =
      (RLat.val a - RLat.val a') - (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')) := by
    simp only [RLat.rel]; ring
  rw [e]
  have h := abs_sub (RLat.val a - RLat.val a') (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b'))
  linarith
/-- 用归纳法证明乘积的上界。 -/
theorem sumBound_155 {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (δ : ℝ) :
    (∀ f ∈ pl, 0 ≤ c f) → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (by simp)
    obtain ⟨ha, hb⟩ := hab x (by simp)
    have hSum := ih (fun f hf => hc f (by simp [hf])) (fun f hf => hab f (by simp [hf]))
    have h1 : a x - a' x ≤ δ := (abs_le.mp ha).2
    have h2 : b x - b' x ≤ δ := (abs_le.mp hb).2
    have hx : c x * (a x + b x) ≤ c x * (a' x + b' x) + 2 * δ * c x := by nlinarith
    simp only [List.map_cons, List.sum_cons]
    linarith
/-- 由多项式不等式推出SumCond_3。 -/
theorem sumCond_3 : SumCond_3 := by
  intro α pl c a b a' b' γ R R' e δ hδ hc hR hab hmainA
  have hs := sumBound_155 pl c a b a' b' δ hc hab
  have hS0 : 0 ≤ (pl.map c).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact hc f hf
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    calc ((pl.map c).sum - γ) * (R' - R) ≤ |((pl.map c).sum - γ) * (R' - R)| := le_abs_self _
      _ = |(pl.map c).sum - γ| * |R' - R| := abs_mul _ _
      _ ≤ |(pl.map c).sum - γ| * δ :=
          mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)
  have hsplit : ((pl.map c).sum - γ) * R' =
      ((pl.map c).sum - γ) * R + ((pl.map c).sum - γ) * (R' - R) := by ring
  rw [hsplit]
  nlinarith [hs, hmainA, hD]
/-- 用反证法证明ArithCond_174。 -/
theorem leTransPushNeg : ArithCond_174 := by
  intro k m C γ spanList hk injRingHom hmN hC0Aux hC hValueNonneg_24 hKBound_4
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hExpBound_11 : (k : ℝ) ≤ m := by exact_mod_cast injRingHom
  have hM : (1 : ℝ) ≤ m := le_trans hK hExpBound_11
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hw : ((35 * m ^ 3 : ℕ) : ℝ) = 35 * (m : ℝ) ^ 3 := by push_cast; ring
  rw [hw]
  have hkkCore : (k : ℝ) * k ≤ (m : ℝ) ^ 2 := by nlinarith
  have habs : |C - γ| ≤ (m : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 3 * (m : ℝ) ^ 2 := by linarith
  have e1 : 14 * (m : ℝ) * (35 * (m : ℝ) ^ 3) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList =
      490 / (1200 * (m : ℝ) ^ 2 * spanList) := by
    field_simp; ring
  have h1 : 490 / (1200 * (m : ℝ) ^ 2 * spanList) ≤ 490 / (1200 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmN (show (0 : ℝ) ≤ m by linarith)]
  have e2 : 2 * (35 * (m : ℝ) ^ 3 * (1 / (1200 * (m : ℝ) ^ 6))) = 70 / (1200 * (m : ℝ) ^ 3) := by
    field_simp; ring
  have h2 : (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3)) ≤ 210 / (1200 * (m : ℝ)) := by
    calc (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3))
        ≤ 3 * (m : ℝ) ^ 2 * (70 / (1200 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 210 / (1200 * (m : ℝ)) := by field_simp; ring
  have h3 : 490 / (1200 * (m : ℝ)) + 210 / (1200 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2]
  linarith
end Arithmetic.E.AtomRulesTh
end

/- P.M08147 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 用归纳法证明l.map的上界。 -/
private theorem sumBound_70 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith
/-- 用归纳法证明乘积恒等式。 -/
private theorem sumEq_193 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
/-- 清分母后证明ArithCond_189。 -/
theorem leRflValuePos : ArithCond_189 := by
  intro hPl hTSubsetIcc hValuationEq_2 hZAux hWs hUp hML ruleAux_3 hW1Core ruleAux_2
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hKBound_3, -, -, hlen, -⟩ := hW1Core T hH.wf T.k le_rfl r hr
  have hN := s.valPos7
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAllDataEq_4 : (up T s true r.S).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    hZAux T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hForAllDataEq : (up T s false (r.K T.o)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    hValuationEq_2 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10 : saMvP2 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [Arithmetic.SmRules.S, saMvP2] using hWs T s m hH true r.S
  have hPowEqBy_9 : saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : saMvP2 (r.K T.o) ≤ m := hKBound_3.trans injRingHom
    calc saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * saMvP2 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hMaxEqDivEqOneIffEq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hAStrictBound (by norm_num)
  have htLeRk : saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.UFRep.evRange T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval L.val ⊓ L.val (G.UFRep.evRange T.dep s r.ω r.γ)) ⊔
        (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (ruleAux_2 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bLeFinrank r hr _ _ (hForAllDataEq_4.mono fun _ h => h.1) (hForAllDataEq.mono fun _ h => h.1) (hForAllDataEq_4.mono fun _ h => h.2)
      (hForAllDataEq.mono fun _ h => h.2) htLeRk
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hCutEqMin
  have hTS : -((3 * (saMvP2 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    hTSubsetIcc T s m dp w ε L (some r.z) _ hForAllDataEq_4 (by omega)
  have hTK : -((3 * (saMvP2 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    hTSubsetIcc T s m dp w ε L none _ hForAllDataEq (by omega)
  have hAddEq_67 : (saMvP2 (up T s true r.S) : ℝ) + saMvP2 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast htLeRk
  have equationA : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAddEq_67 hε
    nlinarith
  have hSumBound_3 : (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sumBound_70 r.pl (fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sumEq_193] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sumEq_193 _ _ _
  rw [hC] at hl
  have hToNatEqAdd : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivAux : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivAux]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith
end Arithmetic.E.AtomRulesTh
end
end

/- P.M87822 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
namespace Arithmetic.V.SubIffFam
/-- 由整数约束推出和式的上界。 -/
private lemma addBound_68 (a b : ℕ) : a + b + 2 ≤ arithAux a b := by
  unfold arithAux
  calc a + b + 2 = (a + b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
/-- 由整数约束推出Monotone。 -/
private lemma monotoneAux_19 (a : ℕ) : Monotone (arithAux a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_373 (a b : ℕ) :
    ∀ i, a + 2 + (arithAux a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)
  | 0 => by simp; omega
  | i + 1 => by
    have ih := powBoundAux_373 a b i
    have hN : 2 ≤ a + b + 2 := by omega
    have hE : 1 ≤ (a + 11) ^ (2 * i) := Nat.one_le_pow _ _ (by omega)
    have hM : (arithAux a)^[i + 1] b ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by
      rw [Function.iterate_succ_apply', pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hk : 1 ≤ (a + 11) ^ (2 * i) * (a + 10) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hM2 : 2 ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) :=
      hN.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
    have hexpAux : (a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1 ≤ (a + 11) ^ (2 * (i + 1)) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
      nlinarith
    calc a + 2 + (arithAux a)^[i + 1] b
        ≤ (a + b + 2) + (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by omega
      _ ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) * (a + b + 2) := by nlinarith
      _ = (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (a + b + 2) ^ (a + 11) ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by omega) hexpAux
namespace MonotoneCond
variable {a : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出id的上界。 -/
private lemma idLeG (hG : MonotoneCond a G) : id ≤ G := fun b =>
  (by omega : b ≤ a + b + 2).trans ((addBound_68 a b).trans (hG.2 b))
/-- 由hG.1.iterate推出幂的上界。 -/
private lemma powBoundAux_6 (hG : MonotoneCond a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le hG.idLeG hij b')
/-- 由整数约束推出幂的上界。 -/
private lemma derivle (hG : MonotoneCond a G) {i b x e : ℕ} (hx : x ≤ G^[i] b + a + 2)
    (he : e ≤ (a + 10) ^ 2) : x ^ e ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ e ≤ (a + G^[i] b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (a + G^[i] b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    _ ≤ G (G^[i] b) := hG.2 _
/-- 由多项式不等式推出乘积的上界。 -/
private lemma mulLeMax (hG : MonotoneCond a G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    1000 * (x + y + x * y + 1) ≤ G^[i + 1] b := by
  have h1 : x + y + x * y + 1 ≤ (G^[i] b + 2) ^ 2 := by nlinarith
  have h2 : 1000 ≤ (G^[i] b + 2) ^ 10 :=
    (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
  calc 1000 * (x + y + x * y + 1) ≤ (G^[i] b + 2) ^ 10 * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h2 h1
    _ = (G^[i] b + 2) ^ 12 := by ring
    _ ≤ G^[i + 1] b := hG.derivle (by omega)
        ((by norm_num : 12 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
/-- 由整数约束推出MatIsSymmCases。 -/
private lemma iterateMonotoneIterateOfIdLe (hG : MonotoneCond a G) {i : ℕ} {G' : ℕ → ℕ}
    (h : ∀ b, G^[9 ^ (i + 1)] b ≤ G' b) : MatIsSymmCases a G^[9 ^ i] G' := by
  refine ⟨⟨hG.1.iterate _, fun b => (hG.2 b).trans ?_⟩, fun b => ?_⟩
  · simpa using Function.monotone_iterate_of_id_le hG.idLeG (Nat.one_le_pow i 9 (by omega)) b
  · rw [← Function.iterate_mul, ← pow_succ]
    exact h b
end MonotoneCond
/-- 由整数约束推出MonotoneCondCond。 -/
theorem monotoneLeRfl : MonotoneCondCond := fun a =>
  ⟨⟨monotoneAux_19 a, fun _ => le_rfl⟩,
    fun i b => (by omega : (arithAux a)^[i] b ≤ a + 2 + (arithAux a)^[i] b).trans
      (powBoundAux_373 a b i),
    fun _ hG => ⟨fun _ _ _ _ hij hb => hG.powBoundAux_6 hij hb,
      fun _ _ _ _ hx he => hG.derivle hx he,
      fun _ _ _ _ hx hy => ⟨hG.mulLeMax hx hy, by
        rw [Function.iterate_succ_apply']
        exact hG.1 hx⟩,
      fun _ _ h => hG.iterateMonotoneIterateOfIdLe h⟩⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M62806 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AdjugateFilterNe
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
section zifyAux
variable {σ F : Type} [CommRing F]
/-- 由Q.coeff构造addSubgroupMvPoly_4。 -/
def addSubgroupMvPoly_4 (G : ℤ → AddSubgroup F) (w : σ → ℕ) (lam : ℕ) (x : ℤ) :
    AddSubgroup (MvPolynomial σ F) := {
  carrier := {Q | ∀ b, Q.coeff b ∈ G (x - lam * (Finsupp.weight w b : ℤ))}
  zero_mem' := by intro b; simp, add_mem' := by intro Q₁ Q₂ h₁ h₂ b; simpa using add_mem (h₁ b) (h₂ b)
  neg_mem' := by intro Q h b; simpa using neg_mem (h b) }
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 (G : WVD.MulSubgroups F) (w : σ → ℕ) (lam : ℕ) : WVD.MulSubgroups (MvPolynomial σ F) where
  F := addSubgroupMvPoly_4 G.F w lam
  one := by
    classical
    intro b
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using G.one
    · exact zero_mem _
  mul := by
    classical
    intro x y a c ha hc b
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have e : x + y - (lam : ℤ) * (Finsupp.weight w b : ℤ) =
        (x - lam * (Finsupp.weight w q.1 : ℤ)) + (y - lam * (Finsupp.weight w q.2 : ℤ)) := by
      rw [← hq', map_add]; push_cast; ring
    rw [e]
    exact G.mul (ha q.1) (hc q.2)
/-- 由线性关系推出Monotone。 -/
theorem monotoneMvPoly_2 {G : WVD.MulSubgroups F} (hG : Monotone G.F) (w : σ → ℕ) (lam : ℕ) :
    Monotone (mvPolyAux_29 G w lam).F := by
  intro x y hxy Q hQ b
  exact hG (by linarith) (hQ b)
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_4 {G : WVD.MulSubgroups F} (w : σ → ℕ) (lam : ℕ) {x : ℤ} {r : F} (hr : r ∈ G.F x) :
    C r ∈ (mvPolyAux_29 G w lam).F x := by
  classical
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hr
  · exact zero_mem _
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 (G : WVD.MulSubgroups F) (w : σ → ℕ) (lam : ℕ) (v : σ) :
    X v ∈ (mvPolyAux_29 G w lam).F (lam * w v) := by
  classical
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have hw : Finsupp.weight w (Finsupp.single v 1) = w v := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [hw, sub_self]
    exact G.one
  · exact zero_mem _
/-- 逐点定义submAux_137。 -/
def submAux_137 (F : Type) [CommRing F] : WVD.MulSubgroups F where
  F x :=
    { carrier := {r | x < 0 → r = 0}
      zero_mem' := fun _ => rfl, add_mem' := by intro a b h₁ h₂ hx; rw [h₁ hx, h₂ hx, add_zero]
      neg_mem' := by intro a h hx; rw [h hx, neg_zero] }
  one := by intro h; exact absurd h (lt_irrefl 0)
  mul := by
    intro x y a b ha hb hxy
    by_cases hx : x < 0
    · rw [ha hx, zero_mul]
    · rw [hb (by omega), mul_zero]
/-- 由整数约束推出Monotone。 -/
theorem monotoneSubm (F : Type) [CommRing F] : Monotone (submAux_137 F).F := by
  intro x y hxy r hr hy
  exact hr (by omega)
variable {R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]
/-- 逐点定义carrierAlgebraMap。 -/
def carrierAlgebraMap (d : R) : WVD.MulSubgroups L where
  F x :=
    { carrier := {r | (x < 0 → r = 0) ∧ ∃ a : R, r * algebraMap R L d ^ x.toNat = algebraMap R L a}
      zero_mem' := ⟨fun _ => rfl, 0, by simp⟩, add_mem' := by
        rintro r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
        exact ⟨fun hx => by rw [h₁ hx, h₂ hx, add_zero], a₁ + a₂, by rw [add_mul, e₁, e₂, map_add]⟩
      neg_mem' := by
        rintro r ⟨h, a, e⟩
        exact ⟨fun hx => by rw [h hx, neg_zero], -a, by rw [neg_mul, e, map_neg]⟩ }
  one := ⟨fun h => absurd h (lt_irrefl 0), 1, by simp⟩
  mul := by
    rintro x y r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
    by_cases hx : x < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₁ hx, zero_mul]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    by_cases hy : y < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₂ hy, mul_zero]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    refine ⟨fun h => absurd h (by omega), a₁ * a₂, ?_⟩
    rw [show (x + y).toNat = x.toNat + y.toNat by omega, pow_add, map_mul, ← e₁, ← e₂]
    ring
/-- 分情形证明Monotone。 -/
theorem monotoneAux_17 (d : R) : Monotone (carrierAlgebraMap (L := L) d).F := by
  rintro x y hxy r ⟨h, a, e⟩
  refine ⟨fun hy => h (by omega), ?_⟩
  by_cases hx : x < 0
  · exact ⟨0, by rw [h hx]; simp⟩
  · refine ⟨a * d ^ (y.toNat - x.toNat), ?_⟩
    rw [map_mul, ← e, map_pow, mul_assoc, ← pow_add]
    congr 2
    omega
end zifyAux
section Degree
variable {ι K : Type} [Field K] {L : Type} [Field L] [Algebra (MvPolynomial ι K) L]
  [IsFractionRing (MvPolynomial ι K) L]
/-- 用归纳法证明幂恒等式。 -/
theorem totalDegreeEq_2 {d : MvPolynomial ι K} (hd : d ≠ 0) (k : ℕ) :
    (d ^ k).totalDegree = k * d.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hd) hd, ih]
    ring
/-- 改写后证明algebraMap非零。 -/
theorem algebraMapNeZero_5 {d : MvPolynomial ι K} (hd : d ≠ 0) :
    algebraMap _ L d ≠ 0 := fun h =>
  hd (IsFractionRing.injective (MvPolynomial ι K) L (by rw [h, map_zero]))
/-- 组合各分量定义dep4。 -/
def dep4 (d : MvPolynomial ι K) (hd : d ≠ 0) : WVD.MulSubgroups L where
  F x :=
    { carrier := {r | ∃ (e : ℕ) (a : MvPolynomial ι K),
        r * algebraMap _ L d ^ e = algebraMap _ L a ∧
        ((a.totalDegree : ℤ) ≤ x + e * d.totalDegree ∨ a = 0)}
      zero_mem' := ⟨0, 0, by simp, Or.inr rfl⟩, add_mem' := by
        rintro r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₁ : r₁ = 0
        · rw [hr₁, zero_add]; exact ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₂ : r₂ = 0
        · rw [hr₂, add_zero]; exact ⟨e₁, a₁, h₁, k₁⟩
        have hD := algebraMapNeZero_5 (L := L) hd
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₁
          exact hr₁ ((mul_eq_zero.1 h₁).resolve_right (pow_ne_zero _ hD))
        have ha₂ : a₂ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₂
          exact hr₂ ((mul_eq_zero.1 h₂).resolve_right (pow_ne_zero _ hD))
        have k₁' := k₁.resolve_right ha₁
        have k₂' := k₂.resolve_right ha₂
        refine ⟨e₁ + e₂, a₁ * d ^ e₂ + a₂ * d ^ e₁, ?_, Or.inl ?_⟩
        · rw [map_add, map_mul, map_mul, ← h₁, ← h₂, map_pow, map_pow, pow_add]
          ring
        · have m₁ : ((a₁ * d ^ e₂).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₁ (d ^ e₂)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₂) _)
            zify at this
            push_cast
            linarith
          have m₂ : ((a₂ * d ^ e₁).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₂ (d ^ e₁)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₁) _)
            zify at this
            push_cast
            linarith
          have haddAux := totalDegree_add (a₁ * d ^ e₂) (a₂ * d ^ e₁)
          zify at haddAux
          exact haddAux.trans (max_le m₁ m₂)
      neg_mem' := by
        rintro r ⟨e, a, h, k⟩
        refine ⟨e, -a, by rw [neg_mul, h, map_neg], ?_⟩
        rcases k with k | k
        · left; rwa [totalDegree_neg]
        · right; rw [k, neg_zero] }
  one := ⟨0, 1, by simp, Or.inl (by simp)⟩
  mul := by
    rintro x y r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
    refine ⟨e₁ + e₂, a₁ * a₂, by rw [map_mul, ← h₁, ← h₂, pow_add]; ring, ?_⟩
    rcases k₁ with k₁ | k₁
    · rcases k₂ with k₂ | k₂
      · left
        have := totalDegree_mul a₁ a₂
        zify at this
        push_cast
        linarith
      · right; rw [k₂, mul_zero]
    · right; rw [k₁, zero_mul]
/-- 由线性关系推出Monotone。 -/
theorem monotoneDep (d : MvPolynomial ι K) (hd : d ≠ 0) : Monotone (dep4 (L := L) d hd).F := by
  rintro x y hxy r ⟨e, a, h, k⟩
  exact ⟨e, a, h, k.imp_left fun k => by linarith⟩
/-- 分情形证明a.totalDegree的上界。 -/
theorem totalDegreeEqZero_3 (d : MvPolynomial ι K) (hd : d ≠ 0) {n : ℤ} {r : L}
    (hr : r ∈ (dep4 d hd).F n) {E : ℕ} {a : MvPolynomial ι K}
    (ha : r * algebraMap _ L d ^ E = algebraMap _ L a) :
    (a.totalDegree : ℤ) ≤ n + E * d.totalDegree ∨ a = 0 := by
  obtain ⟨e, a', h', k'⟩ := hr
  have inj := IsFractionRing.injective (MvPolynomial ι K) L
  rcases le_or_gt e E with heE | hOneLeMul_5
  · have hq : a = a' * d ^ (E - e) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' heE]
    rcases k' with k' | k'
    · left
      have := (totalDegree_mul a' (d ^ (E - e))).trans (Nat.add_le_add_left (totalDegree_pow d _) _)
      rw [← hq] at this
      zify [heE] at this
      nlinarith
    · right; rw [hq, k', zero_mul]
  · have hq : a' = a * d ^ (e - E) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hOneLeMul_5.le]
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    have ha' : a' ≠ 0 := by rw [hq]; exact mul_ne_zero ha0 (pow_ne_zero _ hd)
    have k := k'.resolve_right ha'
    have hdegAux : a'.totalDegree = a.totalDegree + (e - E) * d.totalDegree := by
      rw [hq, totalDegree_mul_of_isDomain ha0 (pow_ne_zero _ hd), totalDegreeEq_2 hd]
    rw [hdegAux] at k
    zify [hOneLeMul_5.le] at k
    left
    nlinarith
/-- 逐步推得M.det.totalDegree的上界。 -/
theorem detLeCard_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K)) (c : Fin n → ℕ)
    (hM : ∀ r l, (M r l).totalDegree ≤ c r) : M.det.totalDegree ≤ ∑ r, c r := by
  classical
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  have hprodA : (∏ i, M (τ i) i).totalDegree ≤ ∑ r, c r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, c (τ i) := Finset.sum_le_sum fun i _ => hM _ _
      _ = ∑ r, c r := Equiv.sum_comp τ c
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · rw [h, one_smul]; exact hprodA
  · rw [h, Units.neg_smul, one_smul, totalDegree_neg]; exact hprodA
/-- 分情形证明M.adjugate的上界。 -/
theorem adjugateLeMul {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K))
    (hM : ∀ r l, (M r l).totalDegree ≤ g) (i l : Fin n) :
    (M.adjugate i l).totalDegree ≤ (n - 1) * g := by
  classical
  rw [Matrix.adjugate_apply]
  have mulLeAdd : ∀ r l', ((M.updateRow l (Pi.single i 1)) r l').totalDegree ≤
      if r = l then 0 else g := by
    intro r l'
    by_cases hr : r = l
    · subst hr
      simp only [Matrix.updateRow_self, ↓reduceIte, Pi.single_apply]
      split_ifs
      · rw [totalDegree_one]
      · rw [totalDegree_zero]
    · simp only [Matrix.updateRow_ne hr, hr, ↓reduceIte]
      exact hM r l'
  refine (detLeCard_2 _ _ mulLeAdd).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_ne' Finset.univ l, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
end Degree
end Arithmetic.V.SubIffFam.AdjugateFilterNe
end
end
end
