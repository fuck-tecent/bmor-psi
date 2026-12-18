import Conjectures.Goldbach.AlreadFieldsFixed.RelativeTangentConditions
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DiscriminantBound

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 按基域上的位置对扩域的各处求和，利用重数之和整理相对次数因子。 -/

/- P.M46469 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
section hijAux
variable {k : Type} [Field k] {d : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
/-- 按条件分段定义matrixAux_672。 -/
def matrixAux_672 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else derivationAux_2 c a (pderiv (.inr l) (𝓛.R i))
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = derivationAux_2 c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, derivationAux_2]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [derivationAux_2]
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_44 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = derivationAux_2 c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [pderivEqAeval_2, aevalEq_15]
/-- 改写后证明Function.Injective。 -/
theorem injectiveMatrix_26 (h : LamAevalCond 𝓛 c a) :
    Function.Injective (matrixAux_672 𝓛 c a).mulVecLin := by
  unfold LamAevalCond AevalPderivCond at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aevalEq_44, mul_comm]
end hijAux
/-- 改写后证明该结论。 -/
theorem basisCard : ArithRelativeFormCond_2 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (injectiveMatrix_26 𝓛 c a h)
  choose v hvAux using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (hvAux i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have hNeA : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (hvAux b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrixAux_672, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, hNeA]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V.EffectiveForm
open PowerSeries (constantCoeff coeff X_pow_dvd_iff X_dvd_iff coeff_X_pow_mul'
  coeff_zero_eq_constantCoeff_apply coeff_mk)
namespace MvPolyAevalCond_18
/-- 用归纳法证明aeval。 -/
theorem eDvdAeval {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] (e : S)
    {x y : σ → S}
    (h : ∀ l, e ∣ x l - y l) (p : MvPolynomial σ R) : e ∣ aeval x p - aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval x (p + q) - aeval y (p + q) =
        (aeval x p - aeval y p) + (aeval x q - aeval y q) := by
      simp only [map_add]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hpn : aeval x (p * X n) - aeval y (p * X n) =
        (aeval x p - aeval y p) * x n + aeval y p * (x n - y n) := by
      simp only [map_mul, aeval_X]; ring
    rw [hpn]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h n) _)
/-- 改写后证明和式恒等式。 -/
theorem aevalEq_123 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (x h : σ → S)
    (n : σ) : ∑ l, h l * aeval x (pderiv l (X n : MvPolynomial σ R)) = h n := by
  classical
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero])
    (fun hn => absurd (Finset.mem_univ n) hn)]
  rw [pderiv_X_self, map_one, mul_one]
/-- 用归纳法证明aeval。 -/
theorem powDvdAeval {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype σ] (e : S)
    (x h : σ → S) (hh : ∀ l, e ∣ h l) (p : MvPolynomial σ R) :
    e ^ 2 ∣ aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have hpq : aeval (x + h) (p + q) - aeval x (p + q) - ∑ l, h l * aeval x (pderiv l (p + q)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) +
        (aeval (x + h) q - aeval x q - ∑ l, h l * aeval x (pderiv l q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [hpq]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hsum : ∑ l, h l * aeval x (pderiv l (p * X n)) =
        (∑ l, h l * aeval x (pderiv l p)) * x n + aeval x p * h n := by
      rw [← aevalEq_123 (R := R) x h n, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    have hpn : aeval (x + h) (p * X n) - aeval x (p * X n) - ∑ l,
        h l * aeval x (pderiv l (p * X n)) =
        (aeval (x + h) p - aeval x p - ∑ l, h l * aeval x (pderiv l p)) * x n +
        (aeval (x + h) p - aeval x p) * h n := by
      rw [hsum]
      simp only [map_mul, aeval_X, Pi.add_apply]
      ring
    rw [hpn]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [sq]
    refine mul_dvd_mul ?_ (hh n)
    exact eDvdAeval e (fun l => by simpa using hh l) p
/-- 改写后证明求值恒等式。 -/
theorem powerSeriesEqMvPoly_2 {k σ : Type} [CommRing k] (x : σ → PowerSeries k)
    (p : MvPolynomial σ k) :
    constantCoeff (aeval x p) = aeval (fun l => constantCoeff (x l)) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
/-- 逐点验证所需的δ存在。 -/
theorem evalE30 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : AevalPderivCond T ρ a) (c : ι → k) : ∃ δ : ι → k, ∀ i ∉ T, ∑ l, δ l * aeval a (pderiv l (ρ i)) =
        c i := by
  classical
  let M : Matrix {i // i ∉ T} {l // l ∉ T} k := Matrix.of fun i l => aeval a (pderiv (l : ι) (ρ i))
  let ext : ({l // l ∉ T} → k) → ι → k := fun w l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
  have fIdentity : ∀ w l, l ∈ T → ext w l = 0 := fun w l hl => by simp [ext, hl]
  have hsum : ∀ w (i : {i // i ∉ T}), ∑ l, ext w l * aeval a (pderiv l (ρ i)) = (M.mulVec w) i := by
    intro w i
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [fIdentity w l l.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ext, M, l.2, mul_comm]
  have hdetAux : M.det ≠ 0 := by
    intro hdetAux
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAux
    have hvAux : ext w = 0 := ha.2 (ext w) (fIdentity w) fun i hi => by rw [hsum w ⟨i, hi⟩, hw]; rfl
    exact hw0 (funext fun l => by simpa [ext, l.2] using congrFun hvAux l)
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetAux))) fun i => c i
  exact ⟨ext w, fun i hi => by rw [hsum w ⟨i, hi⟩, hw]⟩
/-- 逐点验证所需的y存在。 -/
theorem polyE2 {k ι : Type} [Field k] [Fintype ι] {T : Finset ι} {ρ : ι → MvPolynomial ι k}
    {a : ι → k}
    (ha : AevalPderivCond T ρ a) {m : ℕ} (hm : 0 < m) (x : ι → PowerSeries k)
    (hx0 : ∀ l, constantCoeff (x l) = a l)
    (hx : ∀ i ∉ T, PowerSeries.X ^ m ∣ aeval x (ρ i)) : ∃ y : ι → PowerSeries k,
        (∀ l, PowerSeries.X ^ m ∣ y l - x l) ∧
      (∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (m + 1) ∣ aeval y (ρ i) := by
  obtain ⟨δ, hδ⟩ := evalE30 ha fun i => -coeff m (aeval x (ρ i))
  have hxa : (fun l => constantCoeff (x l)) = a := funext hx0
  refine ⟨x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m, fun l => ?_, fun l => ?_,
      fun i hi => ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left]
    exact dvd_mul_left _ _
  · simp [hx0, hm.ne']
  · obtain ⟨A, hA⟩ := hx i hi
    obtain ⟨E, hE⟩ := powDvdAeval (PowerSeries.X ^ m) x
        (fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (fun l => dvd_mul_left _ _) (ρ i)
    have key : aeval (x + fun l => PowerSeries.C (δ l) * PowerSeries.X ^ m) (ρ i) =
        PowerSeries.X ^ m * (A + ∑ l, PowerSeries.C (δ l) * aeval x
            (pderiv l (ρ i)) + PowerSeries.X ^ m * E) := by
      rw [sub_sub, sub_eq_iff_eq_add] at hE
      rw [hE, hA, mul_add, mul_add, Finset.mul_sum]
      have hs : ∑ l, PowerSeries.C (δ l) * PowerSeries.X ^ m * aeval x (pderiv l (ρ i)) =
          ∑ l, PowerSeries.X ^ m * (PowerSeries.C (δ l) * aeval x (pderiv l (ρ i))) :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have hCNotMemAdjoin : constantCoeff A = coeff m (aeval x (ρ i)) := by
      rw [hA, coeff_X_pow_mul']
      simp
    rw [key, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    simp only [map_add, map_sum, map_mul, PowerSeries.constantCoeff_C, powerSeriesEqMvPoly_2, hxa,
        hCNotMemAdjoin, hδ i hi, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero]
    ring
end MvPolyAevalCond_18
open MvPolyAevalCond_18 in
/-- 用归纳法证明MvPolyAevalCond_18。 -/
theorem hstepPowerSeries : MvPolyAevalCond_18 := by
  intro k ι _ _ T ρ a u ha hu
  have hstepA : ∀ (n : ℕ) (x : ι → PowerSeries k),
      ((∀ l, constantCoeff (x l) = a l) ∧ ∀ i ∉ T, PowerSeries.X ^ (n + 2) ∣ aeval x (ρ i)) →
      ∃ y : ι → PowerSeries k, ((∀ l, constantCoeff (y l) = a l) ∧ ∀ i ∉ T,
          PowerSeries.X ^ (n + 3) ∣ aeval y (ρ i)) ∧
        ∀ l, PowerSeries.X ^ (n + 2) ∣ y l - x l := fun n x hx => by
    obtain ⟨y, h1, h2, h3⟩ := polyE2 ha (m := n + 2) (by omega) x hx.1 hx.2
    exact ⟨y, ⟨h2, h3⟩, h1⟩
  choose! next hnext using hstepA
  let x0 : ι → PowerSeries k := (fun l => PowerSeries.C (a l)) + fun l =>
      PowerSeries.C (u l) * PowerSeries.X
  have h0 : (∀ l, constantCoeff (x0 l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (0 + 2) ∣ aeval x0 (ρ i) := by
    refine ⟨fun l => by simp [x0], fun i hi => ?_⟩
    obtain ⟨E, hE⟩ := powDvdAeval (PowerSeries.X : PowerSeries k)
        (fun l => PowerSeries.C (a l)) (fun l => PowerSeries.C (u l) * PowerSeries.X)
      (fun l => dvd_mul_left _ _) (ρ i)
    have hC : ∀ p : MvPolynomial ι k, aeval (fun l => PowerSeries.C (a l)) p =
        PowerSeries.C (aeval a p) :=
      fun p => MvPolynomial.aeval_algebraMap_apply (R := k) (A := k) (B := PowerSeries k) a p
    have hs : ∑ l, PowerSeries.C (u l) * PowerSeries.X * aeval (fun l => PowerSeries.C (a l))
        (pderiv l (ρ i)) = 0 := by
      simp_rw [hC]
      rw [show ∑ l, PowerSeries.C (u l) * PowerSeries.X * PowerSeries.C (aeval a (pderiv l (ρ i))) =
          PowerSeries.X * PowerSeries.C (∑ l, u l * aeval a (pderiv l (ρ i))) by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring, hu i hi, map_zero, mul_zero]
    rw [hC, ha.1 i hi, map_zero, hs, sub_zero, sub_zero] at hE
    exact ⟨E, hE⟩
  let s : ℕ → ι → PowerSeries k := fun n => Nat.rec x0 (fun n x => next n x) n
  have hs : ∀ n, (∀ l, constantCoeff (s n l) = a l) ∧ ∀ i ∉ T,
      PowerSeries.X ^ (n + 2) ∣ aeval (s n) (ρ i) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hnext n (s n) ih).1
  have hsucc : ∀ n l, PowerSeries.X ^ (n + 2) ∣ s (n + 1) l - s n l :=
      fun n => (hnext n (s n) (hs n)).2
  have hcoeff : ∀ j n l, j ≤ n → coeff j (s n l) = coeff j (s j l) := by
    intro j n l hjn
    induction n, hjn using Nat.le_induction with
    | base => rfl
    | succ n hjn ih =>
      rw [← ih]
      have h := X_pow_dvd_iff.mp (hsucc n l) j (by omega)
      rwa [map_sub, sub_eq_zero] at h
  let γ : ι → PowerSeries k := fun l => PowerSeries.mk fun j => coeff j (s j l)
  have hγ : ∀ n l, PowerSeries.X ^ (n + 1) ∣ γ l - s n l :=
      fun n l => X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, coeff_mk, hcoeff j n l (by omega), sub_self]
  refine ⟨γ, fun l => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [coeff_mk]
    simp [s, x0]
  · rw [coeff_mk]
    have h := X_pow_dvd_iff.mp (hsucc 0 l) 1 (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [show (1 : ℕ) = 0 + 1 from rfl, h]
    simp [s, x0]
  · ext n
    have h1 := eDvdAeval _ (hγ n) (ρ i)
    have h2 := dvd_trans (pow_dvd_pow PowerSeries.X (Nat.le_succ (n + 1))) ((hs n).2 i hi)
    have h3 := X_pow_dvd_iff.mp (by simpa using dvd_add h1 h2) n (Nat.lt_succ_self n)
    simpa using h3
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
namespace NumFieldFinrankCond_24
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出height至少为一。 -/
theorem oneLeHeight {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤
    height c := by
  unfold height
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valNonneg2 (c k)]
/-- 由h.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.BddDegA g P)
    (hg : g ≤ g') :
    Arithmetic.V.EffectiveForm.BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 由h.1.trans推出CardAbs。 -/
theorem sizeBound_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} {g g' : ℕ}
    (h : 𝓛.CardAbs g)
    (hg : g ≤ g') : 𝓛.CardAbs g' :=
  ⟨h.1.trans hg, fun i => boundedDegree (h.2.1 i) hg, fun i => boundedDegree (h.2.2 i) hg⟩
/-- 由hH推出MvPolyAevalCond_2。 -/
theorem arithmeticOne {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : MvPolyAevalCond_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolyAevalCond_2 e' r' t := by
  obtain ⟨H, hH, hdegAux, hc, htRank⟩ := h
  exact ⟨H, hH, hdegAux.trans he, fun α => (hc α).trans hr, htRank⟩
/-- 改写后证明MvPolyAevalCond_2。 -/
theorem xNeZeroTotalDegreeX {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ}
    {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : MvPolyAevalCond_2 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcStatement.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]
/-- 改写后证明LinearIndependent。 -/
theorem linearIndependentRow {k : Type} [Field k] {d : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0}
    {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvAux : UnivDerivationCond 𝓛 c a v) :
        LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvAux.1, Pi.zero_apply] at h0
  simpa using h0
/-- 清分母后证明乘积的上界。 -/
theorem subBound_2 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJ0Aux : 0 ≤ J) (hvAux : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hA0Aux : 0 ≤ A := le_trans (div_nonneg hJ0Aux (by positivity)) hvAux
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hA0Aux hs1
  have hExpBd9 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeSetoidSmul : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith
/-- 由多项式不等式推出和式的上界。 -/
theorem sumLePow_15 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (htermA : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C)
    (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (hJA : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hcardA : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have hM0Aux : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have hC3 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) :=
        Finset.sum_le_sum fun i _ => htermA i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right hcardA hM0Aux
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeAdd_46 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hJA : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by
    exact_mod_cast addLePow_22 hG
  push_cast at h1 hJA
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := hJA
/-- 由线性关系推出大小关系。 -/
theorem oneLePowLeMulOfOneLeRightLe {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hJA : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast mLePow Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩
end NumFieldFinrankCond_24
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- 若特征多项式的选定系数为零则直接应用次数界，否则对切向量使用高度界。 -/
theorem hsizePowBound : AbcRelativeFixedDegreeCond_2 := by
  intro hSLImpl hSubmodLeM hTB supportCoeff_37 factorialAux_190 hCLeH_2 hGLeMul withTopAux_4 htraceAux k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize ofPowerSeriesAux
      hs hL hContradiction
    hJA
  have toAffineAux_5 : 6 ≤ factorialAux_3 d := NumFieldFinrankCond_24.unfoldFactorialLe d
  have carrierAux_16 : 16 * d ^ 2 ≤ factorialAux_3 d := NumFieldFinrankCond_24.powBoundAux_191 d
  have hMC : 4 * (n + 2) * factorialAux_3 d ≤ factorialAux_18 d n L := (NumFieldFinrankCond_24.addBound_61 d n L).2
  have hS0 : 0 ≤ logFinrank (2 ^ 2 ^ factorialAux_18 d n L) k := le_trans zero_le_one ((hSLImpl k).2 _).1
  obtain ⟨argumentAux_8, hJ1⟩ := NumFieldFinrankCond_24.oneLePowLeMulOfOneLeRightLe (NumFieldFinrankCond_24.oneLeHeight c) hS0 hJA
  have hJ0Aux : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, lmulCharpoly k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact NumFieldFinrankCond_24.xNeZeroTotalDegreeX (t := lmulCharpoly k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg hJ0Aux (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, hvAux⟩ := hTB k d 𝓛 c _ ofPowerSeriesAux
  obtain ⟨N, ξ, hN, hξ, hSphereMem⟩ := withTopAux_4 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (factorialAux_3 d) := le_max_left _ _
  have hg2 : factorialAux_3 d ≤ max (2 ^ 2 ^ L) (factorialAux_3 d) := le_max_right _ _
  have hsize' := NumFieldFinrankCond_24.sizeBound_2 hsize hg1
  rcases supportCoeff_37 d k d _ N 𝓛 c _ v ξ le_rfl hsize' ofPowerSeriesAux hvAux fun i =>
      NumFieldFinrankCond_24.boundedDegree (hξ i) hg2 with
    hrel | hHeightOneSpectrumAsIdeal
  ·
    have hlev := NumFieldFinrankCond_24.maxLePow_8 hSubmodLeM d n L
    exact NumFieldFinrankCond_24.arithmeticOne hrel hlev
      (NumFieldFinrankCond_24.mulLeAdd_46 hlev (by linarith [NumFieldFinrankCond_24.oneLeHeight c]) hS0 hJA)
  have hG := hSphereMem k F x₀ 𝓛.s v hd hx0 hx1 (NumFieldFinrankCond_24.linearIndependentRow hvAux) hHeightOneSpectrumAsIdeal
  obtain ⟨r, renameAux_8, c', x, V, A, f, hr, hsr, hHc_3, hHc_2, hc', isInt181, hHr_2, hxf, hxP⟩ :=
    factorialAux_190 k d _ (factorialAux_3 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' ofPowerSeriesAux hvAux hξ hz
  have hMulEqMulLeMulOfNonnegRight : 2 * ((n : ℝ) + 2) * (factorialAux_3 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * factorialAux_3 d : ℕ) : ℝ) ≤ (factorialAux_18 d n L : ℝ) := by exact_mod_cast hMC
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (factorialAux_3 d : ℝ) := by positivity
    linarith only [h4, this, argumentAux_8]
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * intCoeff x₀ - factorialAux_3 d :=
    NumFieldFinrankCond_24.subBound_2 hs hJ0Aux hContradiction hMulEqMulLeMulOfNonnegRight
  have hG' : FinitePlaceInfinitePlaceCond x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine hGLeMul k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0} =>
        aeval (lmulCharpoly k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (lmulCharpoly k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have htermA : ∀ l, ht (x l) ≤ (factorialAux_3 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + factorialAux_3 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (hCLeH_2 k F d x₀ hd).2 _ P hP
  have hdd : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * factorialAux_3 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := NumFieldFinrankCond_24.sumLePow_15 _ htermA hcard toAffineAux_5 carrierAux_16 hJ1
  have hC3 : 2 * factorialAux_3 d ≤ factorialAux_3 d ^ 3 := by
    have e : factorialAux_3 d ^ 3 = factorialAux_3 d * factorialAux_3 d * factorialAux_3 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul toAffineAux_5 toAffineAux_5))
  have hrel := htraceAux k (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r renameAux_8 c' x V A (ht x₀)
      (by omega)
    (NumFieldFinrankCond_24.mulLePow_11 d n L hL) hs hr (by omega) hHc_3
    (NumFieldFinrankCond_24.sizeBound_2 hHc_2 (NumFieldFinrankCond_24.maxLePow_6 d L)) isInt181
        (by rw [hc']; exact hJA) hsum hG'
  rw [hHr_2] at hrel
  exact hrel
end Arithmetic.RelativeForm
end
end

/- P.M92969 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.AllDegreesForm
namespace ArithRelativeFormCond_9
/-- 由TrivSqZeroExt.inl构造该量。 -/
def powerSeriesDualNumber_2 (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext <;> simp [PowerSeries.coeff_one_mul, MulOpposite.smul_eq_mul_unop]
    ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
/-- 用外延性验证系数恒等式。 -/
theorem trivSqZeroExtEq_2 {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesDualNumber_2 L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
      DualNumber.eps * TrivSqZeroExt.inl (PowerSeries.coeff 1 f) := by
  ext <;> simp [powerSeriesDualNumber_2]
/-- 用归纳法证明属于s.erase。 -/
theorem prodEqErase {S ι : Type} [CommRing S] [DecidableEq ι] (e : S) (he : e * e = 0)
    (a b : ι → S)
    (s : Finset ι) :
    ∏ i ∈ s, (X - C (a i + e * b i)) =
      ∏ i ∈ s, (X - C (a i)) - C e * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hrestA : ∀ i ∈ s, C (b i) * ∏ j ∈ (insert k s).erase i, (X - C (a j)) =
        (X - C (a k)) * (C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hik.symm,
          Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    have hC : C e * C e = (0 : S[X]) := by rw [← C_mul, he, C_0]
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, ih,
        Finset.erase_insert hk,
      Finset.sum_congr rfl hrestA, ← Finset.mul_sum, C_add, C_mul]
    linear_combination (C (b k) * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) * hC
/-- 改写后证明algebraMap恒等式。 -/
theorem algebraMapEqUniv {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} (u : Fin d → k)
    (γ : Fin d → PowerSeries k) (hγ : ∀ l, PowerSeries.coeff 1 (γ l) = u l)
    (η : Fin d → PowerSeries L)
    (x z : Fin d → L) (hx : ∀ i, PowerSeries.coeff 0 (η i) = x i)
    (hz : ∀ i, PowerSeries.coeff 1 (η i) = z i)
    (h : arithmeticOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)))
    (l : Fin d) :
    algebraMap k L (u l) = -(∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff l := by
  have h2 := congrArg (fun P => ((P.map (powerSeriesDualNumber_2 L)).coeff l).snd) h
  have hR : (∏ i, (X - C (η i))).map (powerSeriesDualNumber_2 L) =
      (∏ i, (X - C (x i))).map (TrivSqZeroExt.inlHom L L) - C DualNumber.eps *
        (∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).map
            (TrivSqZeroExt.inlHom L L) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, trivSqZeroExtEq_2, hx, hz]
    rw [prodEqErase _ DualNumber.eps_mul_eps]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]
  have hL : (((arithmeticOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l))).map
      (powerSeriesDualNumber_2 L)).coeff l).snd =
      algebraMap k L (u l) := by
    simp only [arithmeticOne_3, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
        Polynomial.map_mul,
      map_C, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp [l.isLt.ne, powerSeriesDualNumber_2, hγ, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
  simp only [hR, hL] at h2
  rw [h2]
  simp [coeff_sub, coeff_C_mul, coeff_map, TrivSqZeroExt.fst_sum]
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtVal (hA : NumFieldCharZeroCond_3) {k F L : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L] {d s : ℕ} (x₀ : F)
    (σ : Fin d ≃ (F →ₐ[k] L)) (v : Matrix (Fin s) (Fin d) k) (hd : Module.finrank k F = d)
    (hvAux : LinearIndependent k v.row) (lmulCharpoly_4 : ∀ b, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (v b) γ) :
    LinearIndependent k (fun b => val5 x₀ (v b)) := by
  have hidAux : ∀ b l, algebraMap k L (v b l) = -(∑ i, C (σ i (val5 x₀ (v b))) *
      ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
    intro b l
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 b
    obtain ⟨η, hη, existsCongr⟩ := hA k F L d x₀ σ (v b) γ hd hγ
    exact algebraMapEqUniv (v b) γ (fun l => (hγ.1 l).2) η _ _ (fun i => (existsCongr i).1)
        (fun i => (existsCongr i).2) hη l
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hσ : ∀ i, ∑ b, algebraMap k L (g b) * σ i (val5 x₀ (v b)) = 0 := by
    intro i
    have := congrArg (σ i) hg
    simpa [map_sum, map_smul, Algebra.smul_def] using this
  have mulLeAdd : ∑ b, g b • v.row b = 0 := by
    funext l
    have hl : algebraMap k L (∑ b, g b * v b l) = 0 := by
      simp_rw [map_sum, map_mul, hidAux]
      calc ∑ b, algebraMap k L (g b) * -(∑ i, C (σ i (val5 x₀ (v b))) *
            ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l
          = -∑ i, (∑ b, algebraMap k L (g b) * σ i (val5 x₀ (v b))) *
              (∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
            simp only [Polynomial.finsetSum_coeff, coeff_C_mul, Finset.mul_sum, Finset.sum_mul,
                mul_neg,
              Finset.sum_neg_distrib, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hσ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective).mp hl
  exact Fintype.linearIndependent_iff.mp hvAux g mulLeAdd
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtRow_2 {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) {T : Type} [Fintype T]
    (B : Module.Basis T k F) : LinearIndependent L (Matrix.of fun t i => σ i (B t)).row := by
  set N : Matrix T (Fin d) L := Matrix.of fun t i => σ i (B t)
  have hD : LinearIndependent L (fun i => ((σ i : F →ₐ[k] L) : F → L)) :=
    (linearIndependent_monoidHom F L).comp (fun i => ((σ i).toRingHom.toMonoidHom : F →* L))
      (fun i j hij => σ.injective (AlgHom.ext fun x => DFunLike.congr_fun hij x))
  have hcols : LinearIndependent L N.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hD c ?_
    have hlinAux : (∑ i, c i • (σ i).toLinearMap : F →ₗ[k] L) = 0 := B.ext fun t => by
      simpa [N, Matrix.col] using congrFun hc t
    funext x
    simpa using LinearMap.congr_fun hlinAux x
  have hrank : N.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, (Module.finrank_eq_card_basis B).symm.trans hd]
  show d = Module.finrank L (Submodule.span L (Set.range N.row))
  rw [← Matrix.rank_eq_finrank_span_row, hrank]
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtRow {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] [Field L]
    [Algebra k L] {d s : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) (y : Fin s → F)
    (hy : LinearIndependent k y) : LinearIndependent L (Matrix.of fun b i => σ i (y b)).row := by
  have hs := hy.linearIndepOn_id
  let B := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have h := linearIndependentGtRow_2 σ hd B
  have hsub : ∀ b, y b ∈ hs.extend (Set.subset_univ _) :=
      fun b => Module.Basis.subset_extend hs ⟨b, rfl⟩
  have := h.comp (fun b => ⟨y b, hsub b⟩) (fun b b' hbbImpl => hy.injective (congrArg Subtype.val hbbImpl))
  convert this using 1
  funext b i
  simp only [B, Module.Basis.coe_extend]
  rfl
/-- 改写后证明所需的A存在。 -/
theorem matrixNeSubmod {L : Type} [Field L] {s : ℕ} {n : Type} [Fintype n]
    (M : Matrix (Fin s) n L)
    (hM : LinearIndependent L M.row) : ∃ A : Fin s → n,
        (Matrix.of fun b a => M b (A a)).det ≠ 0 := by
  have hrank : Module.finrank L (Submodule.span L (Set.range M.col)) = s := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hM,
      Fintype.card_fin]
  have htop : Submodule.span L (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, hspanA, hli⟩ := exists_linearIndependent' L M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    have := finrank_span_eq_card hli
    rw [hspanA, htop, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent L (Matrix.of fun b j => M b ((a ∘ e.symm) j)).col :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
/-- 改写后证明和式恒等式。 -/
theorem valuationEqEqAlgebraMap_4 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {d : ℕ} (x₀ : F) {ι : Type}
    [Fintype ι] (c : ι → k) (w : ι → Fin d → k) :
    val5 x₀ (∑ b, c b • w b) = ∑ b, algebraMap k F (c b) * val5 x₀ (w b) := by
  have key : ∀ μ : ℕ, aeval x₀ (hasseDeriv μ (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ))) =
      ∑ b, algebraMap k F (c b) * aeval x₀
          (hasseDeriv μ (∑ i : Fin d, C (w b i) * X ^ (i : ℕ))) := by
    intro μ
    have hsum : (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ)) =
        ∑ b, c b • ∑ i : Fin d, C (w b i) * X ^ (i : ℕ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, C_mul, Finset.smul_sum,
          smul_eq_C_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.map_smul, map_smul, Algebra.smul_def]
  simp only [val5, key]
  simp [Finset.sum_div, neg_div, mul_div_assoc, Finset.sum_neg_distrib]
/-- 逐点验证乘积恒等式。 -/
theorem matrixEqAlgebraMap_2 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L] [Algebra k L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (C : Matrix (Fin s) (Fin s) k)
    (v : Matrix (Fin s) (Fin d) k) :
    (Matrix.of fun b a => ψ a (val5 x₀ ((C * v) b))) =
      C.map (algebraMap k L) * Matrix.of fun b a => ψ a (val5 x₀ (v b)) := by
  ext b a
  have mulLeAdd : (C * v) b = ∑ b', C b b' • v b' := by
    funext l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [mulLeAdd, valuationEqEqAlgebraMap_4 x₀ (fun b' => C b b') (fun b' => v b'), map_sum]
  exact Finset.sum_congr rfl fun b' _ => by rw [map_mul, AlgHom.commutes]
end ArithRelativeFormCond_9
open ArithRelativeFormCond_9 in
/-- 用外延性验证该结论。 -/
theorem algebraicClosureArith : ArithRelativeFormCond_9 := by
  intro hA k F _ _ _ _ _ d s x₀ v hd hvAux lmulCharpoly_4
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  let σ : Fin d ≃ (F →ₐ[k] AlgebraicClosure F) :=
    (Fintype.equivFinOfCardEq ((AlgHom.card k F (AlgebraicClosure F)).trans hd)).symm
  have hy := linearIndependentGtVal hA x₀ σ v hd hvAux lmulCharpoly_4
  obtain ⟨A, hA0Aux⟩ := matrixNeSubmod _ (linearIndependentGtRow σ hd _ hy)
  let E := IntermediateField.normalClosure k F (AlgebraicClosure F)
  have : NumberField E := NumberField.of_module_finite k E
  let ψ : Fin s → F →ₐ[k] E := fun a =>
    (σ (A a)).codRestrict E.toSubalgebra fun x => AlgHom.fieldRange_le_normalClosure _ ⟨x, rfl⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, ψ, ?_, fun C => ?_⟩
  · intro h0
    apply hA0Aux
    have := congrArg (algebraMap E (AlgebraicClosure F)) h0
    rw [RingHom.map_det, map_zero] at this
    convert this using 2
    ext b a
    rfl
  · rw [matrixEqAlgebraMap_2, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain Module
namespace NumFieldBelowCond
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in
/-- 由under构造heightOneSpectrum_10。 -/
def heightOneSpectrum_10 (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot
variable (K) in
/-- 由FinitePlace.mk构造finitePlace_3。 -/
def finitePlace_3 (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (heightOneSpectrum_10 K w)
variable (K) in
/-- 由ramificationIdx构造该量。 -/
def arithmeticSubmodMatrix_6 (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)
/-- 给出LiesOver的实例。 -/
instance instMaximalIdealAsIdeal (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (heightOneSpectrum_10 K w).asIdeal := ⟨rfl⟩
/-- 由Nat.mul_pos推出该量为正。 -/
theorem valuePos_137 (w : FinitePlace L) : 0 < arithmeticSubmodMatrix_6 K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
/-- 改写后证明algebraMap恒等式。 -/
theorem algebraMapEqFinitePlace (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = finitePlace_3 K w x ^ arithmeticSubmodMatrix_6 K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      (heightOneSpectrum_10 K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h
/-- 改写后证明finitePlace_3恒等式。 -/
theorem finitePlaceIffMaximalIdeal (w : FinitePlace L) (v : FinitePlace K) :
    finitePlace_3 K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [finitePlace_3, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold finitePlace_3
    congr 1
    ext1
    exact h
/-- 用外延性验证Set.BijOn。 -/
theorem bijOnEqIsDedekindDomain (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | finitePlace_3 K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((finitePlaceIffMaximalIdeal w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change finitePlace_3 K _ = v
      rw [finitePlaceIffMaximalIdeal, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]
/-- 由of_finite_image推出FinitePlace。 -/
theorem finitePlaceEq_3 (v : FinitePlace K) :
    {w : FinitePlace L | finitePlace_3 K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset
      (bijOnEqIsDedekindDomain v).mapsTo.image_subset)
    (bijOnEqIsDedekindDomain v).injOn
/-- 改写后证明属于finitePlaceEq_3。 -/
theorem sumMembership_43 (v : FinitePlace K) :
    ∑ w ∈ (finitePlaceEq_3 (L := L) v).toFinset, arithmeticSubmodMatrix_6 K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := arithmeticSubmodMatrix_6 K)
        (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (bijOnEqIsDedekindDomain v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]
omit [NumberField K] [NumberField L] in
/-- 用外延性验证w.comap恒等式。 -/
theorem comapIffLiesOver (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v
/-- 改写后证明属于s.ncard。 -/
theorem sumEqNcard_2 {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c =
    s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]
/-- 用外延性验证和式恒等式。 -/
theorem infinitePlaceEqFinrank_10 (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) =
        finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact comapIffLiesOver w v
  have isDedekindDomainHeightOneSpectrum_8 : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl isDedekindDomainHeightOneSpectrum_8, finsum_mem_congr rfl hunr,
    sumEqNcard_2, sumEqNcard_2]
  rcases v.isReal_or_isComplex with hvAux | hvAux
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [hvAux.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 hvAux
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, hvAux.mult_eq_two, hk]
    simp
/-- 整理多项式得和式恒等式。 -/
theorem infinitePlaceEqFinrank_8 (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), infinitePlaceEqFinrank_10]
  ring
end NumFieldBelowCond
open NumFieldBelowCond in
/-- 改写后证明NumFieldBelowCond。 -/
theorem toAlgebraOfAlgebraMapEq : NumFieldBelowCond := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have htower : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨finitePlace_3 K, arithmeticSubmodMatrix_6 K, fun W => ⟨valuePos_137 W, algebraMapEqFinitePlace W⟩, fun w => ?_⟩,
      fun f => ?_⟩
  · classical
    refine ⟨(finitePlaceEq_3 (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sumMembership_43, htower]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L,
        (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [infinitePlaceEqFinrank_8, ← mul_assoc, ← Nat.cast_mul, htower]
end Arithmetic.RelativeForm
end
end

/- P.M07078 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.AllDegreesForm
namespace NumFieldFinitePlaceCond_5
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明赋值的上界。 -/
theorem maximalIdealIff_7 (P : FinitePlace F) (x y : F) :
    P x ≤ P y ↔ P.maximalIdeal.valuation F x ≤ P.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq P x, ← FinitePlace.norm_embedding_eq P y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P.maximalIdeal)).le_iff_le
/-- 化简后证明赋值的上界。 -/
theorem maximalIdealIff_9 (P : FinitePlace F) (x y : F) :
    P x < P y ↔ P.maximalIdeal.valuation F x < P.maximalIdeal.valuation F y := by
  simpa only [not_le] using (maximalIdealIff_7 P y x).not
/-- 改写后证明赋值恒等式。 -/
theorem maximalIdealEqWithZero (P : FinitePlace F) {x : F} {n : ℤ} (hx : x ≠ 0) (h : order P x = n) :
    P.maximalIdeal.valuation F x = WithZero.exp (-n) := by
  have hvAux : P.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [← WithZero.exp_log hvAux, ← h, order, neg_neg]
/-- 化简后证明order为零。 -/
theorem hahnSeriesEqZero_2 (P : FinitePlace F) : order P (0 : F) = 0 := by
  simp [order]
variable {k : Type} [Field k] [NumberField k] [Algebra k F]
/-- 改写后证明小于一。 -/
theorem oneStrictBound_25 {w : FinitePlace k} {π : k} (hπ : order w π = 1) : w π < 1 := by
  have h0 : π ≠ 0 := by rintro rfl; simp [hahnSeriesEqZero_2] at hπ
  rw [← map_one w, maximalIdealIff_9, maximalIdealEqWithZero w h0 hπ, map_one, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num
/-- 改写后证明大小关系。 -/
theorem hcastIsDedekindDomainLe {w : FinitePlace k} {π : k} (hπ : order w π = 1) (n : ℤ)
    (hn : w (n : k) < 1) : w (n : k) ≤ w π := by
  have h0 : π ≠ 0 := by rintro rfl; simp [hahnSeriesEqZero_2] at hπ
  have hcast : ((n : 𝓞 k) : k) = (n : k) := by simp
  rw [maximalIdealIff_7, maximalIdealEqWithZero w h0 hπ, ← hcast,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hmem : (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), ← map_one
      (w.maximalIdeal.valuation k), ← maximalIdealIff_9, map_one]
    simpa using hn
  have := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd w.maximalIdeal
      (n : 𝓞 k) 1).mpr
    (by rw [pow_one]; exact Ideal.dvd_span_singleton.mpr hmem)
  simpa using this
/-- 用反证法证明幂为正。 -/
theorem maximalIdealPos {P : FinitePlace F} {w : FinitePlace k} {π : k} {e : ℤ}
    (hP : LiesOver P w) (hπ : order w π = 1) (he : order P (algebraMap k F π) = e) :
    0 < e ∧ P.maximalIdeal.asIdeal ^ (e.toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  obtain ⟨m, hm, hMvPolyEqZero_2⟩ := hP
  have h0 : π ≠ 0 := by rintro rfl; simp [hahnSeriesEqZero_2] at hπ
  have h0Aux : algebraMap k F π ≠ 0 := (map_ne_zero _).mpr h0
  have mvPolyAux_37 := maximalIdealEqWithZero P h0Aux he
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hMvPolyEqZero_2]; exact pow_lt_one₀ (apply_nonneg w π) (oneStrictBound_25 hπ) hm.ne'
  have hEPos : 0 < e := by
    rw [← map_one P, maximalIdealIff_9, mvPolyAux_37, map_one, ← WithZero.exp_zero,
      WithZero.exp_lt_exp] at hlt
    omega
  refine ⟨hEPos, ?_⟩
  have hmax : (P.maximalIdeal.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ _
  have hdvd : P.maximalIdeal.asIdeal ^ e.toNat ∣
      (P.maximalIdeal.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 F)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    intro n hn
    rw [Ideal.under, Ideal.mem_comap] at hn
    rw [Ideal.mem_comap]
    simp only [algebraMap_int_eq, eq_intCast] at hn ⊢
    have hAddBound_16 : P (n : F) < 1 := by
      have := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)
        P.maximalIdeal (n : 𝓞 F)).mpr hn
      rw [← map_one P, maximalIdealIff_9, map_one]
      simpa using this
    have hInstFintypeNeZero : P (n : F) = w (n : k) ^ m := by
      rw [← hMvPolyEqZero_2, map_intCast (algebraMap k F)]
    have hwn : w (n : k) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      exact absurd (hInstFintypeNeZero ▸ hAddBound_16) (not_lt.mpr (one_le_pow₀ hc))
    have hle : P (n : F) ≤ P (algebraMap k F π) := by
      rw [hInstFintypeNeZero, hMvPolyEqZero_2]
      exact pow_le_pow_left₀ (apply_nonneg w _) (hcastIsDedekindDomainLe hπ n hwn) m
    rw [maximalIdealIff_7, mvPolyAux_37] at hle
    have hcast : ((n : 𝓞 F) : F) = (n : F) := by simp
    rw [← hcast, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hle' : P.maximalIdeal.intValuation (n : 𝓞 F) ≤ WithZero.exp (-(e.toNat : ℤ)) := by
      rwa [Int.toNat_of_nonneg hEPos.le]
    exact Ideal.dvd_span_singleton.mp
      ((IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd _ _ _).mp hle')
  exact pow_sub_one_dvd_differentIdeal ℤ P.maximalIdeal.asIdeal e.toNat
    (Ideal.under_ne_bot ℤ P.maximalIdeal.ne_bot) hdvd
/-- 用外延性验证IsCoprime。 -/
theorem isCoprimeMaximalIdeal {P Q : FinitePlace F} (h : P ≠ Q) (a b : ℕ) :
    IsCoprime (P.maximalIdeal.asIdeal ^ a) (Q.maximalIdeal.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne P.maximalIdeal.isMaximal
    Q.maximalIdeal.isMaximal fun h' => h (FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext h')))).pow
/-- 逐步推得属于Real.log。 -/
theorem logBound_83 (s : Finset (FinitePlace F)) (a : FinitePlace F → ℕ)
    (hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ a P) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
      Real.log |(discr F : ℝ)| := by
  have hpos : ∀ P : FinitePlace F, 0 < Ideal.absNorm P.maximalIdeal.asIdeal := fun P =>
    Nat.pos_of_ne_zero fun h => P.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  calc ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
      = Real.log ((∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · exact Finset.sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
        · exact fun P _ => by exact_mod_cast (pow_pos (hpos P) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) :=
        Real.log_le_log (by exact_mod_cast Finset.prod_pos fun P _ => pow_pos (hpos P) _)
          (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
end NumFieldFinitePlaceCond_5
open NumFieldFinitePlaceCond_5 in
/-- 由整数约束推出该结论。 -/
theorem keyMaximalIdeal : NumFieldFinitePlaceCond_5 := by
  intro k F _ _ _ _ _ s e h
  have key : ∀ P ∈ s,
      0 < e P ∧ P.maximalIdeal.asIdeal ^ ((e P).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro P hP
    obtain ⟨w, π, hMvPolyEqZero_2, hπ, he⟩ := h P hP
    exact maximalIdealPos hMvPolyEqZero_2 hπ he
  have hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ ((e P).toNat - 1)) ∣ differentIdeal ℤ (𝓞 F) :=
    Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => isCoprimeMaximalIdeal hPQ _ _) fun P hP => (key P hP).2
  have hsum := logBound_83 s (fun P => (e P).toNat - 1) hdvd
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [logRootDiscr, mul_div_cancel₀ _ hd]
  refine (Finset.sum_congr rfl fun P hP => ?_).trans_le hsum
  have h1 : 1 ≤ (e P).toNat := by have := (key P hP).1; omega
  rw [Nat.cast_sub h1, Nat.cast_one]
  congr 2
  exact_mod_cast (Int.toNat_of_nonneg (key P hP).1.le).symm
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Real Module Function
open AbcStatement (ht)
namespace NumFieldInfinitePlaceCond_8
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出log恒等式。 -/
theorem logEq_111 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (min a b) = log a + log b - log (max a b) := by
  have h := congrArg log (min_mul_max a b)
  rw [log_mul (lt_min ha hb).ne' (lt_max_of_lt_left ha).ne', log_mul ha.ne' hb.ne'] at h
  linarith
omit [NumberField F] in
/-- 由线性关系推出商的上界。 -/
theorem maxBound_42 (w : InfinitePlace F) (y : F) :
    max 1 (w y) / 2 ≤ max (w y) (w (1 - y)) := by
  have h1 : w 1 ≤ w y + w (1 - y) := by
    have := w.1.add_le y (1 - y)
    rw [add_sub_cancel] at this
    exact this
  rw [map_one] at h1
  have hy := le_max_left (w y) (w (1 - y))
  have hy' := le_max_right (w y) (w (1 - y))
  rcases le_total 1 (w y) with h | h
  · rw [max_eq_right h]; linarith [(w.1.nonneg y : 0 ≤ w y)]
  · rw [max_eq_left h]; linarith
/-- 改写后证明max的上界。 -/
theorem maxBound_36 (P : FinitePlace F) (y : F) : max 1 (P y) ≤ max (P y) (P (1 - y)) := by
  have h := P.add_le y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact max_le h (le_max_left _ _)
/-- 改写后证明属于log。 -/
theorem infinitePlaceEqZero_2 {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F))
    (hS : mulSupport (fun P : FinitePlace F => P x) ⊆ S) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log (w x) + ∑ P ∈ S, log (P x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ hS] at h
  have hw : ∀ w : InfinitePlace F, w x ≠ 0 := fun w => (w.pos_iff.mpr hx).ne'
  have hP : ∀ P : FinitePlace F, P x ≠ 0 := fun P => (FinitePlace.pos_iff.mpr hx).ne'
  have h2 := congrArg log h
  rw [log_one, log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hw w))
    (Finset.prod_ne_zero_iff.mpr fun P _ => hP P), log_prod (fun w _ => pow_ne_zero _ (hw w)),
    log_prod (fun P _ => hP P)] at h2
  simpa only [log_pow] using h2
end NumFieldInfinitePlaceCond_8
open NumFieldInfinitePlaceCond_8 in
/-- 用反证法证明该结论。 -/
theorem subNeZeroFinitePlace : NumFieldInfinitePlaceCond_8 := by
  intro F _ _ y hy hy1
  classical
  have submodSubfield_55 : (1 : F) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  set S : Finset (FinitePlace F) := (FinitePlace.hasFiniteMulSupport hy).toFinset ∪
    (FinitePlace.hasFiniteMulSupport submodSubfield_55).toFinset with hSdef
  have hSubMembership : mulSupport (fun P : FinitePlace F => P y) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hS1 : mulSupport (fun P : FinitePlace F => P (1 - y)) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hout : ∀ P, P ∉ S → P y = 1 ∧ P (1 - y) = 1 := fun P hP =>
    ⟨not_not.mp fun h => hP (hSubMembership h), not_not.mp fun h => hP (hS1 h)⟩
  have supportGtLog_2 : ∑ᶠ P : FinitePlace F, log (min (P y) (P (1 - y))) =
      ∑ P ∈ S, log (min (P y) (P (1 - y))) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    obtain ⟨a, b⟩ := hout P h
    exact hP (by simp [a, b])
  have expLeS : ∑ᶠ P : FinitePlace F, log⁺ (P y) = ∑ P ∈ S, log⁺ (P y) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    exact hP (by simp [(hout P h).1])
  have hh := logHeight₁_eq y
  rw [expLeS] at hh
  have pyA := infinitePlaceEqZero_2 hy S hSubMembership
  have p1 := infinitePlaceEqZero_2 submodSubfield_55 S hS1
  have hinf : ∀ w : InfinitePlace F, (w.mult : ℝ) * log (min (w y) (w (1 - y))) ≤
      w.mult * log (w y) + w.mult * log (w (1 - y)) - w.mult * log⁺ (w y) + w.mult * log 2 := by
    intro w
    have ha : 0 < w y := w.pos_iff.mpr hy
    have hb : 0 < w (1 - y) := w.pos_iff.mpr submodSubfield_55
    have hm : log⁺ (w y) - log 2 ≤ log (max (w y) (w (1 - y))) := by
      rw [posLog_eq_log_max_one ha.le, ← log_div (by positivity) two_ne_zero]
      exact log_le_log (by positivity) (maxBound_42 w y)
    rw [logEq_111 ha hb]
    nlinarith [InfinitePlace.one_le_mult (w := w)]
  have hfin : ∀ P : FinitePlace F, log (min (P y) (P (1 - y))) ≤
      log (P y) + log (P (1 - y)) - log⁺ (P y) := by
    intro P
    have ha : 0 < P y := FinitePlace.pos_iff.mpr hy
    have hb : 0 < P (1 - y) := FinitePlace.pos_iff.mpr submodSubfield_55
    rw [logEq_111 ha hb, posLog_eq_log_max_one ha.le]
    have := log_le_log (by positivity) (maxBound_36 P y)
    linarith
  have siA := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hinf w
  have sf := Finset.sum_le_sum fun P (_ : P ∈ S) => hfin P
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at siA sf
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hRkE : (finrank ℚ F : ℝ) * ht y = Height.logHeight₁ y := by
    simp only [AbcStatement.ht]; field_simp
  rw [supportGtLog_2, mul_sub, hRkE, hh]
  rw [hmult] at siA
  nlinarith [log_two_lt_d9]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.One Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithRelativeFormCond_8
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_121 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A)
    (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_113 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ}
    {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aevalEq_121, h, map_smul]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_285 {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f)
    (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aevalEq_113 h, Algebra.smul_def, map_pow, map_natCast]
/-- 改写后证明pderiv恒等式。 -/
theorem pderivEq_6 {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]
/-- 逐点验证系数恒等式。 -/
theorem powerSeriesEqAeval_2 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
/-- 由整数约束推出乘积的上界。 -/
theorem factorialBound_13 (d : ℕ) : 2 * (d + 1).factorial ≤ factorialAux_3 d := by
  unfold factorialAux_3
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _
end ArithRelativeFormCond_8
open ArithRelativeFormCond_8 in
/-- 逐点验证该结论。 -/
theorem mvPolyFactorial : ArithRelativeFormCond_8 := by
  intro hS hG d
  set 𝒮 := rangeCoeffSymbols (X : Fin d → MvPolynomial (Fin d) ℚ) with hMem_30
  have htLeRk : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (htLeRk.2 _ (List.get_mem _ _)).2
  choose ξ hAlgOfSizeGt hξ using hF
  refine ⟨𝒮.length, ξ, htLeRk.1.trans (factorialBound_13 d), fun i => hAlgOfSizeGt i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 hvAux hHeightOneSpectrumAsIdeal
  set a := lmulCharpoly k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 hvAux ?_ ?_
  · intro cc
    obtain ⟨γ, hValueNonneg_24, hγ⟩ := hHeightOneSpectrumAsIdeal cc
    refine ⟨γ, hValueNonneg_24, ?_⟩
    intro g hg hg0
    have hEval44 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [hMem_30, ← hS.1, ← hEval44]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hptAux : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (hValueNonneg_24 l).1.symm
    have hzeroA : aeval a (ξ i) = 0 := by
      rw [aevalEq_285 (hξ i), hptAux, ← powerSeriesEqAeval_2, hg0, mul_zero]
    have h := hγ i hzeroA
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aevalEq_113 (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left
        (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf rEqZero
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aevalEq_285 (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc rEqZero⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aevalEq_285 (pderivEq_6 (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', valuationEq_9, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc
end Arithmetic.RelativeForm
end
end

/- P.M26164 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
open Fintype (card)
/-- 以求和定义l1Aux。 -/
private def l1Aux {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 化简后证明l1Aux恒等式。 -/
private theorem coeffEq_7 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    l1Aux P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
/-- 改写后证明和式的上界。 -/
private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) : l1Aux (P + Q) ≤
    l1Aux P + l1Aux Q := by
  classical
  rw [coeffEq_7 (P + Q) _ support_add, coeffEq_7 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeffEq_7 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 用归纳法证明和式的上界。 -/
private theorem supportBound_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Aux (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Aux (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Aux]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明l1Aux恒等式。 -/
private theorem monomialEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : l1Aux (monomial m c) =
    c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, l1Aux]
  · simp [l1Aux, support_monomial, hc]
/-- 改写后证明l1Aux的上界。 -/
private theorem renameBound {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) :
    l1Aux (rename e P) ≤ l1Aux P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, monomialEqNatAbs]
/-- 改写后证明pderiv的上界。 -/
private theorem pderivEqZero {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub
      (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)
/-- 改写后证明l1Aux的上界。 -/
private theorem pderivLeTotalDegree_4 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    l1Aux (pderiv i P) ≤ P.totalDegree * l1Aux P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportBound_2 _ _).trans ?_
  rw [l1Aux, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, monomialEqNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))
/-- 由hP.1.trans推出BddDegA。 -/
private theorem boundedDegree {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b')
    (hP : BddDegA b P) :
    BddDegA b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 由trans推出BddDegA。 -/
private theorem boundedDegreeRename {σ τ : Type} {b : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ}
    (h : BddDegA b P) :
    BddDegA b (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (renameBound e P).trans h.2⟩
/-- 用归纳法证明foldr的上界。 -/
private theorem foldrLeBddDegree {σ : Type} {b D : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA b P)
    (hD : P.totalDegree ≤ D) (ℓ : List σ) :
    (ℓ.foldr (fun i Q => pderiv i Q) P).totalDegree ≤ D ∧
      BddDegA (b + ℓ.length * D) (ℓ.foldr (fun i Q => pderiv i Q) P) := by
  induction ℓ with
  | nil => exact ⟨hD, by simpa using hP⟩
  | cons i ℓ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(pderivEqZero _ i).trans h1, (pderivEqZero _ i).trans (h2.trans ?_),
      (pderivLeTotalDegree_4 _ i).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    · calc _ ≤ 2 ^ D * 2 ^ (b + ℓ.length * D) := Nat.mul_le_mul (h1.trans Nat.lt_two_pow_self.le) h3
        _ = 2 ^ (b + (ℓ.length + 1) * D) := by rw [← pow_add]; congr 1; ring
/-- 逐点定义stageMultiplicity。 -/
private def stageMultiplicity {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)
/-- 以求和定义mvPolyAux_354。 -/
private def mvPolyAux_354 (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (stageMultiplicity E) 1)
/-- 逐点验证系数恒等式。 -/
private theorem monomialEqP {K : Type} [CommRing K] {s g : ℕ} (P : MvPolynomial (Fin s) K)
    (hP : P.totalDegree ≤ g) : ∑ E : Fin s → Fin (g + 1),
        monomial (stageMultiplicity E) (P.coeff (stageMultiplicity E)) = P := by
  classical
  have hinj : Function.Injective (stageMultiplicity (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [stageMultiplicity] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [stageMultiplicity]⟩
  · simp [notMem_support_iff.1 hd]
/-- 改写后证明系数恒等式。 -/
private theorem elimEqRename {K γ σ : Type} [CommRing K] {s g : ℕ} (c : γ → K)
    (e : Fin s → σ)
    (P : MvPolynomial (Fin s) K) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (stageMultiplicity E)) (mvPolyAux_354 γ e g) = rename e P := by
  conv_rhs => rw [← monomialEqP P hP]
  simp only [subst, mvPolyAux_354, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl,
      Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]
/-- 逐步推得mvPolyAux_354的上界。 -/
private theorem mvPolyLeAdd_9 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (mvPolyAux_354 γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans
      ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (stageMultiplicity E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [stageMultiplicity] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp
/-- 逐步推得BddDegA。 -/
private theorem boundedDegreeMvPoly_26 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    BddDegA ((g + 1) ^ s + (s * g + 1)) (mvPolyAux_354 γ e g) := by
  refine ⟨(mvPolyLeAdd_9 e).trans (Nat.le_add_left _ _), ?_⟩
  have h : l1Aux (mvPolyAux_354 γ e g) ≤ (g + 1) ^ s :=
    calc _ ≤ ∑ toTAux : Fin s → Fin (g + 1), 1 :=
          (supportBound_2 _ _).trans (Finset.sum_le_sum fun E _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul, monomialEqNatAbs]; simp)
      _ = (g + 1) ^ s := by simp
  exact h.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
/-- 用归纳法证明subst恒等式。 -/
private theorem pderivEq_26 {α β F : Type} [CommRing F] (c : α → F) (i : β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (pderiv (Sum.inr i) P) = pderiv i (subst c P) := by
  classical
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]
/-- 用归纳法证明subst恒等式。 -/
private theorem foldrEq_10 {α β F : Type} [CommRing F] (c : α → F) (ℓ : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
        ℓ.foldr (fun i Q => pderiv i Q) (subst c P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons]; rw [pderivEq_26, ih]
/-- 用归纳法证明rename恒等式。 -/
private theorem renameEqFoldr {α β R : Type} [CommRing R] {f : α → β}
    (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (ℓ.foldr (fun i Q => pderiv i Q) P) =
        (ℓ.map f).foldr (fun i Q => pderiv i Q) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, List.map_cons]; rw [← ih, pderiv_rename hf]
/-- 逐点验证subst恒等式。 -/
private theorem elimEq_9 {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) =
        subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl
/-- 由多项式不等式推出幂的上界。 -/
private theorem powLeLog {g s d : ℕ} (hs : 1 ≤ s) (hsdImpl : s ≤ d) :
    g + (g + 1) ^ s ≤ (g + 2) ^ (d + 3) ∧ (g + 1) ^ s + (s * g + 1) * (g + 1) ≤
        (g + 2) ^ (d + 3) := by
  set m := g + 2 with hm
  have hm2Aux : 2 ≤ m := by omega
  have hM : m ^ (d + 3) = m ^ (d + 2) * m := pow_succ _ _
  have h1 : (g + 1) ^ s ≤ m ^ (d + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsmImpl : s ≤ m ^ s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm2Aux s)
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ (d + 2) :=
    calc (s * g + 1) * (g + 1) ≤ (s * m) * m := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ (m ^ s * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmImpl)
      _ = m ^ (s + 2) := by ring
      _ ≤ m ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : g ≤ m ^ (d + 2) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  have h4 : 2 * m ^ (d + 2) ≤ m ^ (d + 3) := by rw [hM, mul_comm]; exact Nat.mul_le_mul_left _ hm2Aux
  constructor <;> omega
/-- 由div_nonneg推出ht非负。 -/
private theorem valueNonneg_54 {k : Type} [Field k] [NumberField k] (x : k) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
/-- 逐点验证LiftCardCondCond。 -/
theorem cutUniv : LiftCardCondCond := by
  intro cut k _ _ d g 𝓛 c a h hS onePosInl_2 arithmeticAllDegreesForm
  classical
  obtain ⟨H, hH0, coeffAux_60, hSumElim_2, cardFinset⟩ := arithmeticAllDegreesForm
  set T := Finset.univ.map 𝓛.e with hT
  let toT : Fin 𝓛.s → T := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have hInjectiveEq_20 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, hCutEqMin⟩ := cut (Fin d) k k T (fun i => subst c (𝓛.R i)) a (rename toT H) onePosInl_2
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => hH0 (rename_injective _ hInjectiveEq_20 (by rw [h', map_zero])))
    (by rw [aeval_rename]; rw [← coe_aeval_eq_eval] at cardFinset; exact cardFinset)
  obtain ⟨j₀, -, hMulLeAdd⟩ := Finset.mem_map.1 j.2
  rw [← hMulLeAdd] at hCutEqMin
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans coeffAux_60)
  have hs1 : 1 ≤ 𝓛.s := Fin.pos j₀
  have hsdImpl : 𝓛.s ≤ d := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  obtain ⟨hOneLeSz, hPowEq_110⟩ := powLeLog (g := g) hs1 hsdImpl
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun m => (J.equivFin.symm m : Fin 𝓛.s)
  have injectiveIndex_3 : Function.Injective index :=
      fun m m' hm => J.equivFin.symm.injective (Subtype.ext hm)
  have hNeA : ∀ m, index m ≠ j₀ := fun m => (Finset.mem_erase.1 (J.equivFin.symm m).2).1
  have hcover : ∀ m, m ≠ j₀ → ∃ m', index m' = m := fun m hm =>
    ⟨J.equivFin ⟨m, Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → k := Sum.elim c fun E => H.coeff (stageMultiplicity E)
  let D := (ℓ.map Subtype.val).foldr (fun i P => pderiv (Sum.inr i) P) (mvPolyAux_354 𝓛.γ 𝓛.e g)
  let renameAux_8 : V.SubIffFam.IsAlgClosedCharZeroCond_2 (Fin d) 0 :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := fun _ => 0
      s := J.card
      e := ⟨fun m => 𝓛.e (index m), 𝓛.e.injective.comp injectiveIndex_3⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => i.elim0 }
  have hmapAux : Finset.univ.map renameAux_8.e = T.erase (𝓛.e j₀) := by
    ext y
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h' => hNeA m (𝓛.e.injective h'), index m, rfl⟩
    · rintro ⟨hy, m, rfl⟩
      obtain ⟨m', hm'⟩ := hcover m fun h' => hy (h' ▸ rfl)
      exact ⟨m', show 𝓛.e (index m') = 𝓛.e m by rw [hm']⟩
  have hR : (fun i => subst c' (renameAux_8.R i)) = Function.update (fun i => subst c (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
          (𝓛.e j₀)) = _
      rw [Function.update_self, foldrEq_10, elimEqRename c 𝓛.e H coeffAux_60,
        renameEqFoldr Subtype.val_injective, rename_rename]
      rfl
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i))
          (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, elimEq_9]
  have hetale : LamAevalCond renameAux_8 c' a := by
    show AevalPderivCond (Finset.univ.map renameAux_8.e) (fun i => subst c' (renameAux_8.R i)) a
    rw [hmapAux, hR]
    exact hCutEqMin
  have h0 : 0 ≤ h := (valueNonneg_54 _).trans (hSumElim_2 0)
  refine ⟨renameAux_8, c', ⟨?_, fun i => ?_, fun i => i.elim0⟩, hetale, ?_, ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ _
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right hS.1 _).trans hOneLeSz
  · show BddDegA _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      have hD := (foldrLeBddDegree (boundedDegreeMvPoly_26 (γ := 𝓛.γ) (g := g) 𝓛.e)
        (mvPolyLeAdd_9 𝓛.e) ((ℓ.map Subtype.val).map Sum.inr)).2
      rw [List.foldr_map] at hD
      refine boundedDegree ?_ hD
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + ℓ.length * (𝓛.s * g + 1) ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact boundedDegree ((by omega : g ≤ g + (g + 1) ^ 𝓛.s).trans hOneLeSz)
          (boundedDegreeRename _ (hS.2.1 i))
  · show J.card + 1 = 𝓛.s
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [height, height, Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (stageMultiplicity E)) ≤ ((g + 1 : ℝ)) ^ 𝓛.s * h := by
      refine (Finset.sum_le_sum fun E _ => hSumElim_2 _).trans ?_
      simp
    have h2 : ((g + 1 : ℝ)) ^ 𝓛.s * h ≤ ((g : ℝ) + 1) ^ d * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) hsdImpl) h0
    linarith
end Arithmetic.RelativeForm
end
end

/- P.M32267 -/
/- 比较嵌套幂函数与二层幂塔。 -/
section
namespace Arithmetic.RelativeForm
open E E.LamStmt AllDegreesForm AllDegreesForm.SlopeReduction AllDegreesForm.UniformVojtaSteps V.SubIffFam
open SubIffFamCond_2 (belowAux_4)
open TowerConstsAux (belowAux_3)
/-- 分别控制辅助常数中的平方、乘积和迭代幂，累积指数损失。 -/
theorem belowAux_22 {j x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (ha : a ≤ 2 ^ x)
    (hk : BelowA 0 (j + 2 * x + 100) 0 k) : BelowA 0 (j + 36 * x + 460) 0 (towerConstantsMax_2 n a k) := by
  have c := @belowBelow 0 (j + 2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold towerConstantsMax_2 arithmeticAllDegreesForm_9 TowerConstsAux.ar16 towerConstantsMax constantFamilyComparisonConstant_3 constantFamilyComparisonConstant
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : BelowA 0 (j + 2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : BelowA 0 (j + 9 * x + 145) 0 (RationalAbc.towerSz2 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    belowAux_4 (belowAux_3
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize RationalAbc.towerSz2 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @belowBelow 0 (j + 9 * x + 145) (by omega)
  have h2 : BelowA 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := SubIffFamCond_2.belowConstantFamily (y := j + 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (belowAux_4 (belowAux_3 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).isTranscendenceBasisA
  have m := ((belowAux_4 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((belowAux_4 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := belowAux_4 (belowAux_3 Q (powBoundAux_146 h₀ hn)) (show _ ≤ j + 36 * x + 420 by omega)
  have u := @belowBelow 0 (j + 36 * x + 420) (by omega) 1
  have A := belowAux_4 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ j + 36 * x + 420 by omega)
  have A' := belowAux_4 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ j + 36 * x + 420 by omega)
  exact belowAux_4 ((A'.mul (((A.mul (((M.add u).mul (belowAux_4 T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_96 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (y : ℕ) : (y + 2) ^ 10000 ≤ G' y := by
  have one : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => le_trans ((Nat.pow_le_pow_left (by omega) 100).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2))) (h.1.2 b)
  have up : ∀ b, b ≤ G b := fun b => ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)).trans (one b)
  calc (y + 2) ^ 10000 = ((y + 2) ^ 100) ^ 100 := (pow_mul _ 100 100)
    _ ≤ (G y + 2) ^ 100 := Nat.pow_le_pow_left ((one y).trans (Nat.le_add_right _ 2)) 100
    _ ≤ G^[7] (G (G y)) := (one _).trans (Function.id_le_iterate_of_id_le up 7 _)
    _ ≤ G' y := h.2 y
/-- 由整数约束推出towerConstantsMax_2的上界。 -/
theorem powBoundAux_942 {n y : ℕ} (h₀ : 0 < n) (hn : n ≤ y) (k : ℕ) :
    towerConstantsMax_2 n y k ≤ (k + 2) ^ (y + 2) ^ 10000 ∧ maxConstantFamily n ≤ (y + 2) ^ 10000 := by
  obtain ⟨x, hx, hx'⟩ : ∃ x, 2 ^ x ≤ y ∧ y < 2 ^ (x + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two y⟩
  obtain ⟨i, hi, hi'⟩ : ∃ i, 2 ^ i ≤ k + 2 ∧ k + 2 < 2 ^ (i + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two _⟩
  have i0 : i ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨j, hj, hj'⟩ : ∃ j, 2 ^ j ≤ i ∧ i < 2 ^ (j + 1) :=
    ⟨_, Nat.pow_log_le_self 2 i0, Nat.lt_pow_succ_log_self one_lt_two _⟩
  have hy : y ≤ 2 ^ (x + 20) := hx'.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have facBd : 2 ^ (x * 36 + 1180) ≤ (y + 2) ^ 10000 :=
    calc 2 ^ (x * 36 + 1180) = (2 ^ x) ^ 36 * 2 ^ 1180 := by rw [pow_add, pow_mul]
      _ ≤ (y + 2) ^ 36 * (y + 2) ^ 1180 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = (y + 2) ^ (36 + 1180) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk : BelowA 0 (j + 1) 0 k := ((Nat.le_add_right k 2).trans hi'.le).trans (Nat.pow_le_pow_right two_pos hj')
  refine ⟨?_, ((powBoundAux_146 h₀ (hn.trans hy)).trans (Nat.pow_le_pow_right two_pos (by omega))).trans facBd⟩
  calc towerConstantsMax_2 n y k ≤ 2 ^ 2 ^ (j + (x * 36 + 1180)) :=
        belowAux_4 (y' := j + (x * 36 + 1180))
          (belowAux_22 (j := j) (by omega) h₀ (hn.trans hy) hy (belowAux_4 hk (by omega))) (by omega)
    _ = (2 ^ 2 ^ j) ^ 2 ^ (x * 36 + 1180) := by rw [pow_add, pow_mul]
    _ ≤ (k + 2) ^ 2 ^ (x * 36 + 1180) := Nat.pow_le_pow_left ((Nat.pow_le_pow_right two_pos hj).trans hi) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) facBd
/-- 将常数的上界代入斜率估计，借助单调性扩大误差。 -/
theorem maxStep : ExplicitInequalitiesCond_3 := by
  intro maxAux_9 a G G' step F _ _ ι κ _ _ n s y k J hy hk hn hJA
  obtain ⟨factor, exponent⟩ := powBoundAux_942 hn (show n ≤ y by omega) k
  have le := powBoundAux_96 step y
  replace factor := factor.trans (Nat.pow_le_pow_right (by omega) le)
  refine ExplicitInequalities.ValCondBaseBoundCond.mulLeMulOfNonnegRightCastLe_2 (maxAux_9 n y hn (by omega) F ι κ s k J (by omega) (by omega) (by omega) hk ?_) factor
  refine (((logBound_18 _ F).2.1 _ _ factor).trans ((logBound_18 _ F).2.2.2.1 _ _ (exponent.trans le))).trans ?_
  simpa [SlopeReduction.exLogCard, logFinrank] using hJA
end Arithmetic.RelativeForm
end
