import Conjectures.Goldbach.AlreadSumProduct.SizeArithmetic
import Conjectures.Goldbach.AlreadSumProduct.GrowthSteps

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 跟踪代数运算中的次数与系数界。研究正则参数化在代入和求导下的变化。 -/

/- P.M15831 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory (supportCoeffLeTotalDegree pderivEqZero supportCoeffEqZero supportCoeffEq supportCoeffBound_3
  supportCoeffLeNatAbs)
open Fintype (card)
namespace DualCondCond_3
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 size (L + 1) = size L * size L。 -/ theorem sizeEq_6 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]
/-- 证明 2 ^ L + 1 ≤ size L。 -/ theorem powLeSize_3 (L : ℕ) : 2 ^ L + 1 ≤ size L :=
  Nat.lt_two_pow_self
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_2 {σ : Type} {X a b : ℕ} (hX : 1 ≤ X) (hab : a ≤ b) {P : MvPolynomial σ ℤ} (h : MatDer X a P) :
    MatDer X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right hX hab)⟩
/-- 证明所给表示的规模界。 -/ theorem sizedAux {σ K : Type} [CommRing K] {X L L' : ℕ} (hX : 1 ≤ X) (hL : L ≤ L') {y : σ → K} {f : K}
    (h : Sized X L y f) : Sized X L' y f := by
  obtain ⟨P, hP, hs, hvAux⟩ := h
  exact ⟨P, hP, sizeAux_2 hX (sizeBound_2 hL) hs, hvAux⟩
/-- 证明多项式的次数及系数界。 -/ theorem matrixGt_11 {σ : Type} (X b : ℕ) : MatDer X b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by rw [supportCoeffEqZero]; exact Nat.zero_le _⟩
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_78 {σ : Type} {X b : ℕ} (hX : 1 ≤ X) (hb : 1 ≤ b) (i : σ) :
    MatDer X b (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).trans_le hb, ?_⟩
  rw [MvPolynomial.X, supportCoeffLeNatAbs]
  exact Nat.one_le_pow _ _ (by omega)
/-- 证明多项式的次数及系数界。 -/ theorem submodMatrixRename {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : MatDer X b P) {f : σ → τ}
    (hf : Function.Injective f) : MatDer X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : supportCoeff (rename f P) = supportCoeff P := by
    unfold supportCoeff
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2
/-- 证明多项式的次数及系数界。 -/ theorem sumAlgEquivCoeff {α β : Type} {X b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : MatDer X b P)
    (m : α →₀ ℕ) : MatDer X b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have hdegAux : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (hdegAux n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold supportCoeff
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
/-- 证明所给表示的规模界。 -/ theorem sizedAux_20 {σ τ K : Type} [CommRing K] {X L : ℕ} {z : σ → K} {w : τ → K} {φ : σ → τ}
    (hφ : Function.Injective φ) (hz : ∀ i, z i = w (φ i)) {f : K} (h : Sized X L z f) : Sized X L w f := by
  obtain ⟨P, hP, hs, hvAux⟩ := h
  have hinj : Function.Injective (Option.map φ) := Option.map_injective hφ
  refine ⟨rename (Option.map φ) P, fun h0 => hP (rename_injective _ hinj (by rw [h0, map_zero])),
    submodMatrixRename hs hinj, ?_⟩
  have hc : (fun o : Option τ => o.elim f w) ∘ Option.map φ = fun o => o.elim f z := by
    funext o
    cases o <;> simp [hz]
  rw [aeval_rename, hc]
  exact hvAux
/-- 证明所给表示的规模界。 -/ theorem sizedAux_22 {V β K : Type} [CommRing K] {X L : ℕ} (U : Finset V) (x : V → K) {g : β → V}
    (hU : ∀ v ∈ U, ∃ b, g b = v) {f : K} (h : Sized X L (fun t : U => x t) f) :
    Sized X L (x ∘ g) f := by
  refine sizedAux_20 (φ := fun t : U => Classical.choose (hU t.1 t.2)) (fun t t' httAux => ?_)
    (fun t => ?_) h
  · have h1 := Classical.choose_spec (hU t.1 t.2)
    have h2 := Classical.choose_spec (hU t'.1 t'.2)
    exact Subtype.ext (h1.symm.trans ((congrArg g httAux).trans h2))
  · simp only [Function.comp_apply, Classical.choose_spec (hU t.1 t.2)]
/-- 证明所给表示的规模界。 -/ theorem sizedAux_24 {α ι K S : Type} [Field K] [CommRing S] [Algebra S K] {X L : ℕ} {w : α → K}
    {y : ι → K} {f : K} (hw : AlgebraicIndependent S w) (lift : Option ι → S)
    (hlift : ∀ o, algebraMap S K (lift o) = o.elim f y) (h : Sized X L (Sum.elim w y) f) : Sized X L y f := by
  obtain ⟨P, hP, hs, hvAux⟩ := h
  set e : Option (α ⊕ ι) → α ⊕ Option ι := fun o => o.elim (Sum.inr none) (Sum.elim Sum.inl fun l => Sum.inr (some l))
  have he : Function.Injective e := by
    rintro (_ | a | l) (_ | a' | l') h <;> simp_all [e]
  set P₂ := sumAlgEquiv ℤ α (Option ι) (rename e P)
  have hP₂ : P₂ ≠ 0 := by
    simp only [P₂, ne_eq, EmbeddingLike.map_eq_zero_iff]
    intro h0
    exact hP (rename_injective _ he (by rw [h0, map_zero]))
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hP₂
  have key : ∀ R : MvPolynomial (α ⊕ Option ι) ℤ,
      aeval w (map (aeval lift).toRingHom (sumAlgEquiv ℤ α (Option ι) R)) =
        aeval (Sum.elim w fun o => algebraMap S K (lift o)) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => rw [sumAlgEquiv_C_inl]; simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      rcases n with i | j
      · simp [sumAlgEquiv_X_inl]
      · simp [sumAlgEquiv_X_inr]
  have hzeroA : map (aeval lift).toRingHom P₂ = 0 := by
    refine algebraicIndependent_iff_injective_aeval.mp hw ?_
    have hc : (Sum.elim w fun o => algebraMap S K (lift o)) ∘ e = fun o => o.elim f (Sum.elim w y) := by
      funext o
      rcases o with _ | a | l <;> simp [e, hlift]
    rw [key, map_zero, aeval_rename, hc]
    exact hvAux
  have hvalAux : ∀ c : MvPolynomial (Option ι) ℤ, aeval (fun o => o.elim f y) c = algebraMap S K (aeval lift c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, hlift]
  refine ⟨P₂.coeff m, hm, sumAlgEquivCoeff (submodMatrixRename hs he) m, ?_⟩
  rw [hvalAux]
  have := congrArg (fun q => q.coeff m) hzeroA
  have h0 : aeval lift (P₂.coeff m) = 0 := by simpa [coeff_map] using this
  rw [h0, map_zero]
/-- 归纳得所列各项总次数条件。 -/ theorem pderivLeSupportCoeff_2 {σ : Type} (i : σ) {X D : ℕ} {P : MvPolynomial σ ℤ} (hP : MatDer X D P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ D ∧ supportCoeff ((pderiv i)^[k] P) ≤ D ^ k * X ^ D := by
  induction k with
  | zero => exact ⟨hP.1, by simpa using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderivEqZero _ i).trans ih.1, (supportCoeffLeTotalDegree _ i).trans ?_⟩
    calc _ ≤ D * (D ^ k * X ^ D) := Nat.mul_le_mul ih.1 ih.2
      _ = D ^ (k + 1) * X ^ D := by ring
/-- 估计 size L ^ k * X ^ size L 的上界。 -/ theorem sizeBound_6 {X L k : ℕ} (hX : 2 ≤ X) (hk : k ≤ size L) :
    size L ^ k * X ^ size L ≤ X ^ size (L + 1) := by
  have h1 : size L ^ k ≤ X ^ (2 ^ L * size L) :=
    calc size L ^ k ≤ size L ^ size L := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by simp [size])) hk
      _ = 2 ^ (2 ^ L * size L) := by rw [size, ← pow_mul]
      _ ≤ X ^ (2 ^ L * size L) := Nat.pow_le_pow_left hX _
  calc size L ^ k * X ^ size L ≤ X ^ (2 ^ L * size L) * X ^ size L := Nat.mul_le_mul_right _ h1
    _ = X ^ ((2 ^ L + 1) * size L) := by rw [← pow_add]; ring_nf
    _ ≤ X ^ size (L + 1) := by
      rw [sizeEq_6]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (powLeSize_3 L))
/-- 选取 Q 使 MatDer X (size (L + 1)) Q。 -/ theorem valuationEqOne_21 {σ K : Type} [Field K] [CharZero K] {X L : ℕ} {T : σ → K} (hT : AlgebraicIndependent ℚ T) (hX : 2 ≤ X)
    {g : K} (h : Sized X L T g) : ∃ Q : MvPolynomial (Option σ) ℤ, MatDer X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim g T) Q = 0 ∧ aeval (fun o : Option σ => o.elim g T) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, hH0, boundedDegree_138, hAevalEq_5⟩ := h
  set q := CardAbs.SmCol.aevalEq_20 T H with hq
  have hinj : Function.Injective (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have hq0Aux : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hH0)
  have oneLeExpExp : q.IsRoot g := by rw [Polynomial.IsRoot, hq, CardAbs.SmCol.aevalEqEqAeval]; exact hAevalEq_5
  set m := q.rootMultiplicity g with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Aux).mpr oneLeExpExp
  have hNeA : (Polynomial.derivative^[m] q).eval g ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero g hq0Aux)
  have hmgAux : m ≤ size L := by
    have hdegAux : m ≤ q.natDegree := by
      by_contra h
      exact hNeA (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegAux.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans boundedDegree_138.1
  have hiterImpl : ∀ k, CardAbs.SmCol.aevalEq_20 T ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', CardAbs.SmCol.aevalEqEqPoly, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := pderivLeSupportCoeff_2 none boundedDegree_138 (m - 1)
    refine ⟨h1.trans (sizeBound_2 (Nat.le_succ L)), h2.trans (sizeBound_6 hX (by omega))⟩
  · rw [← CardAbs.SmCol.aevalEqEqAeval, hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← CardAbs.SmCol.aevalEqEqAeval, hiterImpl, Nat.succ_eq_add_one, hsucc]
    exact hNeA
/-- 给出 d (aeval z Q) 的等价表达式。 -/ theorem mvPolyEq_9 {σ K : Type} [Fintype σ] [Field K] [CharZero K] (d : Derivation ℚ K K) (z : σ → K)
    (Q : MvPolynomial σ ℤ) : d (aeval z Q) = ∑ i, aeval z (pderiv i Q) * d (z i) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ x, aeval z (pderiv x (p * X i)) = (if i = x then aeval z p else 0) + z i * aeval z (pderiv x p) := by
      intro x
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
/-- 给出代入值的等价表达式。 -/ theorem aevalEq_663 {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K] (D : σ → Derivation ℚ K K)
    {T : σ → K} (hD : ∀ i j, D i (T j) = if i = j then 1 else 0) {g : K} {Q : MvPolynomial (Option σ) ℤ}
    (hQ : aeval (fun o : Option σ => o.elim g T) Q = 0) (i : σ) :
    aeval (fun o : Option σ => o.elim g T) (pderiv (some i) Q) =
      -(aeval (fun o : Option σ => o.elim g T) (pderiv none Q) * D i g) := by
  have h := mvPolyEq_9 (D i) (fun o : Option σ => o.elim g T) Q
  rw [hQ, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  linear_combination -h
/-- 归纳得 pderiv v (rename φ Q) = 0。 -/ theorem pderivEqZero_3 {σ V : Type} {φ : σ → V} {v : V} (hvAux : v ∉ Set.range φ) (Q : MvPolynomial σ ℤ) :
    pderiv v (rename φ Q) = 0 := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have : φ i ≠ v := fun h => hvAux ⟨i, h⟩
    simp [hp, pderiv_X, this]
/-- 给出有限和的等价表达式。 -/ theorem aevalEq_53 {σ V K : Type} [Fintype σ] [Fintype V] [CommRing K] {φ : σ → V}
    (hφ : Function.Injective φ) (c x : V → K) (Q : MvPolynomial σ ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename φ Q)) = ∑ i, c (φ i) * aeval (x ∘ φ) (pderiv i Q) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun v hvAux => ?_) (fun i => ?_)).symm
  · rw [pderivEqZero_3 hvAux, map_zero, mul_zero]
  · rw [pderiv_rename hφ, aeval_rename]
/-- 证明 1 + X ^ size L ≤ X ^ size (L + 1)。 -/ theorem sizeBound_8 {X : ℕ} (hX : 2 ≤ X) (L : ℕ) : 1 + X ^ size L ≤ X ^ size (L + 1) := by
  have h2 : 2 ≤ size L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow))
  have h1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  calc 1 + X ^ size L ≤ X ^ size L * X := by nlinarith
    _ = X ^ (size L + 1) := (pow_succ _ _).symm
    _ ≤ X ^ size (L + 1) := Nat.pow_le_pow_right (by omega) (by rw [sizeEq_6]; nlinarith)
/-- 证明 1 ≤ size L。 -/ theorem oneLeMax (L : ℕ) : 1 ≤ size L := Nat.one_le_two_pow
/-- 估计 card (Option (Fin s ⊕ ι)) 的上界。 -/ theorem rkLeNcard {a s : ℕ} {ι : Type} [Fintype ι] (hsa : s ≤ a) (hι : card ι ≤ 2 ^ a) :
    card (Option (Fin s ⊕ ι)) ≤ 2 ^ (a + 2) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  rw [pow_add]
  omega
/-- 取值为 some (o.elim (Sum.inr l) Sum.inl)。 -/ def algebraMapEq_9 {s : ℕ} {ι : Type} (l : ι) (o : Option (Fin s)) : Option (Fin s ⊕ ι) := some (o.elim (Sum.inr l) Sum.inl)
/-- 证明单射性。 -/ theorem injectiveLead {s : ℕ} {ι : Type} (l : ι) : Function.Injective (algebraMapEq_9 (s := s) l) := by
  rintro (_ | j) (_ | j') h <;> simp_all [algebraMapEq_9]
/-- 给出有限和的等价表达式。 -/ theorem aevalEqInr_4 {s : ℕ} {ι K : Type} [Fintype ι] [CommRing K] (l : ι) (c x : Option (Fin s ⊕ ι) → K)
    (Q : MvPolynomial (Option (Fin s)) ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename (algebraMapEq_9 l) Q)) = c (some (Sum.inr l)) * aeval (x ∘ algebraMapEq_9 l) (pderiv none Q) +
      ∑ j, c (some (Sum.inl j)) * aeval (x ∘ algebraMapEq_9 l) (pderiv (some j) Q) := by
  rw [aevalEq_53 (injectiveLead l), Fintype.sum_option]
  rfl
/-- 证明所给表示的规模界。 -/ theorem sizedDim_2 (hEt : CharZeroMvPolyCond_47) {a X L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {T : Fin s → K} {y : ι → K} (hT : AlgebraicIndependent ℚ T) (hsa : s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X)
    (hι : card ι ≤ 2 ^ a) (hy : ∀ l, Sized X L T (y l)) (P : MvPolynomial ι ℤ) (hP : MatDer X (size L) P) :
    Sized X (L + dimA a 1) T (aeval y P) := by
  classical
  choose Q hQs hAevalGtElim hQ1Aux using fun l => valuationEqOne_21 hT hX (hy l)
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim (aeval y P) (Sum.elim T y)
  have hxe : ∀ l, x ∘ algebraMapEq_9 l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  set ψ : ι → Option (Fin s ⊕ ι) := fun l => some (Sum.inr l)
  have hψ : Function.Injective ψ := fun l l' h => by simpa [ψ] using h
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ :=
    fun v => v.elim (MvPolynomial.X none - rename ψ P) (Sum.elim (fun _ => 0) fun l => rename (algebraMapEq_9 l) (Q l))
   
  set U : Finset (Option (Fin s ⊕ ι)) := Finset.univ.image fun j => some (Sum.inl j)
  have hρ : ∀ v, MatDer X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · have hr := submodMatrixRename hP hψ
      refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
      · rw [totalDegree_X]; exact oneLeMax _
      · exact hr.1.trans (sizeBound_2 (Nat.le_succ L))
      · show supportCoeff (MvPolynomial.X none - rename ψ P) ≤ _
        rw [sub_eq_add_neg]
        refine (supportCoeffBound_3 _ _).trans ?_
        rw [supportCoeffEq, MvPolynomial.X, supportCoeffLeNatAbs]
        exact (Nat.add_le_add_left hr.2 _).trans (sizeBound_8 hX L)
    · exact matrixGt_11 _ _
    · exact submodMatrixRename (hQs l) (injectiveLead l)
  have hByEq_69 : AevalPderivCond U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · have hXRepEqHahnSeries : x ∘ ψ = y := rfl
        show aeval x (MvPolynomial.X none - rename ψ P) = 0
        rw [map_sub, aeval_X, aeval_rename, hXRepEqHahnSeries]
        exact sub_self _
      · show aeval x 0 = 0
        exact map_zero _
      · show aeval x (rename (algebraMapEq_9 l) (Q l)) = 0
        rw [aeval_rename, hxe]
        exact hAevalGtElim l
    · have hinl : ∀ j, c (some (Sum.inl j)) = 0 := fun j =>
        hc0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hinr : ∀ l, c (some (Sum.inr l)) = 0 := by
        intro l
        have h := hc (some (Sum.inr l)) (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (algebraMapEq_9 l) (Q l))) = 0 at h
        rw [aevalEqInr_4, hxe] at h
        simp only [hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (hQ1Aux l)
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (MvPolynomial.X none - rename ψ P)) = 0 at h
        simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at h
        rw [aevalEq_53 hψ] at h
        simp only [ψ, hinr, zero_mul, Finset.sum_const_zero, sub_zero, pderiv_X, Pi.single_apply] at h
        simpa using h
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := hEt a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (rkLeNcard hsa hι) (by omega) hX hρ
    (mvPolyAux_78 (by omega) (oneLeMax _) none) hByEq_69
  rw [aeval_X] at hS
  have hS' := sizedAux_22 U x (g := fun j : Fin s => some (Sum.inl j))
    (fun v hvAux => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hvAux; exact ⟨j, rfl⟩) hS
  refine sizedAux (by omega) ?_ hS'
  simp only [dimA, pow_one]
  omega
/-- 证明所给表示的规模界。 -/ theorem sizedDim_4 (finrankAux_22 : DualCond_2) (sumElimAux_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (hEt : CharZeroMvPolyCond_47) {a X L s : ℕ}
    {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K} {y : ι → K} (hT : IsTranscendenceBasis ℚ T)
    (hsa : s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, Sized X L T (y l)) {f : K}
    (hf : Sized X L T f) (hyi : AlgebraicIndependent ℚ y) (hfaAux : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f) :
    Sized X (L + dimA a 1) y f := by
  classical
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y ∪ Set.range T)) K :=
    AlgebraicIndependent.matroid_spanning_iff.mp
      ((AlgebraicIndependent.matroid_spanning_iff.mpr hT.isAlgebraic).superset Set.subset_union_right
        (Set.subset_univ _))
  obtain ⟨u, hyuAux, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range y)
    (Set.range y ∪ Set.range T) Set.subset_union_left hyi.to_subtype_range
  set B : Set (Fin s) := {j | T j ∈ u ∧ T j ∉ Set.range y}
  set w : B → K := fun b => T b
  have hginj : Function.Injective (Sum.elim w y) :=
    Function.Injective.sumElim (hT.1.injective.comp Subtype.val_injective) hyi.injective
      fun b l h => b.2.2 ⟨l, h.symm⟩
  have hrange : Set.range (Sum.elim w y) = u := by
    rw [Set.Sum.elim_range]
    ext z
    constructor
    · rintro (⟨b, rfl⟩ | ⟨l, rfl⟩)
      · exact b.2.1
      · exact hyuAux ⟨l, rfl⟩
    · intro hz
      by_cases hzy : z ∈ Set.range y
      · exact Or.inr hzy
      · rcases hut hz with h | ⟨j, rfl⟩
        · exact absurd h hzy
        · exact Or.inl ⟨⟨j, hz, hzy⟩, rfl⟩
  have hbasis : IsTranscendenceBasis ℚ (Sum.elim w y) := (isTranscendenceBasis_subtype_range hginj).1 (hrange ▸ hu)
  have hcardB : card B + card ι = s := by
    have h := hbasis.cardinalMk_eq hT
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin] at h
    exact_mod_cast h
  have hCardEq_11 : card {j // j ∉ B} = card ι := by
    have h1 := Fintype.card_subtype_compl (p := (· ∈ B))
    have h2 : card {j // j ∈ B} = card B := Fintype.card_congr (Equiv.refl _)
    rw [Fintype.card_fin] at h1
    omega
  have e : {j // j ∉ B} ≃ ι := Fintype.equivOfCardEq hCardEq_11
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  have hgbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Sum.elim w y) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hbasis
  obtain ⟨D, -, hD⟩ := finrankAux_22 K ⊥ s T hbot
  choose Q hQs hAevalGtElim hQ1Aux using fun l => valuationEqOne_21 hT.1 hX (hy l)
  obtain ⟨matrixAux_56, hMatrix_39, hMatrixEq_107, hMatrix_45⟩ := valuationEqOne_21 hT.1 hX hf
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim f (Sum.elim T y)
  have hxe : ∀ l, x ∘ algebraMapEq_9 l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  have hφ : Function.Injective (Option.map (Sum.inl : Fin s → Fin s ⊕ ι)) := Option.map_injective Sum.inl_injective
  have hxf : x ∘ Option.map Sum.inl = fun o => o.elim f T := by
    funext o; cases o <;> rfl
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ := fun v => v.elim (rename (Option.map Sum.inl) matrixAux_56)
    (Sum.elim (fun j => if h : j ∈ B then 0 else rename (algebraMapEq_9 (e ⟨j, h⟩)) (Q (e ⟨j, h⟩))) fun _ => 0)
  set U : Finset (Option (Fin s ⊕ ι)) :=
    Finset.univ.filter fun v => v.elim False (Sum.elim (fun j => j ∈ B) fun _ => True)
  have hρ : ∀ v, MatDer X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · exact submodMatrixRename hMatrix_39 hφ
    · show MatDer X _ (if h : j ∈ B then 0 else _)
      split_ifs
      · exact matrixGt_11 _ _
      · exact submodMatrixRename (hQs _) (injectiveLead _)
    · exact matrixGt_11 _ _
  have hInlEqRename : ∀ j (hj : j ∉ B), ρ (some (Sum.inl j)) = rename (algebraMapEq_9 (e ⟨j, hj⟩)) (Q (e ⟨j, hj⟩)) := fun j hj => by
    simp [ρ, hj]
  have hByEq_69 : AevalPderivCond U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · show aeval x (rename (Option.map Sum.inl) matrixAux_56) = 0
        rw [aeval_rename, hxf]
        exact hMatrixEq_107
      · by_cases hj : j ∈ B
        · simp [ρ, hj]
        · rw [hInlEqRename j hj, aeval_rename, hxe]
          exact hAevalGtElim _
      · show aeval x 0 = 0
        exact map_zero _
    · have hinr : ∀ l, c (some (Sum.inr l)) = 0 := fun l => hc0 _ (by simp [U])
      have hInlEq_52 : ∀ j ∈ B, c (some (Sum.inl j)) = 0 := fun j hj => hc0 _ (by simp [U, hj])
      have mulLeAdd : ∀ l, ∑ j, c (some (Sum.inl j)) * D j (y l) = 0 := by
        intro l
        obtain ⟨⟨j, hj⟩, rfl⟩ := e.surjective l
        have h := hc (some (Sum.inl j)) (by simp [U, hj])
        rw [hInlEqRename j hj, aevalEqInr_4, hxe, hinr, zero_mul, zero_add] at h
        simp only [aevalEq_663 D hD (hAevalGtElim _)] at h
        have h2 : -aeval (fun o : Option (Fin s) => o.elim (y (e ⟨j, hj⟩)) T) (pderiv none (Q (e ⟨j, hj⟩))) *
            ∑ j', c (some (Sum.inl j')) * D j' (y (e ⟨j, hj⟩)) = 0 := by
          rw [Finset.mul_sum, ← h]
          exact Finset.sum_congr rfl fun j' _ => by ring
        exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (hQ1Aux _))
      set d : Derivation ℚ K K := ∑ j, c (some (Sum.inl j)) • D j
      have hd : ∀ z, d z = ∑ j, c (some (Sum.inl j)) * D j z := fun z => by
        simp [d]
      have hd0Aux : d = 0 := by
        refine sumElimAux_5 K ⊥ K (B ⊕ ι) (Sum.elim w y) hgbot d (fun z hz => ?_) (fun i => ?_)
        · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
          exact d.map_algebraMap q
        · rcases i with b | l
          · show d (T b) = 0
            rw [hd]
            simp [hD, hInlEq_52 b.1 b.2]
          · exact (hd _).trans (mulLeAdd l)
      have hinl : ∀ j, c (some (Sum.inl j)) = 0 := by
        intro j
        have h := hd (T j)
        rw [hd0Aux] at h
        simp [hD] at h
        exact h.symm
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (Option.map Sum.inl) matrixAux_56)) = 0 at h
        rw [aevalEq_53 hφ, Fintype.sum_option, hxf] at h
        simp only [Option.map_none, Option.map_some, hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hMatrix_45
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := hEt a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (rkLeNcard hsa hι) (by omega) hX hρ
    (mvPolyAux_78 (by omega) (oneLeMax _) none) hByEq_69
  rw [aeval_X] at hS
  have hS' := sizedAux_22 U x (g := Sum.elim (fun b : B => some (Sum.inl b.1)) fun l => some (Sum.inr l))
    (fun v hvAux => by
      rcases v with _ | j | l
      · simp [U] at hvAux
      · exact ⟨Sum.inl ⟨j, by simpa [U] using hvAux⟩, rfl⟩
      · exact ⟨Sum.inr l, rfl⟩) hS
  have hxg : x ∘ Sum.elim (fun b : B => some (Sum.inl b.1)) (fun l => some (Sum.inr l)) = Sum.elim w y := by
    funext i; rcases i with b | l <;> rfl
  rw [hxg] at hS'
  set R := Algebra.adjoin ℚ (Set.range y)
  have hLogLeR : AlgebraicIndependent R w := (AlgebraicIndependent.sumElim_iff.mp hbasis.1).2
  have : Algebra.IsAlgebraic R (Algebra.adjoin R {f}) :=
    (Subalgebra.isAlgebraic_iff _).mp (Algebra.isAlgebraic_adjoin_singleton_iff.mpr hfaAux)
  have hwS : AlgebraicIndependent (Algebra.adjoin R {f}) w := hLogLeR.extendScalars _
  have hT' := sizedAux_24 hwS
    (fun o => o.elim ⟨f, Algebra.self_mem_adjoin_singleton R f⟩
      fun l => algebraMap R _ ⟨y l, Algebra.subset_adjoin ⟨l, rfl⟩⟩)
    (by rintro (_ | l) <;> rfl) hS'
  refine sizedAux (by omega) ?_ hT'
  simp only [dimA, pow_one]
  omega
end DualCondCond_3
/-- 证明条件 DualCondCond_3。 -/ theorem sizedDim : DualCondCond_3 := by
  intro finrankAux_22 sumElimAux_5 hEt a X L s K ι _ _ _ T y hT hsa hALeL hX hι hy
  exact ⟨fun P hP => DualCondCond_3.sizedDim_2 hEt hT.1 hsa hALeL hX hι hy P hP,
    fun f hf hyi hfaAux => DualCondCond_3.sizedDim_4 finrankAux_22 sumElimAux_5 hEt hT hsa hALeL hX hι hy hf hyi hfaAux⟩
end Arithmetic.V.SharpForm
end
end

/- P.M05536 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.submoduleMatrix.NumberFieldSide (supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Fintype (card)
namespace DualCondLiftCondCond_4
/-- 证明多项式的次数及系数界。 -/ private theorem sizeAux_2 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (hb : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : submoduleMatrix.NumberFieldSide.MatDer X b P) : submoduleMatrix.NumberFieldSide.MatDer X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩
/-- 证明多项式的次数及系数界。 -/ private theorem submodMatrixRename {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {X b : ℕ}
    {P : MvPolynomial σ ℤ} (hP : submoduleMatrix.NumberFieldSide.MatDer X b P) : submoduleMatrix.NumberFieldSide.MatDer X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : supportCoeff (rename f P) = supportCoeff P := by
    unfold supportCoeff
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  rw [h]
  exact hP.2
/-- 证明多项式的次数及系数界。 -/ private theorem mvPolyAux_78 {σ : Type} {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (i : σ) :
    submoduleMatrix.NumberFieldSide.MatDer B b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  have h : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
    rw [X, Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    rfl
  rw [h]
  exact Nat.one_le_pow _ _ hB
/-- 证明 size L ≤ size L'。 -/ private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 size (L + 1) = size L * size L。 -/ private theorem sizeEq_6 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]
/-- 证明所给表示的规模界。 -/ private theorem sizedAux {σ K : Type} [CommRing K] {y : σ → K} {f : K} {X L L' : ℕ} (hX : 1 ≤ X) (h : L ≤ L')
    (hf : Sized X L y f) : Sized X L' y f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  exact ⟨P, hP, sizeAux_2 hX (sizeBound_2 h) hs, h0⟩
/-- 证明所给表示的规模界。 -/ private theorem sizedAux_29 {σ σ' K : Type} [CommRing K] {y : σ → K} {y' : σ' → K} {g : σ → σ'}
    (hg : Function.Injective g) (hy : ∀ i, y' (g i) = y i) {X L : ℕ} {f : K} (hf : Sized X L y f) :
    Sized X L y' f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  refine ⟨rename (Option.map g) P, fun h => hP (rename_injective _ (Option.map_injective hg)
    (h.trans (map_zero _).symm)), submodMatrixRename (Option.map_injective hg) hs, ?_⟩
  have hc : (fun o : Option σ' => o.elim f y') ∘ Option.map g = fun o => o.elim f y := by
    funext o
    cases o <;> simp [hy]
  rw [aeval_rename, hc]
  exact h0
section Simple
variable {σ K : Type} [Field K] (y : σ → K)
/-- 用多项式取值定义 aevalEq_20。 -/ private def aevalEq_20 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom
/-- 给出 (aevalEq_20 y P).eval x 的等价表达式。 -/ private theorem aevalEqEqAeval (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (aevalEq_20 y P).eval x = aeval (fun o : Option σ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20]
  | add p q hp hq => simp_all [aevalEq_20]
  | mul_X p n hp => cases n <;> simp_all [aevalEq_20]
/-- 给出 aevalEq_20 y (pderiv none P) 的等价表达式。 -/ private theorem aevalEqEqPoly (P : MvPolynomial (Option σ) ℤ) :
    aevalEq_20 y (pderiv none P) = (aevalEq_20 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20]
  | add p q hp hq => simp_all [aevalEq_20]
  | mul_X p n hp => cases n <;> simp_all [aevalEq_20, Derivation.leibniz] <;> ring
/-- 归纳得所列各项总次数条件。 -/ private theorem pderivLeTotalDegree_3 {τ : Type} (i : τ) {b : ℕ} {P : MvPolynomial τ ℤ} (hP : P.totalDegree ≤ b)
    (k : ℕ) : ((pderiv i)^[k] P).totalDegree ≤ b ∧ supportCoeff ((pderiv i)^[k] P) ≤ b ^ k * supportCoeff P := by
  induction k with
  | zero => exact ⟨hP, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.pderivEqZero _ i).trans ih.1,
      (Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeTotalDegree _ i).trans ?_⟩
    calc _ ≤ b * (b ^ k * supportCoeff P) := Nat.mul_le_mul ih.1 ih.2
      _ = b ^ (k + 1) * supportCoeff P := by ring
/-- 证明 b ^ k * X ^ b ≤ X ^ (b * b)。 -/ private theorem sizeBound_6 {X b k : ℕ} (hX : 2 ≤ X) (hk : k < b) : b ^ k * X ^ b ≤ X ^ (b * b) := by
  have hb : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  calc b ^ k * X ^ b ≤ (X ^ b) ^ (b - 1) * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)))
    _ = X ^ (b * b) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
/-- 选取满足所列不等条件的 Q。 -/ private theorem valuationEqOne_21 [CharZero K] (hy : AlgebraicIndependent ℚ y) {X L : ℕ} (hX : 2 ≤ X) {f : K}
    (hf : Sized X L y f) : ∃ Q : MvPolynomial (Option σ) ℤ, submoduleMatrix.NumberFieldSide.MatDer X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim f y) Q = 0 ∧ aeval (fun o : Option σ => o.elim f y) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, hH0, hHs, hAevalEq_5⟩ := hf
  set q := aevalEq_20 y H with hq
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have hq0Aux : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hH0)
  have oneLeExpExp : q.IsRoot f := by rw [Polynomial.IsRoot, hq, aevalEqEqAeval]; exact hAevalEq_5
  set m := q.rootMultiplicity f with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Aux).mpr oneLeExpExp
  have hNeA : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f hq0Aux)
  have hmb : m ≤ size L := by
    have hdegAux : m ≤ q.natDegree := by
      by_contra h
      exact hNeA (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegAux.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hHs.1
  have hiterImpl : ∀ k, aevalEq_20 y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aevalEqEqPoly, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := pderivLeTotalDegree_3 none hHs.1 (m - 1)
    rw [sizeEq_6]
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ (by unfold size; positivity)), h2.trans ?_⟩
    exact (Nat.mul_le_mul_left _ hHs.2).trans (sizeBound_6 hX (by omega))
  · rw [← aevalEqEqAeval, hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← aevalEqEqAeval, hiterImpl, Nat.succ_eq_add_one, hsucc]
    exact hNeA
end Simple
section Point
/-- 证明 z.val w = z.φ ⟨w, hw⟩。 -/ private theorem pointEq {K F : Type} [Field K] [Field F] (z : PtA K F) {w : K} (hw : w ∈ z.A) :
    z.val w = z.φ ⟨w, hw⟩ := by
  simp [PtA.val, hw]
/-- 证明 aeval y P ∈ z.A 等条件。 -/ private theorem mvPolyEq_16 {K F ι : Type} [Field K] [Field F] (z : PtA K F) {y : ι → K} (hy : ∀ i, y i ∈ z.A)
    (P : MvPolynomial ι ℤ) : aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  set submodSubfield_4 : ι → z.A := fun i => ⟨y i, hy i⟩
  have h1 : ∀ P : MvPolynomial ι ℤ, aeval y P = ((aeval submodSubfield_4 P : z.A) : K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, submodSubfield_4]
  have h2 : ∀ P : MvPolynomial ι ℤ, z.φ (aeval submodSubfield_4 P) = aeval (z.val ∘ y) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, submodSubfield_4, pointEq z (hy n)]
  rw [h1]
  exact ⟨(aeval submodSubfield_4 P).2, by rw [pointEq z (aeval submodSubfield_4 P).2]; exact h2 P⟩
/-- 给出 ∑ l, v l * B l 的等价表达式。 -/ private theorem oneEqSum {τ R : Type} [Fintype τ] [DecidableEq τ] [CommRing R] (U : Finset τ) (v B : τ → R)
    (hvAux : ∀ l ∈ U, v l = 0) : ∑ l, v l * B l = ∑ l : {l // l ∉ U}, B l * v l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  rw [Finset.sum_eq_zero (fun l _ => by simp [hvAux l l.2]), zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _
/-- 证明 w = 0。 -/ private theorem wEqZero_13 {K F τ : Type} [Field K] [Field F] [Fintype τ] (z : PtA K F) (U : Finset τ)
    (A : τ → τ → K) (hA : ∀ i l, A i l ∈ z.A)
    (hF : ∀ v : τ → F, (∀ l ∈ U, v l = 0) → (∀ i ∉ U, ∑ l, v l * z.val (A i l) = 0) → v = 0)
    (w : τ → K) (hw : ∀ l ∈ U, w l = 0) (hs : ∀ i ∉ U, ∑ l, w l * A i l = 0) : w = 0 := by
  classical
  let MA : Matrix {l // l ∉ U} {l // l ∉ U} z.A := fun i l => ⟨A i l, hA i l⟩
  have hdetAux : MA.det ≠ 0 := by
    intro h0
    have hF0 : (z.φ.mapMatrix MA).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0
    set v : τ → F := fun l => if h : l ∈ U then 0 else u ⟨l, h⟩
    have hv0Aux : ∀ l ∈ U, v l = 0 := fun l hl => by simp [v, hl]
    have hvAux : v = 0 := by
      refine hF v hv0Aux (fun i hi => ?_)
      rw [oneEqSum U v _ hv0Aux]
      have mulLeAdd := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at mulLeAdd
      rw [← mulLeAdd]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, pointEq z (hA i l), MA]
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun hvAux l)
  have hK : ((z.A.subtype).mapMatrix MA).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact hdetAux (Subtype.ext (by simpa using h))
  have hw' : (fun l : {l // l ∉ U} => w l) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hK (funext fun i => ?_)
    have h := hs i i.2
    rw [oneEqSum U w _ hw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact h
  funext l
  by_cases hl : l ∈ U
  · exact hw l hl
  · exact congrFun hw' ⟨l, hl⟩
end Point
/-- 给出有限和的等价表达式。 -/ private theorem aevalEq_53 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]
/-- 给出 aeval x (subst p q) 的等价表达式。 -/ private theorem aevalEq_15 {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp
/-- 给出 pderiv l (subst p q) 的等价表达式。 -/ private theorem pderivEqAeval_2 {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]
/-- 证明条件 IsAlgebraic。 -/ private theorem isAlgIntermediateField_27 {σ K : Type} [Field K] [CharZero K] {y : σ → K} {X L : ℕ} {f : K}
    (hy : AlgebraicIndependent ℚ y) (hf : Sized X L y f) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) f := by
  obtain ⟨H, hH, -, hzeroA⟩ := hf
  by_contra hna
  have htrAux : Transcendental (Algebra.adjoin ℚ (Set.range y)) f := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy f).2 htrAux
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hzeroA)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))
/-- 证明条件 IsAlgebraic E' (φ x)。 -/ private theorem isAlgAux_22 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {E : IntermediateField ℚ A} {E' : IntermediateField ℚ B} (h : ∀ y ∈ E, φ y ∈ E') {x : A}
    (hx : IsAlgebraic E x) : IsAlgebraic E' (φ x) := by
  obtain ⟨q, hq, evalDerivative_2⟩ := hx
  let ψ : E →+* E' :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
  have hcomp : (algebraMap E' B).comp ψ = φ.comp (algebraMap E A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, evalDerivative_2,
    map_zero]
/-- 用结构映射定义 intermediateFieldAux_73。 -/ private def intermediateFieldAux_73 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q
end DualCondLiftCondCond_4
open DualCondLiftCondCond_4 in
/-- 证明条件 DualCondLiftCondCond_4。 -/ theorem hcardPoint : DualCondLiftCondCond_4 := by
  intro injectiveAlgebraMap_25 hDE hDX hESImpl F₀ F _ _ _ _ 𝒢 a X L π τ _ _ p U ρ ω hsa hALeL hX hcard hp hρ het
  classical
  let z₀ : PtA 𝒢.K F := ⟨𝒢.z.A, (algebraMap F₀ F).comp 𝒢.z.φ⟩
  have hz₀ : ∀ x, z₀.val x = algebraMap F₀ F (𝒢.z.val x) := by
    intro x
    by_cases hx : x ∈ 𝒢.z.A
    · rw [pointEq z₀ hx, pointEq 𝒢.z hx]
      rfl
    · simp [PtA.val, hx, z₀]
  have hEmptyGtFinrank : AevalPderivCond U (fun i => subst (z₀.val ∘ p) (ρ i)) ω := by
    have hc : z₀.val ∘ p = fun k => algebraMap F₀ F (𝒢.z.val (p k)) := funext fun k => hz₀ (p k)
    rw [hc]
    exact het
  obtain ⟨K', hK', hA', x', z', hloc, hvalAux, hx', heq, hind, htop⟩ :=
    injectiveAlgebraMap_25 𝒢.K F π τ z₀ p U ρ ω (fun k => (hp k).1) 𝒢.mvPolyEqEval hEmptyGtFinrank
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap 𝒢.K K').injective
  have hxA : ∀ t, x' t ∈ z'.A := fun t => (hx' t).1
  have hCoeffMemComap : ∀ k, algebraMap 𝒢.K K' (p k) ∈ z'.A := fun k => (hvalAux _ (hp k).1).1
  let eq : Fin 𝒢.s ⊕ U ≃ Fin (𝒢.s + U.card) := (Equiv.sumCongr (Equiv.refl _) U.equivFin).trans finSumFinEquiv
  let y₀ : Fin 𝒢.s ⊕ U → K' := Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) fun u => x' u
  let T' : Fin (𝒢.s + U.card) → K' := fun k => y₀ (eq.symm k)
  have hTe : ∀ w, T' (eq w) = y₀ w := fun w => by simp [T']
  have sumCond_5 : ∀ k, T' k ∈ z'.A := by
    intro k
    show y₀ (eq.symm k) ∈ z'.A
    generalize eq.symm k = w
    rcases w with i | u
    · exact (hvalAux _ (𝒢.mem i)).1
    · exact hxA u
  let A : τ → τ → K' := fun i l => aeval (Sum.elim (algebraMap 𝒢.K K' ∘ p) x') (pderiv (Sum.inr l) (ρ i))
  have hyA : ∀ l, Sum.elim (algebraMap 𝒢.K K' ∘ p) x' l ∈ z'.A := by
    rintro (k | t)
    · exact hCoeffMemComap k
    · exact hxA t
  have hyV : z'.val ∘ Sum.elim (algebraMap 𝒢.K K' ∘ p) x' = Sum.elim (z₀.val ∘ p) ω := by
    funext l
    rcases l with k | t
    · exact (hvalAux _ (hp k).1).2
    · exact (hx' t).2
  have hkerAux : ∀ w : τ → K', (∀ l ∈ U, w l = 0) → (∀ i ∉ U, ∑ l, w l * A i l = 0) → w = 0 := by
    refine wEqZero_13 z' U A (fun i l => (mvPolyEq_16 z' hyA _).1) fun v hvAux hs => hEmptyGtFinrank.2 v hvAux fun i hi => ?_
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (hs i hi)
    show v l * aeval ω (pderiv l (subst (z₀.val ∘ p) (ρ i))) = v l * z'.val (A i l)
    rw [pderivEqAeval_2, aevalEq_15, (mvPolyEq_16 z' hyA _).2, hyV]
  have hQ : ∀ k, ∃ Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ, submoduleMatrix.NumberFieldSide.MatDer X (size (L + 1)) Q ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) Q = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) (pderiv none Q) ≠ 0 :=
    fun k => valuationEqOne_21 𝒢.T 𝒢.basis.1 hX (hp k).2
  choose Q hQs hAevalGtElim hQ1Aux using hQ
  let T₀ : Finset (Fin 𝒢.s ⊕ (π ⊕ τ)) := (Finset.univ : Finset (Fin 𝒢.s)).disjSum ((∅ : Finset π).disjSum U)
  let fkImpl : π → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ (π ⊕ τ) := fun k o => o.elim (Sum.inr (Sum.inl k)) Sum.inl
  have hfkImpl : ∀ k, Function.Injective (fkImpl k) := by
    intro k o o' h
    cases o <;> cases o' <;> simp_all [fkImpl]
  let ρ' : Fin 𝒢.s ⊕ (π ⊕ τ) → MvPolynomial (Fin 𝒢.s ⊕ (π ⊕ τ)) ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (fkImpl k) (Q k)) fun t => rename Sum.inr (ρ t))
  let matrixLog : Fin 𝒢.s ⊕ (π ⊕ τ) → K' :=
    Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) (Sum.elim (fun k => algebraMap 𝒢.K K' (p k)) x')
  have hMatrixLogEqAlgebraMap : ∀ k, matrixLog ∘ fkImpl k = algebraMap 𝒢.K K' ∘ fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T := by
    intro k
    funext o
    cases o <;> rfl
  have hMatrixLogEqElim : matrixLog ∘ Sum.inr = Sum.elim (algebraMap 𝒢.K K' ∘ p) x' := by
    funext l
    cases l <;> rfl
  have hInlEq_38 : ∀ i, (Sum.inl i : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ := fun i => by simp [T₀]
  have hInrEq_54 : ∀ k, (Sum.inr (Sum.inl k) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∉ T₀ := fun k => by simp [T₀]
  have hInrIff_2 : ∀ t, (Sum.inr (Sum.inr t) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ ↔ t ∈ U := fun t => by simp [T₀]
  have hetale : AevalPderivCond T₀ ρ' matrixLog := by
    refine ⟨?_, fun v hvAux hs => ?_⟩
    · rintro (i | k | t) hi
      · exact absurd (hInlEq_38 i) hi
      · show aeval matrixLog (rename (fkImpl k) (Q k)) = 0
        rw [aeval_rename, hMatrixLogEqAlgebraMap, MvPolynomial.aeval_algebraMap_apply, hAevalGtElim, map_zero]
      · show aeval matrixLog (rename Sum.inr (ρ t)) = 0
        rw [aeval_rename, hMatrixLogEqElim]
        exact heq t fun h => hi ((hInrIff_2 t).2 h)
    · have hk : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
        intro k
        have h := hs _ (hInrEq_54 k)
        change ∑ l, v l * aeval matrixLog (pderiv l (rename (fkImpl k) (Q k))) = 0 at h
        rw [aevalEq_53 (hfkImpl k), hMatrixLogEqAlgebraMap, Fintype.sum_option] at h
        simp only [MvPolynomial.aeval_algebraMap_apply] at h
        rw [Finset.sum_eq_zero (fun i _ => by simp [fkImpl, hvAux _ (hInlEq_38 i)]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right ((map_ne_zero _).2 (hQ1Aux k))
      have ht : (fun t => v (Sum.inr (Sum.inr t))) = 0 := by
        refine hkerAux _ (fun l hl => hvAux _ ((hInrIff_2 l).2 hl)) fun i hi => ?_
        have h := hs _ fun h => hi ((hInrIff_2 i).1 h)
        change ∑ l, v l * aeval matrixLog (pderiv l (rename Sum.inr (ρ i))) = 0 at h
        rw [aevalEq_53 Sum.inr_injective, hMatrixLogEqElim, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun k _ => by simp [hk k]), zero_add] at h
        exact h
      funext l
      rcases l with i | k | t
      · exact hvAux _ (hInlEq_38 i)
      · exact hk k
      · exact congrFun ht t
  have hcardA : card (Fin 𝒢.s ⊕ (π ⊕ τ)) ≤ 2 ^ (a + 2) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 := a.lt_two_pow_self
    rw [show 2 ^ (a + 2) = 4 * 2 ^ a by ring]
    generalize 2 ^ a = N at h1 hcard ⊢
    omega
  have finsuppSingle_53 : ∀ i, submoduleMatrix.NumberFieldSide.MatDer X (size (L + 1)) (ρ' i) := by
    rintro (i | k | t)
    · exact ⟨by simp [ρ'], by simp [ρ', supportCoeff]⟩
    · exact submodMatrixRename (hfkImpl k) (hQs k)
    · exact submodMatrixRename Sum.inr_injective (sizeAux_2 (by omega) (sizeBound_2 (by omega)) (hρ t))
  let φ : Fin 𝒢.s ⊕ U → T₀ :=
    Sum.elim (fun i => ⟨Sum.inl i, hInlEq_38 i⟩) fun u => ⟨Sum.inr (Sum.inr u.1), (hInrIff_2 u).2 u.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | u) (i' | u') h <;> simp [φ] at h ⊢
      · exact h
      · exact h
    · rintro ⟨i | k | t, hm⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact absurd hm (hInrEq_54 k)
      · exact ⟨Sum.inr ⟨t, (hInrIff_2 t).1 hm⟩, rfl⟩
  let e₀ := Equiv.ofBijective φ hφ
  have hsize : ∀ t, Sized X (L + dimA a 1) T' (x' t) := by
    intro t
    have h := hESImpl a X (L + 1) K' (Fin 𝒢.s ⊕ (π ⊕ τ)) T₀ ρ' (MvPolynomial.X (Sum.inr (Sum.inr t))) matrixLog hcardA
      (by omega) hX finsuppSingle_53 (mvPolyAux_78 (by omega) (by unfold size; exact Nat.one_le_two_pow) _) hetale
    rw [aeval_X] at h
    refine sizedAux (by omega) (by simp only [dimA, pow_one]; omega)
      (sizedAux_29 (g := fun t => eq (e₀.symm t)) (fun t t' h => e₀.symm.injective (eq.injective h))
        (fun t => ?_) h)
    rw [hTe]
    conv_rhs => rw [← e₀.apply_symm_apply t]
    generalize e₀.symm t = w
    rcases w with i | u <;> rfl
  have hAlgIndependentEq_10 : AlgebraicIndependent ℚ T' := by
    have hs := AlgebraicIndependent.sumElim_comp 𝒢.basis.1 hind
    convert hs.comp (fun k => (eq.symm k).swap) (fun k k' h => eq.symm.injective (by simpa using congrArg Sum.swap h))
      using 1
    funext k
    simp only [T', Function.comp_apply]
    generalize eq.symm k = w
    rcases w with i | u <;> rfl
  have hbasis : IsTranscendenceBasis ℚ T' := by
    refine hAlgIndependentEq_10.isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun f => ?_⟩)
    let M : Subfield K' := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T')) K').toSubfield
    have hK : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ M := by
      intro f
      have hf : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range 𝒢.T)) f :=
        (IntermediateField.isAlgebraic_adjoin_iff_top.mpr 𝒢.basis.isAlgebraic).isAlgebraic f
      refine mem_algebraicClosure_iff.2 (isAlgAux_22 (algebraMap 𝒢.K K') (fun y hy => ?_) hf)
      have hle : IntermediateField.adjoin ℚ (Set.range 𝒢.T) ≤
          intermediateFieldAux_73 (algebraMap 𝒢.K K') (IntermediateField.adjoin ℚ (Set.range T')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨eq (Sum.inl i), hTe _⟩
      exact hle hy
    have hN : IntermediateField.adjoin 𝒢.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact mem_algebraicClosure_iff.2 (isAlgIntermediateField_27 hAlgIndependentEq_10 (hsize t))
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : f ∈ _))
  obtain ⟨D', -, hD'⟩ := hDE K' ⊥ (𝒢.s + U.card) T'
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K')).mp hbasis)
  have hValEq : Subfield.closure (z'.A : Set K') = ⊤ := by
    have der134 : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ Subfield.closure (z'.A : Set K') := by
      have hle : Subfield.closure (𝒢.z.A : Set 𝒢.K) ≤
          (Subfield.closure (z'.A : Set K')).comap (algebraMap 𝒢.K K') := by
        rw [Subfield.closure_le]
        intro f hf
        exact Subfield.subset_closure (hvalAux f hf).1
      intro f
      have hf : f ∈ Subfield.closure (𝒢.z.A : Set 𝒢.K) := by rw [𝒢.mvPolyEqEval]; exact Subfield.mem_top f
      exact hle hf
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin 𝒢.K (Set.range x') := htop ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin 𝒢.K (Set.range x')).toSubfield ≤ Subfield.closure (z'.A : Set K') := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨g, rfl⟩ | ⟨t, rfl⟩)
      · exact der134 g
      · exact Subfield.subset_closure (hxA t)
    exact hle hf
  let 𝒢' : Germ F :=
    { K := K', s := 𝒢.s + U.card, T := T', basis := hbasis, D := D', dual := hD', z := z', isLocal := hloc,
      mvPolyEqEval := hValEq, mem := sumCond_5 }
  have hderiv : ∀ (k : Fin (𝒢.s + U.card)) (δ : Derivation ℚ 𝒢.K 𝒢.K),
      (∀ l, D' k (T' (eq (Sum.inl l))) = algebraMap 𝒢.K K' (δ (𝒢.T l))) →
      ∀ x, D' k (algebraMap 𝒢.K K' x) = algebraMap 𝒢.K K' (δ x) := by
    intro k δ hT x
    let d : Derivation ℚ 𝒢.K K' := (D' k).compAlgebraMap 𝒢.K - (Algebra.linearMap 𝒢.K K').compDer δ
    have hd : d = 0 := hDX 𝒢.K ⊥ K' (Fin 𝒢.s) 𝒢.T
      ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis) d
      (fun y hy => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact d.map_algebraMap q)
      (fun l => by
        have h := hT l
        simp only [hTe, y₀, Sum.elim_inl] at h
        simp [d, h])
    have h := congrArg (fun d' : Derivation ℚ 𝒢.K K' => d' x) hd
    simp only [d, Derivation.zero_apply] at h
    simpa [sub_eq_zero] using h
  let ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢' :=
    { j := algebraMap 𝒢.K K'
      e := ⟨fun i => eq (Sum.inl i), fun i i' h => Sum.inl_injective (eq.injective h)⟩
      coord := fun i => hTe (Sum.inl i)
      val := fun x hx => ⟨(hvalAux x hx).1, (hvalAux x hx).2.trans (hz₀ x)⟩
      deriv := fun x => ⟨fun i => hderiv (eq (Sum.inl i)) (𝒢.D i) (fun l => by
          rw [hD', 𝒢.dual]
          by_cases h : i = l
          · subst h
            simp
          · have h' : eq (Sum.inl i) ≠ eq (Sum.inl l) := fun h' => h (Sum.inl_injective (eq.injective h'))
            simp [h, h']) x,
        fun k hk => by
          have h := hderiv k 0 (fun l => by
            have existsDenCast : k ≠ eq (Sum.inl l) := fun h' => hk ⟨l, h'.symm⟩
            simp [hD', existsDenCast]) x
          simpa using h⟩ }
  exact ⟨𝒢', ε, x', eq, fun t => ⟨⟨hxA t, hsize t⟩, (hx' t).2⟩, fun i => rfl, fun u => hTe (Sum.inr u),
    fun t ht => heq t ht⟩
end Arithmetic.V.SharpForm
end
end

/- P.M64458 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
namespace LiftCountCond_3
variable {K : Type} [Field K]
section Simple
variable {R : Type} [CommRing R] [Algebra R K]
/-- 用多项式取值定义 aevalEq_20。 -/ def aevalEq_20 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) : Polynomial K :=
  (optionEquivLeft R β P).map (aeval y : MvPolynomial β R →ₐ[R] K).toRingHom
/-- 给出 (aevalEq_20 y P).eval x 的等价表达式。 -/ theorem aevalEqEqAeval {β : Type} (y : β → K) (x : K) (P : MvPolynomial (Option β) R) :
    (aevalEq_20 y P).eval x = aeval (fun o : Option β => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20]
  | add p q hp hq => simp_all [aevalEq_20]
  | mul_X p n hp => cases n <;> simp_all [aevalEq_20]
/-- 给出 aevalEq_20 y (pderiv none P) 的等价表达式。 -/ theorem aevalEqEqPoly {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) :
    aevalEq_20 y (pderiv none P) = (aevalEq_20 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20]
  | add p q hp hq => simp_all [aevalEq_20]
  | mul_X p n hp => cases n <;> simp_all [aevalEq_20, Derivation.leibniz] <;> ring
/-- 选取 m 使 0 < m。 -/ theorem valuationEqOne_21 [CharZero K] {β : Type} (y : β → K) (hinj : Function.Injective (aeval y : MvPolynomial β R →ₐ[R] K))
    {x : K} {P : MvPolynomial (Option β) R} (hP : P ≠ 0) (hPx : aeval (fun o : Option β => o.elim x y) P = 0) :
    ∃ m, 0 < m ∧ m ≤ P.totalDegree ∧ aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m - 1] P) = 0 ∧
      aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m] P) ≠ 0 := by
  set q := aevalEq_20 y P with hq
  have hq0Aux : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP)
  have oneLeExpExp : q.IsRoot x := by rw [Polynomial.IsRoot, hq, aevalEqEqAeval]; exact hPx
  set m := q.rootMultiplicity x with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Aux).mpr oneLeExpExp
  have hNeA : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq0Aux)
  have hmgAux : m ≤ P.totalDegree := by
    have hdegAux : m ≤ q.natDegree := by
      by_contra h
      exact hNeA (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegAux.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree P none
  have hiterImpl : ∀ k, aevalEq_20 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aevalEqEqPoly, ih]
  refine ⟨m, hm, hmgAux, ?_, ?_⟩
  · rw [← aevalEqEqAeval, hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← aevalEqEqAeval, hiterImpl]
    exact hNeA
/-- 给出 z.val (aeval w p) 的等价表达式。 -/ theorem mvPolyEq_3 {F : Type} [Field F] (z : PtA K F) {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A)
    (p : MvPolynomial ι ℤ) : z.val (aeval w p) = aeval (fun i => z.val (w i)) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = (aeval w' p : z.A) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, w']
  have hvalAux : ∀ u : z.A, z.val u = z.φ u := fun u => by simp [PtA.val, u.2]
  have h3 : z.φ (aeval w' p) = aeval (fun i => z.φ (w' i)) p := by
    simpa using AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) w' z.φ.toIntAlgHom) p
  rw [h1, hvalAux, h3]
  exact congrArg (fun v => aeval v p) (funext fun i => (hvalAux (w' i)).symm)
end Simple
variable [CharZero K]
/-- 证明条件 IsTranscendenceBasis。 -/ theorem isTranscendenceBasisIntermediate {ι : Type} {v : ι → K} (hvAux : IsTranscendenceBasis ℚ v) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hvAux
/-- 选取满足条件的导子 d。 -/ theorem isIntNe2 (finrankAux_22 : DualCond_2) {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {ι : Type} [DecidableEq ι]
    {y : ι → K} (hy : AlgebraicIndependent ℚ y) (b : ι) :
    ∃ d : Derivation ℚ K K, ∀ c, d (y c) = if c = b then 1 else 0 := by
  classical
  obtain ⟨t, hytImpl, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range y) hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq hT)
  obtain ⟨D, -, hbalanced⟩ := finrankAux_22 K ⊥ s _ (isTranscendenceBasisIntermediate (ht.comp_equiv e.symm))
  refine ⟨D (e ⟨y b, hytImpl ⟨b, rfl⟩⟩), fun c => ?_⟩
  have h := hbalanced (e ⟨y b, hytImpl ⟨b, rfl⟩⟩) (e ⟨y c, hytImpl ⟨c, rfl⟩⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hbc : e ⟨y b, hytImpl ⟨b, rfl⟩⟩ ≠ e ⟨y c, hytImpl ⟨c, rfl⟩⟩ := fun hbc =>
      hcb (hy.injective (congrArg Subtype.val (e.injective hbc))).symm
    simp [hbc, hcb]
/-- 证明 Fintype.card β ≤ s。 -/ theorem rkLeNcard {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {β : Type} [Fintype β]
    {y : β → K} (hy : AlgebraicIndependent ℚ y) : Fintype.card β ≤ s := by
  have h := hy.cardinalMk_le_trdeg
  rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h
  exact_mod_cast h
/-- 给出 D (aeval x p) 的等价表达式。 -/ theorem mvPolyEq_9 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (x : ι → K)
    (p : MvPolynomial ι ℚ) : D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]
/-- 选取 S 等，使所列约束同时成立。 -/ theorem algebraicIndepOnNotMem {ι : Type} [Fintype ι] (z : ι → K) (hz : ¬ AlgebraicIndependent ℚ z) :
    ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧ IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra htrAux
  have hinsImpl : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, htrAux⟩
  have := hmax _ hinsImpl
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega
/-- 证明 size n ≤ size n'。 -/ theorem sizeBound_2 {n n' : ℕ} (h : n ≤ n') : size n ≤ size n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 size (n + 2) = size n ^ 4。 -/ theorem sizeEq_8 (n : ℕ) : size (n + 2) = size n ^ 4 := by
  simp only [size, pow_add, ← pow_mul]
  norm_num
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b') (hP : MatDer X b P) :
    MatDer X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩
/-- 证明多项式的次数及系数界。 -/ theorem pderivLeSupportCoeff_2 {X n k : ℕ} {σ : Type} (i : σ) {P : MvPolynomial σ ℤ} (hX : 2 ≤ X)
    (hP : MatDer X (size n) P) (hk : k ≤ size n) : MatDer X (size (n + 2)) ((pderiv i)^[k] P) := by
  rw [sizeEq_8]
  set b := size n
  have hiterImpl : ∀ j, ((pderiv i)^[j] P).totalDegree ≤ b ∧ supportCoeff ((pderiv i)^[j] P) ≤ b ^ j * X ^ b := by
    intro j
    induction j with
    | zero => exact ⟨hP.1, by simpa using hP.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.pderivEqZero _ i).trans ih.1,
        (Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeTotalDegree _ i).trans ?_⟩
      calc _ ≤ b * (b ^ j * X ^ b) := Nat.mul_le_mul ih.1 ih.2
        _ = b ^ (j + 1) * X ^ b := by ring
  have hb2 : 2 ≤ b := Nat.one_lt_two_pow (by positivity)
  have hPowEqLtTwoPowSelf : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have hbbImpl : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
  have realAux_35 : b * b + b ≤ b ^ 4 := by
    have h4 : b ^ 4 = (b * b) * (b * b) := by ring
    have memComplSingletonIff_2 : 2 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨(hiterImpl k).1.trans (by omega), (hiterImpl k).2.trans ?_⟩
  calc b ^ k * X ^ b ≤ (X ^ b) ^ b * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hPowEqLtTwoPowSelf k).trans (Nat.pow_le_pow_right (by positivity) hk))
    _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ X ^ (b ^ 4) := Nat.pow_le_pow_right (by omega) realAux_35
end LiftCountCond_3
open LiftCountCond_3 in
/-- 证明条件 LiftCountCond_3。 -/ theorem linearIndependentIff_2 : LiftCountCond_3 := by
  intro finrankAux_22 hSized updateAux_19 F _ _ 𝒢 β _ y
  classical
  have hrep := (updateAux_19 F 𝒢 0 0 0).2.2.1
  refine ⟨⟨fun hy => ?_, fun hlinAux => ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (y c) = 0 := fun i => by simpa using congrFun hg i
    obtain ⟨d, hd⟩ := isIntNe2 finrankAux_22 𝒢.basis hy b
    have hdy : ∀ c, d (y c) = ∑ i, d (𝒢.T i) * 𝒢.D i (y c) := fun c => by
      conv_lhs => rw [hrep d]
      simp
    calc g b = ∑ c, g c * d (y c) := by simp [hd]
      _ = ∑ c, ∑ i, g c * (d (𝒢.T i) * 𝒢.D i (y c)) := by simp_rw [hdy, Finset.mul_sum]
      _ = ∑ i, d (𝒢.T i) * ∑ c, g c * 𝒢.D i (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by simp [hgi]
  · by_contra hDepPos_3
    obtain ⟨S, i₀, hi₀, hS, halg⟩ := algebraicIndepOnNotMem y hDepPos_3
    set spanUniv_3 : S → 𝒢.K := fun s => y s
    set w : Option S → 𝒢.K := fun o => o.elim (y i₀) spanUniv_3
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      change ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (y i₀) spanUniv_3)
      rw [AlgebraicIndependent.option_iff_transcendental (x := spanUniv_3) hS (y i₀), Transcendental, not_not]
      have hr : Set.range spanUniv_3 = y '' S := (Set.image_eq_range _ _).symm
      rw [hr]
      exact halg
    simp only [algebraicIndependent_iff, not_forall] at hnot
    obtain ⟨P, hPz, hP0⟩ := hnot
    obtain ⟨m, hm0, -, hQ, hQ'⟩ := valuationEqOne_21 spanUniv_3 (algebraicIndependent_iff_injective_aeval.mp hS) hP0 hPz
    set Q := (pderiv none)^[m - 1] P
    have hAevalDistinct_6 : aeval w (pderiv none Q) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      exact hQ'
    set f : Option S → β := fun o => o.elim i₀ Subtype.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
      · rfl
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs') hi₀
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs) hi₀
      · simp only [f, Option.elim_some] at h
        subst h
        rfl
    have hyf : ∀ o, y (f o) = w o := by rintro (_ | _) <;> rfl
    have hcomp := Fintype.linearIndependent_iff.mp (hlinAux.comp f hf) (fun o => aeval w (pderiv o Q)) (by
      funext i
      have h := mvPolyEq_9 (𝒢.D i) w Q
      rw [hQ, map_zero] at h
      simpa [hyf, mul_comm] using h.symm) none
    exact hAevalDistinct_6 hcomp
  · intro a X L f uniformPointsHbasisApply hy hyR hfR hkill
    obtain ⟨hsa, hALeL, hX, hH⟩ := uniformPointsHbasisApply
    have hcard : Fintype.card β ≤ 𝒢.s := rkLeNcard 𝒢.basis hy
    have hCardEq_24 : Fintype.card β ≤ 2 ^ a := (hcard.trans hsa).trans a.lt_two_pow_self.le
    have hCardFrame : Fintype.card (Option β) ≤ 2 ^ a := by
      rw [Fintype.card_option]
      have := Nat.lt_two_pow_self (n := a)
      have h2 : a + 1 ≤ 2 ^ a := this
      omega
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f := by
      by_contra htrAux
      have hind : AlgebraicIndependent ℚ (fun o : Option β => o.elim f y) :=
        (hy.option_iff_transcendental f).mpr htrAux
      obtain ⟨d, hd⟩ := isIntNe2 finrankAux_22 𝒢.basis hind none
      have h1 := hd none
      have h0 := hkill d fun b => by simpa using hd (some b)
      simp only [Option.elim_none, ite_true] at h1
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨P, hP0, hPs, hPz⟩ := (hSized a X L 𝒢.s 𝒢.K β 𝒢.T y 𝒢.basis hsa hALeL hX hCardEq_24
      fun l => (hyR l).2).2 f hfR.2 hy halg
    have hinj : Function.Injective (aeval y : MvPolynomial β ℤ →ₐ[ℤ] 𝒢.K) :=
      algebraicIndependent_iff_injective_aeval.mp (hy.restrictScalars (K := ℚ) Int.cast_injective)
    obtain ⟨m, hm0, hmdImpl, hQ, hQ'⟩ := valuationEqOne_21 y hinj hP0 hPz
    have hb : m ≤ size (L + dimA a 1) := hmdImpl.trans hPs.1
    have hsm1 := pderivLeSupportCoeff_2 none hX hPs (k := m - 1) (by omega)
    have hsmImpl := pderivLeSupportCoeff_2 none hX hPs hb
    have hc : 2 * dimA a 1 + 3 ≤ dimA a 2 := by
      have h1 : 1000 ≤ dimA a 1 := by
        show 1000 ≤ (1000 * (a + 1)) ^ 1
        rw [pow_one]
        omega
      have h2 : dimA a 2 = dimA a 1 * dimA a 1 := by
        show (1000 * (a + 1)) ^ 2 = (1000 * (a + 1)) ^ 1 * (1000 * (a + 1)) ^ 1
        ring
      have h3 : 1000 * dimA a 1 ≤ dimA a 1 * dimA a 1 := Nat.mul_le_mul_right _ h1
      omega
    have hc0 : dimA a 0 = 1 := pow_zero _
    refine ⟨(pderiv none)^[m - 1] P, sizeAux_2 (by omega) (sizeBound_2 (by omega)) hsm1, hQ, ?_⟩
    set w : Option β → 𝒢.K := fun o => o.elim f y
    set L₂ := L + dimA a 1 + 2
    have hw : ∀ o, 𝒢.CoeffEvalH X L₂ (w o) := by
      rintro (_ | b)
      · exact (updateAux_19 F 𝒢 a X L).1 X L₂ f (by omega) le_rfl (by omega) hfR
      · exact (updateAux_19 F 𝒢 a X L).1 X L₂ (y b) (by omega) le_rfl (by omega) (hyR b)
    have hRLeG : 𝒢.CoeffEvalH X (L₂ + dimA a 1) (aeval w ((pderiv none)^[m] P)) :=
      (updateAux_19 F 𝒢 a X L₂).2.2.2.1 (Option β) w _ hsa (by omega) hX hCardFrame hw hsmImpl
    have hInsertNotMem : 𝒢.MidMask a X (L₂ + dimA a 1) 0 :=
      ⟨hsa, by omega, hX, fun H hH0 hHs => hH H hH0 (sizeAux_2 (by omega) (sizeBound_2 (by omega)) hHs)⟩
    have hvAux := ((updateAux_19 F 𝒢 a X (L₂ + dimA a 1)).2.2.2.2.1 _ hInsertNotMem hRLeG).1 hQ'
    rw [mvPolyEq_3 𝒢.z w fun o => (hw o).1] at hvAux
    rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    exact hvAux
end Arithmetic.V.SharpForm
end
end

/- P.M77764 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
namespace CharZeroIsAlgClosedCond_86
/-- 给出 (∑ i ∈ u, g i • δ i) x 的等价表达式。 -/ theorem sumEq_9 {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]
/-- 选取满足条件的导子 D'。 -/ theorem algebraMapEq_140 (mulEq_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5) (fIdentity : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have hAlgIndependentEqRestrict_2 : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp hAlgIndependentEqRestrict_2
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, hUbImpl⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hUbImpl
  obtain ⟨δ, -, hδ⟩ := mulEq_31 L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', sumEq_9]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have hzeroA : d₁ - d₂ = 0 := by
    refine fIdentity κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) hzeroA
end CharZeroIsAlgClosedCond_86
namespace CharZeroIsAlgClosedCond_86
/-- 给出 d (aeval x q) 的等价表达式。 -/ theorem mvPolyEq_9 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      (add_mul), Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]
/-- 证明条件 𝒮.AevalCoordCond ρ c t ϑ z。 -/ theorem hWElim (equationA : DerivationPolyCond) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.Regular c t ϑ) (hρ : ∀ i, aeval (𝒮.coordVar c t ϑ) (ρ i) = 0) :
    𝒮.AevalCoordCond ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have homMove : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (evalDerivation c t ϑ f) = 𝒮.val5 c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [homMove] using equationA γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have hcoord : ∀ l, d (𝒮.coordVar c t ϑ l) = 𝒮.coordVar c t ϑ l * 𝒮.valuationEq_9 c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [FldZeroZero.coordVar, FldZeroZero.valuationEq_9, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [mvPolyEq_9, map_zero] at h
  simpa [hcoord] using h
end CharZeroIsAlgClosedCond_86
namespace CharZeroIsAlgClosedCond_86
variable {Ω : Type} [Field Ω] {s : ℕ}
/-- 用多项式取值定义 specialise。 -/ def specialise {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ
variable (Ω s) in
/-- 由 S 构造 HfinjCarrier。 -/ abbrev HfinjCarrier : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S
/-- 要求存在 n 等，使所列约束同时成立。 -/ def PolyMvPolyCond_14 (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : HfinjCarrier Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    specialise t ϑ u ≠ 0 → specialise t ϑ u ^ n * e S t ϑ = specialise t ϑ p
namespace PolyMvPolyCond_14
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : HfinjCarrier Ω s}
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem specialise (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    PolyMvPolyCond_14 u fun _ _ _ t ϑ => CharZeroIsAlgClosedCond_86.specialise t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩
/-- 证明条件 PolyMvPolyCond_14 u e'。 -/ theorem congr (h : PolyMvPolyCond_14 u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    CharZeroIsAlgClosedCond_86.specialise t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : PolyMvPolyCond_14 u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem natAbsMvP (a : ℤ) : PolyMvPolyCond_14 u fun S _ _ _ _ => (a : S) :=
  (PolyMvPolyCond_14.specialise (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem add (h : PolyMvPolyCond_14 u e) (h' : PolyMvPolyCond_14 u e') : PolyMvPolyCond_14 u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem midFldGt (h : PolyMvPolyCond_14 u e) (h' : PolyMvPolyCond_14 u e') : PolyMvPolyCond_14 u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem mul (h : PolyMvPolyCond_14 u e) (h' : PolyMvPolyCond_14 u e') : PolyMvPolyCond_14 u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem evalLePow (h : PolyMvPolyCond_14 u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    PolyMvPolyCond_14 u fun S _ _ t ϑ => e S t ϑ / CharZeroIsAlgClosedCond_86.specialise t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have hvAux : CharZeroIsAlgClosedCond_86.specialise t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring
/-- 归纳得条件 PolyMvPolyCond_14。 -/ theorem mprA {ι : Type} (F : Finset ι) (e : ι → HfinjCarrier Ω s) (h : ∀ i, PolyMvPolyCond_14 u (e i)) :
    PolyMvPolyCond_14 u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using natAbsMvP (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih
/-- 归纳得条件 PolyMvPolyCond_14。 -/ theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → HfinjCarrier Ω s) (h : ∀ l, PolyMvPolyCond_14 u (x l)) :
    PolyMvPolyCond_14 u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using natAbsMvP (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)
end PolyMvPolyCond_14
end CharZeroIsAlgClosedCond_86
namespace CharZeroIsAlgClosedCond_86
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}
/-- 用多元多项式定义 mvPolyAux_407。 -/ def mvPolyAux_407 (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)
omit [Fintype γ] in
/-- 给出 specialise 的计算公式。 -/ theorem specialiseEqEvalDerivation (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    specialise t ϑ (h.map (mvPolyAux_407 c)) = evalDerivation (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [specialise, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, evalDerivation]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [mvPolyAux_407, derivationAux_2]
/-- 用导数定义 polynomialMvPoly_5。 -/ def polynomialMvPoly_5 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (mvPolyAux_407 c) * ∏ l, ((𝒮.A l).map (mvPolyAux_407 c) * 𝒮.B.map (mvPolyAux_407 c))
omit [Fintype γ] [DecidableEq σ] in
/-- 证明两组条件等价。 -/ theorem regularIffCoeff (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.Regular (algebraMap Ω S ∘ c) t ϑ ↔
      specialise t ϑ (𝒮.W.map (mvPolyAux_407 c)) = 0 ∧ specialise t ϑ (polynomialMvPoly_5 𝒮 c) ≠ 0 := by
  simp [FldZeroZero.Regular, FldZeroZero.coordVar, polynomialMvPoly_5, specialiseEqEvalDerivation, Finset.prod_ne_zero_iff]
/-- 用赋值定义 pderivAux。 -/ def pderivAux (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    HfinjCarrier Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.coordVar (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.coordVar (algebraMap Ω S ∘ c) t ϑ l * 𝒮.valuationEq_9 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)
omit [Fintype γ] [DecidableEq σ] in
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem evalDerivationGt (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    PolyMvPolyCond_14 (polynomialMvPoly_5 𝒮 c) fun S _ _ t ϑ => evalDerivation (algebraMap Ω S ∘ c) t ϑ h :=
  (PolyMvPolyCond_14.specialise (h.map (mvPolyAux_407 c))).congr fun _ _ _ t ϑ _ => (specialiseEqEvalDerivation c t ϑ h).symm
omit [Fintype γ] [DecidableEq σ] in
/-- 证明所列各项条件。 -/ theorem mvPolyDivisibility_6 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (mvPolyAux_407 c) ∣ polynomialMvPoly_5 𝒮 c ∧ 𝒮.B.map (mvPolyAux_407 c) ∣ polynomialMvPoly_5 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (mvPolyAux_407 c) * 𝒮.B.map (mvPolyAux_407 c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩
omit [Fintype γ] [DecidableEq σ] in
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem coordGt_7 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    PolyMvPolyCond_14 (polynomialMvPoly_5 𝒮 c) fun S _ _ t ϑ => 𝒮.coordVar (algebraMap Ω S ∘ c) t ϑ l :=
  ((evalDerivationGt 𝒮 c (𝒮.A l)).evalLePow _ (mvPolyDivisibility_6 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [specialiseEqEvalDerivation]; rfl
omit [DecidableEq σ] in
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem valuationEqGt_6 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    PolyMvPolyCond_14 (polynomialMvPoly_5 𝒮 c) fun S _ _ t ϑ =>
      𝒮.val5 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, PolyMvPolyCond_14 (polynomialMvPoly_5 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (PolyMvPolyCond_14.specialise (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [specialise]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolyMvPolyCond_14 (polynomialMvPoly_5 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        evalDerivation (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    PolyMvPolyCond_14.mprA _ _ fun k => (hz k).mul (evalDerivationGt 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (mvPolyAux_407 c)) _ : _ ∣ polynomialMvPoly_5 𝒮 c)
  refine ((hd f).midFldGt (((evalDerivationGt 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).evalLePow _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [FldZeroZero.val5, specialiseEqEvalDerivation]
omit [DecidableEq σ] in
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem valuationEqGt_8 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    PolyMvPolyCond_14 (polynomialMvPoly_5 𝒮 c) fun S _ _ t ϑ =>
      𝒮.valuationEq_9 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((valuationEqGt_6 𝒮 c z (𝒮.A l)).evalLePow _ (mvPolyDivisibility_6 𝒮 c l).1).midFldGt
    ((valuationEqGt_6 𝒮 c z 𝒮.B).evalLePow _ (mvPolyDivisibility_6 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [FldZeroZero.valuationEq_9, specialiseEqEvalDerivation]
omit [DecidableEq σ] in
/-- 证明条件 PolyMvPolyCond_14。 -/ theorem pderivAux_7 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : PolyMvPolyCond_14 (polynomialMvPoly_5 𝒮 c) (pderivAux 𝒮 ρ c z i) :=
  PolyMvPolyCond_14.mprA _ _ fun l => (PolyMvPolyCond_14.aeval _ _ (coordGt_7 𝒮 c)).mul
    ((coordGt_7 𝒮 c l).mul (valuationEqGt_8 𝒮 c z l))
end CharZeroIsAlgClosedCond_86
namespace CharZeroIsAlgClosedCond_86
/-- 化简左端为 Polynomial.aeval ϑ p。 -/ theorem specialiseEqPoly {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    specialise (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, specialise, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm
/-- 证明代数无关性。 -/ theorem algebraicIndependentGtAlgebraMap_6 (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj
end CharZeroIsAlgClosedCond_86
open CharZeroIsAlgClosedCond_86 in
/-- 证明条件 ArithVariantsCond_42。 -/ theorem mulEqFEq : ArithVariantsCond_42 := by
  intro mulEq_31 fIdentity equationA hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := pderivAux_7 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, hAlgebraMapEqBy_4, hdT⟩ := algebraMapEq_140 mulEq_31 fIdentity T (algebraicIndependentGtAlgebraMap_6 Ω s) κ hfg D
  have hgen : ∀ sumSubtypeAddSumSubtype : L, Polynomial.aeval sumSubtypeAddSumSubtype (𝒮.W.map (mvPolyAux_407 c)) = 0 →
      Polynomial.aeval sumSubtypeAddSumSubtype (p * polynomialMvPoly_5 𝒮 c) = 0 := by
    intro sumSubtypeAddSumSubtype hW
    rw [← specialiseEqPoly] at hW ⊢
    by_cases hu : specialise T sumSubtypeAddSumSubtype (polynomialMvPoly_5 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have hIdealEqBy_3 := (regularIffCoeff 𝒮 c T sumSubtypeAddSumSubtype).2 ⟨hW, hu⟩
    have htan := hWElim equationA 𝒮 ρ (algebraMap Ω L ∘ c) T sumSubtypeAddSumSubtype (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using hAlgebraMapEqBy_4 ⟨c k, hc k⟩)
      hdT hIdealEqBy_3 (hvalid L T sumSubtypeAddSumSubtype hIdealEqBy_3).1 i
    have h := hp L T sumSubtypeAddSumSubtype hu
    rw [show pderivAux 𝒮 ρ c z i L T sumSubtypeAddSumSubtype = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (regularIffCoeff 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : specialise t ϑ p = 0 := by
    have : specialise t ϑ (p * polynomialMvPoly_5 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M97470 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
variable {γ : Type} [Fintype γ] {s : ℕ}
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ private def supportCoeff_6 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 给出 supportCoeff_6 P 的等价表达式。 -/ private theorem supportCoeffEqCoeff_4 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff_6 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
/-- 估计 supportCoeff_6 (P + Q) 的上界。 -/ private theorem supportCoeffBound_26 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P + Q) ≤ supportCoeff_6 P + supportCoeff_6 Q := by
  classical
  rw [supportCoeffEqCoeff_4 (P + Q) support_add, supportCoeffEqCoeff_4 P Finset.subset_union_left,
    supportCoeffEqCoeff_4 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 估计 supportCoeff_6 (∑ i ∈ S, P i) 的上界。 -/ private theorem supportCoeffBound_35 {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    supportCoeff_6 (∑ i ∈ S, P i) ≤ ∑ i ∈ S, supportCoeff_6 (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportCoeff_6]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_26 _ _).trans (Nat.add_le_add_left ih _)
/-- 证明 supportCoeff_6 (monomial n a) ≤ a.natAbs。 -/ private theorem supportCoeffEqNatAbs {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : supportCoeff_6 (monomial n a) ≤ a.natAbs := by
  classical
  rw [supportCoeffEqCoeff_4 _ support_monomial_subset]
  simp
/-- 由 symm 构造 finsuppEquivFunOnFinite_11。 -/ private def finsuppEquivFunOnFinite_11 (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)
/-- 由 symm 构造 finsuppEquivFunOnFinite_8。 -/ private def finsuppEquivFunOnFinite_8 (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)
/-- 证明给定的数量界。 -/ private theorem sumBound_99 (m : γ ⊕ Fin s →₀ ℕ) :
    ((finsuppEquivFunOnFinite_11 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_11]
/-- 证明给定的数量界。 -/ private theorem sumBound_121 (m : γ ⊕ Fin s →₀ ℕ) :
    ((finsuppEquivFunOnFinite_8 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_8]
/-- 用多元多项式定义 specialise。 -/ private def specialise (c : γ → ℚ) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) ℚ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)
omit [Fintype γ] in
/-- 化简左端为 aeval x (specialise c p)。 -/ private theorem derivationEqAeval {A : Type} [CommRing A] [Algebra ℚ A] (c : γ → ℚ) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : derivationAux_2 (algebraMap ℚ A ∘ c) x p = aeval x (specialise c p) := by
  have h : derivationAux_2 (algebraMap ℚ A ∘ c) x = (aeval x).toRingHom.comp (specialise c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [derivationAux_2, specialise]
    · rintro (k | i) <;> simp [derivationAux_2, specialise]
  exact RingHom.congr_fun h p
omit [Fintype γ] in
/-- 给出 derivationAux_2 c t p 的等价表达式。 -/ private theorem derivationEqEval_2 (c : γ → ℚ) (t : Fin s → ℚ) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationAux_2 c t p = eval t (specialise c p) := by
  simpa [coe_aeval_eq_eval] using derivationEqAeval c t p
/-- 给出 specialise c (monomial m a) 的等价表达式。 -/ private theorem aevalEqMonom (c : γ → ℚ) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    specialise c (monomial m a) = monomial (finsuppEquivFunOnFinite_8 m) (aeval c (monomial (finsuppEquivFunOnFinite_11 m) a)) := by
  rw [specialise, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [finsuppEquivFunOnFinite_11, finsuppEquivFunOnFinite_8, map_prod, map_pow, mul_assoc]
/-- 给出 specialise c q 的等价表达式。 -/ private theorem specialiseEqSupport (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    specialise c q = ∑ m ∈ q.support, monomial (finsuppEquivFunOnFinite_8 m) (aeval c (monomial (finsuppEquivFunOnFinite_11 m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [aevalEqMonom]
open Classical in
/-- 用有限和定义 mvPolyAux_130。 -/ private def mvPolyAux_130 (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if finsuppEquivFunOnFinite_8 m = α then monomial (finsuppEquivFunOnFinite_11 m) (q.coeff m) else 0
/-- 给出 (specialise c q).coeff α 的等价表达式。 -/ private theorem monomialEqSpecialise (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (specialise c q).coeff α = aeval c (mvPolyAux_130 q α) := by
  classical
  rw [specialiseEqSupport, mvPolyAux_130, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all
/-- 估计 (specialise c q).totalDegree 的上界。 -/ private theorem specialiseLeTotalDegree (c : γ → ℚ) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (specialise c q).totalDegree ≤ q.totalDegree := by
  rw [specialiseEqSupport]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sumBound_121 m).trans (le_totalDegree hm))
/-- 证明 (mvPolyAux_130 q α) 满足规模界 e。 -/ private theorem boundedDegreeMvPoly_20 {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : BddDegA e q) (α : Fin s →₀ ℕ) :
    BddDegA e (mvPolyAux_130 q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((sumBound_99 m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (supportCoeffBound_35 _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact supportCoeffEqNatAbs _ _
    · simp [supportCoeff_6]
omit [Fintype γ] in
/-- 证明 evalDerivation c t ϑ p = 0。 -/ private theorem valueEqZero_291 {c : γ → ℚ} {t : Fin s → ℚ} (ϑ : ℚ)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, derivationAux_2 c t (p.coeff k) = 0) : evalDerivation c t ϑ p = 0 := by
  simp [evalDerivation, Polynomial.eval₂_eq_sum_range, h]
omit [Fintype γ] in
/-- 证明 derivationAux_2 c t p = 0。 -/ private theorem derivationEqZero_2 {K : Type} [Field K] [CharZero K] {c : γ → ℚ} {T : Fin s → K}
    (hT : AlgebraicIndependent ℚ T) (t : Fin s → ℚ) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : derivationAux_2 (algebraMap ℚ K ∘ c) T p = 0) : derivationAux_2 c t p = 0 := by
  rw [derivationEqAeval] at hp
  rw [derivationEqEval_2, (map_eq_zero_iff _ hT).mp hp, map_zero]
/-- 证明 b * (1 + b) ≤ G b。 -/ private theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2
/-- 证明条件 ArithVariantsCond_9。 -/ theorem hquotAlgebraMap : ArithVariantsCond_9 := by
  intro a G hG hinv hquot γ _ s g W f c H K _ _ T Θ t ϑ hγ maximalIdealVal_2 hW hf hH hc hT hMonic hminAux hquotAux_3 hEvalDerivationEqZero
  obtain ⟨q, b', hq, -, hq0Aux, hqb⟩ := hinv g K γ (Fin s) (algebraMap ℚ K ∘ c) T Θ W f maximalIdealVal_2 hW hf hMonic hminAux hquotAux_3
  by_cases hEvalDerivationEqZero_2 : evalDerivation c t ϑ f = 0
  swap
  · exact Or.inr hEvalDerivationEqZero_2
  left
  set R := Polynomial.C q - b' * f with hR
  have hmodAux := Polynomial.modByMonic_add_div R W
  have hRBound_2 : evalDerivation (algebraMap ℚ K ∘ c) T Θ R = 0 := by
    simp only [evalDerivation, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have hAlgebraMapEq_110 : evalDerivation (algebraMap ℚ K ∘ c) T Θ (Polynomial.modByMonic R W) = 0 := by
    rw [← hmodAux] at hRBound_2
    simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hRBound_2 hMonic ⊢
    rwa [hMonic, zero_mul, add_zero] at hRBound_2
  have hcoefA := hminAux (Polynomial.modByMonic R W) (Polynomial.degree_modByMonic_lt R maximalIdealVal_2) hAlgebraMapEq_110
  have hEvalDerivationEq_2 : evalDerivation c t ϑ (Polynomial.modByMonic R W) = 0 :=
    valueEqZero_291 ϑ fun k => derivationEqZero_2 hT t (hcoefA k)
  have hqt : derivationAux_2 c t q = 0 := by
    have hEvalDerivationEq : evalDerivation c t ϑ R = 0 := by
      rw [← hmodAux]
      simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hEvalDerivationEq_2 hEvalDerivationEqZero ⊢
      rw [hEvalDerivationEq_2, hEvalDerivationEqZero, zero_mul, add_zero]
    simp only [evalDerivation, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hEvalDerivationEq hEvalDerivationEqZero_2
    rwa [hEvalDerivationEqZero_2, mul_zero, sub_zero] at hEvalDerivationEq
  have hself : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (powBoundAux_50 hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((hself g).trans (hself (G g))) 1)) (powBoundAux_50 hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have integerAux_17 : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨specialise c q, fun h0 => hq0Aux ?_, ?_, fun α => ?_, ?_⟩
  · rw [derivationEqAeval, h0, map_zero]
  · exact (specialiseLeTotalDegree c q).trans (hq.1.trans ((hself _).trans (hself _)))
  · have hQ : QuotOfSize (G g) c (aeval c (mvPolyAux_130 q α)) :=
      ⟨mvPolyAux_130 q α, 1, boundedDegreeMvPoly_20 hq α, by simp [BddDegA, Nat.one_le_two_pow], by simp, by simp⟩
    rw [monomialEqSpecialise]
    refine (hquot (G g) ℚ γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right integerAux_17 (by linarith)
  · rw [← derivationEqEval_2]
    exact hqt
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

end
